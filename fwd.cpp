#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <csignal>
#include <cerrno>
#include <string>
#include <vector>
#include <map>
#include <fstream>
#include <sstream>
#include <ctime>
#include <cstdarg>
#include <algorithm>
#include <filesystem>
#include <thread>
#include <mutex>
#include <unistd.h>
#include <sys/types.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <sys/socket.h>
#include <netinet/in.h>
#include <arpa/inet.h>
#include <dirent.h>
#include <fcntl.h>

namespace fs = std::filesystem;

// --- Config types ---

struct ForwardRule {
    std::string name;
    int local_port;
    int remote_port;
    std::string remote_bind; // default 127.0.0.1
};

struct Config {
    std::string host;
    int port = 22;
    std::string user;
    std::string identity; // optional

    int reconnect_interval = 5;
    int max_retries = 0;

    std::vector<ForwardRule> forwards;
};

// --- Globals for signal handling ---
static volatile sig_atomic_t g_running = 1;

static constexpr int MAX_FORWARDS = 32;
static volatile pid_t g_ssh_pids[MAX_FORWARDS] = {};
static int g_num_forwards = 0;

static std::mutex g_log_mutex;

// --- Utility ---

static std::string get_exe_dir() {
    char buf[4096];
    ssize_t len = readlink("/proc/self/exe", buf, sizeof(buf) - 1);
    if (len <= 0) {
        // fallback
        return ".";
    }
    buf[len] = '\0';
    return fs::path(buf).parent_path().string();
}

static std::string timestamp() {
    time_t now = time(nullptr);
    struct tm tm;
    localtime_r(&now, &tm);
    char buf[64];
    snprintf(buf, sizeof(buf), "%04d-%02d-%02d %02d:%02d:%02d",
             tm.tm_year + 1900, tm.tm_mon + 1, tm.tm_mday,
             tm.tm_hour, tm.tm_min, tm.tm_sec);
    return buf;
}

static FILE* g_logfp = nullptr;

static void log_msg(const char* fmt, ...) __attribute__((format(printf, 1, 2)));
static void log_msg(const char* fmt, ...) {
    std::lock_guard<std::mutex> lock(g_log_mutex);
    FILE* fp = g_logfp ? g_logfp : stderr;
    fprintf(fp, "[%s] ", timestamp().c_str());
    va_list ap;
    va_start(ap, fmt);
    vfprintf(fp, fmt, ap);
    va_end(ap);
    fprintf(fp, "\n");
    fflush(fp);
}

// --- INI parser ---

static std::string trim(const std::string& s) {
    size_t start = s.find_first_not_of(" \t\r\n");
    if (start == std::string::npos) return "";
    size_t end = s.find_last_not_of(" \t\r\n");
    return s.substr(start, end - start + 1);
}

static Config parse_config(const std::string& path) {
    Config cfg;
    std::ifstream in(path);
    if (!in.is_open()) {
        fprintf(stderr, "Cannot open config: %s\n", path.c_str());
        exit(1);
    }

    std::string section;
    std::string line;
    while (std::getline(in, line)) {
        line = trim(line);
        if (line.empty() || line[0] == ';' || line[0] == '#') continue;

        if (line[0] == '[') {
            auto end = line.find(']');
            if (end != std::string::npos)
                section = line.substr(1, end - 1);
            continue;
        }

        auto eq = line.find('=');
        if (eq == std::string::npos) continue;
        std::string key = trim(line.substr(0, eq));
        std::string val = trim(line.substr(eq + 1));

        if (section == "server") {
            if (key == "host") cfg.host = val;
            else if (key == "port") cfg.port = std::stoi(val);
            else if (key == "user") cfg.user = val;
            else if (key == "identity") cfg.identity = val;
        } else if (section == "reconnect") {
            if (key == "interval") cfg.reconnect_interval = std::stoi(val);
            else if (key == "max_retries") cfg.max_retries = std::stoi(val);
        } else if (section == "forwards") {
            // val = local_port:remote_port[:remote_bind]
            ForwardRule rule;
            rule.name = key;
            rule.remote_bind = "127.0.0.1";

            std::vector<std::string> parts;
            std::istringstream ss(val);
            std::string token;
            while (std::getline(ss, token, ':')) parts.push_back(trim(token));

            if (parts.size() < 2) {
                fprintf(stderr, "Invalid forward rule '%s': %s\n", key.c_str(), val.c_str());
                exit(1);
            }
            rule.local_port = std::stoi(parts[0]);
            rule.remote_port = std::stoi(parts[1]);
            if (parts.size() >= 3) rule.remote_bind = parts[2];
            cfg.forwards.push_back(rule);
        }
    }

    if (cfg.host.empty() || cfg.user.empty()) {
        fprintf(stderr, "Config must specify server host and user\n");
        exit(1);
    }
    return cfg;
}

// --- PID file ---

static std::string pid_file_path(const std::string& dir) {
    return dir + "/.fwd.pid";
}

static void write_pid(const std::string& dir, pid_t pid) {
    std::ofstream out(pid_file_path(dir));
    out << pid << "\n";
}

static pid_t read_pid(const std::string& dir) {
    std::ifstream in(pid_file_path(dir));
    pid_t pid = 0;
    in >> pid;
    return pid;
}

static void remove_pid(const std::string& dir) {
    unlink(pid_file_path(dir).c_str());
}

// --- Signal handling ---

static std::string g_exe_dir;

static void signal_handler(int sig) {
    if (sig == SIGTERM || sig == SIGINT) {
        g_running = 0;
        for (int i = 0; i < g_num_forwards; i++) {
            pid_t p = g_ssh_pids[i];
            if (p > 0) kill(p, SIGTERM);
        }
    }
}

static void setup_signals() {
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = signal_handler;
    sigemptyset(&sa.sa_mask);
    sa.sa_flags = 0;
    sigaction(SIGTERM, &sa, nullptr);
    sigaction(SIGINT, &sa, nullptr);

    signal(SIGCHLD, SIG_DFL);
}

// --- SSH process (single forward) ---

static pid_t start_ssh_single(const Config& cfg, const ForwardRule& fwd) {
    std::vector<std::string> args;
    args.push_back("ssh");
    args.push_back("-N");
    args.push_back("-o"); args.push_back("ServerAliveInterval=30");
    args.push_back("-o"); args.push_back("ServerAliveCountMax=3");
    args.push_back("-o"); args.push_back("ExitOnForwardFailure=yes");
    args.push_back("-o"); args.push_back("StrictHostKeyChecking=no");

    std::string spec = fwd.remote_bind + ":" + std::to_string(fwd.remote_port)
                     + ":127.0.0.1:" + std::to_string(fwd.local_port);
    args.push_back("-R");
    args.push_back(spec);

    args.push_back("-p");
    args.push_back(std::to_string(cfg.port));

    if (!cfg.identity.empty()) {
        std::string id_path = cfg.identity;
        if (!id_path.empty() && id_path[0] == '~') {
            const char* home = getenv("HOME");
            if (home) id_path = std::string(home) + id_path.substr(1);
        }
        args.push_back("-i");
        args.push_back(id_path);
    }

    args.push_back(cfg.user + "@" + cfg.host);

    pid_t pid = fork();
    if (pid < 0) {
        log_msg("[%s] fork() failed: %s", fwd.name.c_str(), strerror(errno));
        return -1;
    }
    if (pid == 0) {
        // child
        std::vector<char*> argv;
        for (auto& a : args) argv.push_back(const_cast<char*>(a.c_str()));
        argv.push_back(nullptr);
        execvp("ssh", argv.data());
        fprintf(stderr, "execvp ssh failed: %s\n", strerror(errno));
        _exit(127);
    }

    log_msg("[%s] forwarding 127.0.0.1:%d -> %s:%d on %s (PID: %d)",
            fwd.name.c_str(), fwd.local_port,
            fwd.remote_bind.c_str(), fwd.remote_port, cfg.host.c_str(), pid);
    return pid;
}

// --- Per-forward thread loop ---

static void forward_thread(const Config& cfg, const ForwardRule& fwd, int idx) {
    int retries = 0;
    while (g_running) {
        pid_t pid = start_ssh_single(cfg, fwd);
        if (pid < 0) {
            log_msg("[%s] Failed to start SSH, retrying in %d seconds...",
                    fwd.name.c_str(), cfg.reconnect_interval);
            for (int i = 0; i < cfg.reconnect_interval && g_running; i++)
                sleep(1);
            retries++;
            if (cfg.max_retries > 0 && retries >= cfg.max_retries) {
                log_msg("[%s] Max retries (%d) reached, giving up",
                        fwd.name.c_str(), cfg.max_retries);
                break;
            }
            continue;
        }

        g_ssh_pids[idx] = pid;

        int status = 0;
        waitpid(pid, &status, 0);
        g_ssh_pids[idx] = 0;

        if (!g_running) break;

        if (WIFEXITED(status)) {
            log_msg("[%s] SSH exited with code %d",
                    fwd.name.c_str(), WEXITSTATUS(status));
        } else if (WIFSIGNALED(status)) {
            log_msg("[%s] SSH killed by signal %d",
                    fwd.name.c_str(), WTERMSIG(status));
        }

        retries++;
        if (cfg.max_retries > 0 && retries >= cfg.max_retries) {
            log_msg("[%s] Max retries (%d) reached, giving up",
                    fwd.name.c_str(), cfg.max_retries);
            break;
        }

        log_msg("[%s] Reconnecting in %d seconds... (attempt %d%s)",
                fwd.name.c_str(), cfg.reconnect_interval, retries,
                cfg.max_retries > 0 ? ("/" + std::to_string(cfg.max_retries)).c_str() : "");

        for (int i = 0; i < cfg.reconnect_interval && g_running; i++)
            sleep(1);
    }

    log_msg("[%s] Thread exiting", fwd.name.c_str());
}

// --- Daemon loop ---

static void daemon_loop(const Config& cfg) {
    setup_signals();
    g_num_forwards = (int)cfg.forwards.size();

    std::vector<std::thread> threads;
    for (int i = 0; i < g_num_forwards; i++) {
        threads.emplace_back(forward_thread, std::cref(cfg), std::cref(cfg.forwards[i]), i);
    }

    for (auto& t : threads) {
        t.join();
    }

    log_msg("Daemon shutting down");
    remove_pid(g_exe_dir);
}

// --- Commands ---

static void cmd_start(const Config& cfg) {
    // Check if already running
    pid_t existing = read_pid(g_exe_dir);
    if (existing > 0 && kill(existing, 0) == 0) {
        fprintf(stderr, "fwd is already running (PID: %d)\n", existing);
        exit(1);
    }

    printf("Starting fwd daemon (%d independent connections)...\n", (int)cfg.forwards.size());
    for (auto& fwd : cfg.forwards) {
        printf("  [%-8s] 127.0.0.1:%d -> %s:%d\n",
               fwd.name.c_str(), fwd.local_port,
               fwd.remote_bind.c_str(), fwd.remote_port);
    }

    pid_t pid = fork();
    if (pid < 0) {
        perror("fork");
        exit(1);
    }
    if (pid > 0) {
        // parent
        printf("Daemon started (PID: %d)\n", pid);
        exit(0);
    }

    // child - become daemon
    setsid();

    // Redirect stdout/stderr to log
    std::string logpath = g_exe_dir + "/fwd.log";
    g_logfp = fopen(logpath.c_str(), "a");
    if (!g_logfp) {
        perror("Cannot open log file");
        exit(1);
    }

    // Redirect stdin from /dev/null
    int devnull = open("/dev/null", O_RDONLY);
    if (devnull >= 0) { dup2(devnull, STDIN_FILENO); close(devnull); }

    // Also redirect stdout/stderr to log fd for any child output
    int logfd = fileno(g_logfp);
    dup2(logfd, STDOUT_FILENO);
    dup2(logfd, STDERR_FILENO);

    write_pid(g_exe_dir, getpid());
    log_msg("Daemon started (PID: %d)", getpid());

    daemon_loop(cfg);

    if (g_logfp) fclose(g_logfp);
    exit(0);
}

static void cmd_stop() {
    pid_t pid = read_pid(g_exe_dir);
    if (pid <= 0 || kill(pid, 0) != 0) {
        printf("fwd is not running\n");
        remove_pid(g_exe_dir);
        return;
    }
    printf("Stopping fwd (PID: %d)...\n", pid);
    kill(pid, SIGTERM);

    // Wait up to 5 seconds
    for (int i = 0; i < 50; i++) {
        usleep(100000);
        if (kill(pid, 0) != 0) {
            printf("Stopped.\n");
            remove_pid(g_exe_dir);
            return;
        }
    }
    // Force kill
    kill(pid, SIGKILL);
    printf("Force killed.\n");
    remove_pid(g_exe_dir);
}

// --- Status helpers ---

static bool check_port_listening(int port) {
    int sock = socket(AF_INET, SOCK_STREAM, 0);
    if (sock < 0) return false;

    struct sockaddr_in addr;
    memset(&addr, 0, sizeof(addr));
    addr.sin_family = AF_INET;
    addr.sin_port = htons(port);
    addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);

    int ret = connect(sock, (struct sockaddr*)&addr, sizeof(addr));
    close(sock);
    return ret == 0;
}

// Parse /proc/net/tcp to find inode for a listening port
static unsigned long find_tcp_inode(int port) {
    std::ifstream in("/proc/net/tcp");
    if (!in.is_open()) return 0;

    std::string line;
    std::getline(in, line); // header
    while (std::getline(in, line)) {
        // Fields: sl local_address rem_address st ...
        std::istringstream ss(line);
        std::string sl, local_addr, rem_addr, state;
        ss >> sl >> local_addr >> rem_addr >> state;

        // state 0A = LISTEN
        if (state != "0A") continue;

        // local_addr format: XXXXXXXX:PORT (hex)
        auto colon = local_addr.find(':');
        if (colon == std::string::npos) continue;
        int lport = (int)strtol(local_addr.substr(colon + 1).c_str(), nullptr, 16);
        if (lport != port) continue;

        // Get inode (field index 9, 0-based)
        std::string tmp;
        // remaining fields: tx_queue:rx_queue tr:tm->when retrnsmt uid timeout inode
        for (int i = 0; i < 5; i++) ss >> tmp;
        unsigned long inode = 0;
        ss >> inode;
        return inode;
    }
    return 0;
}

struct ProcInfo {
    pid_t pid;
    std::string name;
};

static ProcInfo find_process_by_inode(unsigned long inode) {
    ProcInfo info{0, ""};
    if (inode == 0) return info;

    std::string target = "socket:[" + std::to_string(inode) + "]";

    DIR* proc = opendir("/proc");
    if (!proc) return info;

    struct dirent* entry;
    while ((entry = readdir(proc)) != nullptr) {
        // Only numeric dirs
        char* end;
        long pid = strtol(entry->d_name, &end, 10);
        if (*end != '\0' || pid <= 0) continue;

        std::string fd_dir = std::string("/proc/") + entry->d_name + "/fd";
        DIR* fds = opendir(fd_dir.c_str());
        if (!fds) continue;

        struct dirent* fd_entry;
        bool found = false;
        while ((fd_entry = readdir(fds)) != nullptr) {
            std::string link_path = fd_dir + "/" + fd_entry->d_name;
            char buf[512];
            ssize_t len = readlink(link_path.c_str(), buf, sizeof(buf) - 1);
            if (len <= 0) continue;
            buf[len] = '\0';
            if (std::string(buf) == target) {
                found = true;
                break;
            }
        }
        closedir(fds);

        if (found) {
            info.pid = (pid_t)pid;
            // Read comm
            std::string comm_path = std::string("/proc/") + entry->d_name + "/comm";
            std::ifstream comm(comm_path);
            if (comm.is_open()) std::getline(comm, info.name);
            break;
        }
    }
    closedir(proc);
    return info;
}

static void cmd_status(const Config& cfg) {
    pid_t pid = read_pid(g_exe_dir);
    bool running = (pid > 0 && kill(pid, 0) == 0);

    if (running) {
        printf("fwd is running (PID: %d)\n", pid);
    } else {
        printf("fwd is not running\n");
        if (pid > 0) remove_pid(g_exe_dir);
    }

    for (auto& fwd : cfg.forwards) {
        bool listening = check_port_listening(fwd.local_port);
        printf("  [%-8s] %d -> %s:%d  local: ",
               fwd.name.c_str(), fwd.local_port,
               fwd.remote_bind.c_str(), fwd.remote_port);

        if (listening) {
            printf("LISTENING");
            unsigned long inode = find_tcp_inode(fwd.local_port);
            ProcInfo proc = find_process_by_inode(inode);
            if (proc.pid > 0) {
                printf(" (pid=%d, %s)", proc.pid, proc.name.c_str());
            }
            printf("\n");
        } else {
            printf("NOT LISTENING\n");
        }
    }
}

// --- Main ---

static void usage() {
    fprintf(stderr, "Usage: fwd <start|stop|status> [-c config.ini]\n");
    exit(1);
}

int main(int argc, char* argv[]) {
    if (argc < 2) usage();

    std::string command = argv[1];
    if (command != "start" && command != "stop" && command != "status") usage();

    // Parse -c option
    std::string config_path;
    for (int i = 2; i < argc; i++) {
        if (std::string(argv[i]) == "-c" && i + 1 < argc) {
            config_path = argv[++i];
        }
    }

    g_exe_dir = get_exe_dir();

    if (config_path.empty()) {
        config_path = g_exe_dir + "/config.ini";
    }

    if (command == "stop") {
        cmd_stop();
        return 0;
    }

    Config cfg = parse_config(config_path);

    if (command == "start") {
        cmd_start(cfg);
    } else if (command == "status") {
        cmd_status(cfg);
    }

    return 0;
}
