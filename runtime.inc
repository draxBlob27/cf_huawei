// Contest judging reports process CPU time. Keep a separate wall deadline as a
// safeguard on a heavily contended machine, and cache the more expensive query.
namespace solver_time {
double cpu() {
#ifdef _WIN32
    FILETIME created, exited, kernel, user;
    if (!GetProcessTimes(GetCurrentProcess(), &created, &exited, &kernel, &user)) return -1;
    auto ticks=[](FILETIME value) {
        return (uint64_t(value.dwHighDateTime)<<32) | value.dwLowDateTime;
    };
    return (ticks(kernel)+ticks(user))*1e-7;
#else
    auto count=std::clock();
    return count==clock_t(-1)?-1.:double(count)/CLOCKS_PER_SEC;
#endif
}
}
double elapsed() {
    static double lastQuery=-1, cpuSeconds=0;
    double wall=chrono::duration<double>(chrono::steady_clock::now()-started).count();
    if (wall-lastQuery>=.012) {
        double value=solver_time::cpu();
        cpuSeconds=value<0?wall:value;
        lastQuery=wall;
    }
    return max(wall-2.4,cpuSeconds);
}
