namespace assignment_search {
using Matrix = vector<vector<double>>;
vector<double> sourcePrice, destPrice;

// Minimum-cost assignment. The extra vertex turns a path into a cycle with
// two zero-weight end arcs. It also lets the assignment choose both endpoints.
vector<int> cycleCover(const Matrix &cost, double until, bool savePrices = false) {
    int m = int(cost.size());
    vector<double> u(m+1), v(m+1), dist(m+1);
    vector<int> row(m+1), via(m+1);
    vector<unsigned char> used(m+1);
    for (int start = 1; start <= m; ++start) {
        if ((start & 7) == 0 && elapsed() > until) return {};
        fill(dist.begin(), dist.end(), 1e100);
        fill(used.begin(), used.end(), 0);
        row[0] = start;
        int cur = 0;
        do {
            used[cur] = 1;
            int r = row[cur];
            const auto &rc = cost[r-1];
            int next = 0;
            double step = 1e100;
            for (int j = 1; j <= m; ++j) if (!used[j]) {
                double d = rc[j-1] - u[r] - v[j];
                if (d < dist[j]) { dist[j] = d; via[j] = cur; }
                if (dist[j] < step) { step = dist[j]; next = j; }
            }
            for (int j = 0; j <= m; ++j) {
                if (used[j]) { u[row[j]] += step; v[j] -= step; }
                else dist[j] -= step;
            }
            cur = next;
        } while (row[cur]);
        do {
            int prev = via[cur];
            row[cur] = row[prev];
            cur = prev;
        } while (cur);
    }
    if (savePrices) {
        sourcePrice.assign(u.begin()+1,u.end());
        destPrice.assign(v.begin()+1,v.end());
    }
    vector<int> out(m);
    for (int j = 1; j <= m; ++j) out[row[j]-1] = j-1;
    return out;
}

vector<int> joinCycles(vector<int> next, const Matrix &cost, double until) {
    int m = int(next.size());
    vector<int> color(m,-1), count(m);
    int cycles = 0;
    for (int i = 0; i < m; ++i) if (color[i] < 0) {
        int j = i;
        do { color[j] = cycles; ++count[cycles]; j = next[j]; } while (j != i);
        ++cycles;
    }
    while (cycles > 1) {
        if (elapsed() > until) return {};
        // Minimum patch for the smallest cycle. Only incident pairs need
        // scanning; repeated full-matrix scans are expensive for many cycles.
        int small = -1;
        for (int c = 0; c < m; ++c)
            if (count[c] && (small < 0 || count[c] < count[small])) small = c;
        double best = 1e100;
        int a = -1, b = -1;
        for (int i = 0; i < m; ++i) if (color[i] == small) {
            for (int j = 0; j < m; ++j) if (color[j] != small) {
                double d = cost[i][next[j]]+cost[j][next[i]]
                         -cost[i][next[i]]-cost[j][next[j]];
                if (d < best) { best = d; a = i; b = j; }
            }
        }
        swap(next[a],next[b]);
        int target = color[b];
        for (int &x : color) if (x == small) x = target;
        count[target] += count[small];
        count[small] = 0;
        --cycles;
    }
    vector<int> order;
    for (int i = next[n]; i != n; i = next[i]) order.push_back(i);
    return order;
}

vector<int> repair(const vector<int>& path, bool backward, double edgeBonus) {
    const auto &data = construction::instance();
    const auto &before = backward ? succ : pred;
    const auto &after = backward ? pred : succ;
    vector<int> degree(n), low(n), high(n), due(n), pos(n), order;
    for (int k = 0; k < n; ++k) {
        pos[path[k]] = backward ? n-1-k : k;
        low[k] = backward ? n-1-data.latest[k] : data.earliest[k];
        high[k] = backward ? n-1-data.earliest[k] : data.latest[k];
        ++due[high[k]];
        degree[k] = int(before[k].size());
    }
    for (int k = 0; k < n; ++k) {
        int limit = k, count = due[k];
        while (limit+1 < n && count < limit-k+1) count += due[++limit];
        int last = order.empty() ? -1 : order.back();
        int chosen = -1;
        double best = -1e100;
        for (int i = 0; i < n; ++i) if (!degree[i] && low[i] <= k && high[i] <= limit) {
            double score = -double(pos[i]);
            if (last >= 0) {
                if (pos[i] == pos[last]+1) score += edgeBonus * n;
                int a = backward ? i : last, b = backward ? last : i;
                score += edgeBonus * n * 0.006 * (S[a][b] - 0.002*data.coefficient*R[a][b]);
            }
            if (score > best) { chosen = i; best = score; }
        }
        if (chosen < 0) return {};
        order.push_back(chosen);
        degree[chosen] = -1;
        for (int j : after[chosen]) --degree[j];
        --due[high[chosen]];
    }
    if (backward) reverse(order.begin(),order.end());
    return order;
}
}

void assignmentSeeds(double until) {
    using namespace assignment_search;
    if (n < 2 || elapsed() >= until) return;
    const auto &data = construction::instance();
    auto reference = construct(0);
    if (int(reference.size()) != n) return;
    vector<int> pos(n);
    for (int i = 0; i < n; ++i) pos[reference[i]] = i;
    constexpr double forbid = 1e6;
    Matrix base(n+1, vector<double>(n+1));
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            bool bad = i == j || data.reaches[j][i] ||
                max(data.earliest[i],data.earliest[j]-1) > min(data.latest[i],data.latest[j]-1);
            if (!bad && data.reaches[i][j]) {
                for (int c : succ[i]) if (data.reaches[c][j]) { bad = true; break; }
            }
            base[i][j] = bad ? forbid : -S[i][j]+0.002*data.coefficient*R[i][j];
        }
        if (data.earliest[i] != 0 || !pred[i].empty()) base[n][i] = forbid;
        if (data.latest[i] != n-1 || !succ[i].empty()) base[i][n] = forbid;
    }
    base[n][n] = forbid;
    for (int mode = 0; mode < 5 && elapsed() < until; ++mode) {
        Matrix cost = base;
#ifdef WITH_PRICED
        const double multipliers[] = {0.,1.,.33,2.5,.6};
        const auto &price = priced::cache();
        for(int i=0;i<=n;i++)for(int j=0;j<=n;j++){
            double p=price.table[i*price.stride+j];
            if(p>=priced::impossible) cost[i][j]=forbid;
            else cost[i][j]+=multipliers[mode]*p;
        }
#endif
        if (mode) {
            const double strength[] = {0.0,100.0,30.0,300.0,10.0};
            double distanceRate=strength[mode];
#ifdef WITH_PRICED
            distanceRate*=.25;
#endif
            for (int i = 0; i < n; ++i) {
                for (int j = 0; j < n; ++j) {
                    if (cost[i][j] < forbid) {
                        double gap = double(pos[j]-pos[i]-1) / n;
                        cost[i][j] += distanceRate * abs(gap);
                    }
                }
                cost[n][i] += distanceRate * pos[i] / n;
                cost[i][n] += distanceRate * (n-1-pos[i]) / n;
            }
        }
        auto out = cycleCover(cost,until,mode == 0);
        if (out.empty()) return;
        auto path = joinCycles(out,cost,until);
        if (path.empty()) return;
        for (int rev = 0; rev < 2; ++rev) {
            for (double bonus : {0.0,0.8}) {
                auto candidate = repair(path,rev != 0,bonus);
                if (!candidate.empty()) consider(candidate);
                if (elapsed() >= until) return;
            }
        }
    }
}
