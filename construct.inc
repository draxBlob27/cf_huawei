namespace construction {
struct StaticData {
    vector<int> earliest, latest, costRank;
    vector<vector<unsigned char>> reaches;
    vector<vector<double>> regret;
    vector<double> regretForward, regretBackward;
    double coefficient;
    StaticData() : earliest(lo), latest(hi), costRank(n), reaches(n, vector<unsigned char>(n)),
        regret(n, vector<double>(n)), regretForward(n), regretBackward(n) {
        vector<int> topo, degree(n);
        for (int i = 0; i < n; ++i) {
            degree[i] = int(pred[i].size());
            if (!degree[i]) topo.push_back(i);
        }
        for (size_t k = 0; k < topo.size(); ++k) {
            int i = topo[k];
            for (int j : succ[i]) {
                earliest[j] = max(earliest[j], earliest[i] + 1);
                if (!--degree[j]) topo.push_back(j);
            }
        }
        for (int k = n - 1; k >= 0; --k) {
            int i = topo[k];
            for (int j : succ[i]) {
                latest[i] = min(latest[i], latest[j] - 1);
                reaches[i][j] = 1;
                for (int t = 0; t < n; ++t) reaches[i][t] |= reaches[j][t];
            }
        }
        vector<int> ranked(n);
        iota(ranked.begin(), ranked.end(), 0);
        stable_sort(ranked.begin(), ranked.end(), [&](int a, int b) {
            return 1LL*O[a]*P[b] < 1LL*O[b]*P[a];
        });
        for (int k = 0; k < n; ++k) costRank[ranked[k]] = k;
        double topGain = 0;
        for (int i = 0; i < n; ++i) {
            topGain += *max_element(S[i].begin(), S[i].end());
            for (int j = 0; j < n; ++j) {
                if (reaches[i][j] || reaches[j][i] ||
                    latest[i] < earliest[j] || latest[j] < earliest[i]) continue;
                regret[i][j] = double(max(0LL,1LL*O[i]*P[j] - 1LL*O[j]*P[i]));
                regretForward[i] += regret[i][j];
                regretBackward[j] += regret[i][j];
            }
        }
        coefficient = max(1.0, Qsum + topGain * 0.9);
    }
};

StaticData &instance() {
    static StaticData data;
    return data;
}
}

vector<int> construct(int attempt) {
    const auto &data = construction::instance();
    const bool backward = (attempt & 1) != 0;
    const int mode = (attempt / 2) % 7;
    const auto &before = backward ? succ : pred;
    const auto &after = backward ? pred : succ;
    vector<int> low(n), high(n), degree(n), histogram(n), order;
    vector<double> loss = backward ? data.regretBackward : data.regretForward;
    vector<double> jitter(n);
    const double noise = attempt >= 14 ? 1.0 + (rng()%1400)*0.01 : 0.0;
    for (int i = 0; i < n; ++i) {
        low[i] = backward ? n - 1 - data.latest[i] : data.earliest[i];
        high[i] = backward ? n - 1 - data.earliest[i] : data.latest[i];
        degree[i] = int(before[i].size());
        ++histogram[high[i]];
        jitter[i] = noise * (double(rng()) / mt19937::max());
    }
    const double weight[] = {1.0, 0.0, 1.0, 0.32, 3.5, 1.0, 1.0};
    const double lossScale = weight[mode] * data.coefficient / budget;
    const double riskScale = 0.002 * data.coefficient;
    int last = -1;
    for (int k = 0; k < n; ++k) {
        // The remaining slots through the first tight deadline must all
        // be used by jobs whose deadlines fall inside that prefix.
        int limit = k, due = histogram[k];
        while (limit + 1 < n && due < limit-k+1) due += histogram[++limit];
        int chosen = -1;
        double best = -1e300;
        for (int i = 0; i < n; ++i) {
            if (degree[i] || low[i] > k || high[i] > limit) continue;
            int rank = backward ? n-1-data.costRank[i] : data.costRank[i];
            double value = jitter[i] - loss[i] * lossScale;
            if (mode == 0) value -= 200.0 * rank / n;
            if (mode == 5) value -= 170.0 * high[i] / n;
            if (mode == 6) value -= 100.0 * (backward ? n-1-i : i) / n;
            if (mode != 0 && last >= 0) {
                int a = backward ? i : last;
                int b = backward ? last : i;
                value += S[a][b] - riskScale * R[a][b];
            }
            if (value > best) { best = value; chosen = i; }
        }
        if (chosen < 0) return {};
        order.push_back(chosen);
        --histogram[high[chosen]];
        degree[chosen] = -1;
        for (int j : after[chosen]) --degree[j];
        for (int i = 0; i < n; ++i)
            loss[i] -= backward ? data.regret[chosen][i] : data.regret[i][chosen];
        last = chosen;
    }
    if (backward) reverse(order.begin(), order.end());
    return order;
}
