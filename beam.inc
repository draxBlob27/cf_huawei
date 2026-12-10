namespace route_beam {
struct State {
    vector<short> degree, due;
    vector<double> loss;
    double value = 0;
    int path = -1, last = -1;
    unsigned long long used = 0;
};
struct Candidate {
    double value;
    unsigned long long key;
    int source, next;
    bool operator<(const Candidate &other) const { return value < other.value; }
};
struct Step { int prev, vertex; };

bool run(bool reverseOrder, int width, double costWeight, double until) {
    const auto &d = construction::instance();
    const auto &succs = reverseOrder ? pred : succ;
    const auto &preds = reverseOrder ? succ : pred;
    vector<int> low(n), high(n);
    vector<unsigned long long> salt(n), endSalt(n);
    mt19937_64 hashGen(3420187);
    State root;
    root.degree.resize(n);
    root.due.assign(n,0);
    root.loss = reverseOrder ? d.regretBackward : d.regretForward;
    for (int i = 0; i < n; ++i) {
        low[i] = reverseOrder ? n-1-d.latest[i] : d.earliest[i];
        high[i] = reverseOrder ? n-1-d.earliest[i] : d.latest[i];
        ++root.due[high[i]];
        root.degree[i] = short(preds[i].size());
        salt[i] = hashGen();
        endSalt[i] = hashGen();
    }
    vector<vector<double>> arc(n+1,vector<double>(n+1));
    vector<double> left(n+1), right(n+1);
#ifdef WITH_ASSIGN
    if (int(assignment_search::sourcePrice.size()) == n+1) {
        left = assignment_search::sourcePrice;
        right = assignment_search::destPrice;
    }
#endif
    for (int i = 0; i <= n; ++i) for (int j = 0; j <= n; ++j) {
        int a = reverseOrder ? j : i, b = reverseOrder ? i : j;
        double v = (a < n && b < n) ? -S[a][b] + .002*d.coefficient*R[a][b] : 0;
        arc[i][j] = v-left[a]-right[b];
    }
    vector<State> beam;
    beam.push_back(move(root));
    vector<Step> steps;
    steps.reserve(n*width);
    const double costScale = costWeight*d.coefficient / budget;
    for (int k = 0; k < n; ++k) {
        if (elapsed() >= until) return false;
        vector<Candidate> children;
        children.reserve((n-k)*beam.size());
        for (int p = 0; p < int(beam.size()); ++p) {
            const State &s = beam[p];
            int limit = k, count = s.due[k];
            while (limit+1 < n && count < limit-k+1) count += s.due[++limit];
            const auto &ore = arc[s.last < 0 ? n : s.last];
            for (int i = 0; i < n; ++i) if (!s.degree[i] && low[i] <= k && high[i] <= limit) {
                double value = s.value + ore[i] + costScale*s.loss[i];
                if (k+1 == n) value += arc[i][n];
                children.push_back({value,s.used^salt[i]^endSalt[i],p,i});
            }
        }
        if (children.empty()) return false;
        int keep = min(int(children.size()),width*5);
        if (keep < int(children.size())) nth_element(children.begin(),children.begin()+keep,children.end());
        sort(children.begin(),children.begin()+keep);
        vector<State> next;
        next.reserve(width);
        unordered_set<unsigned long long> seen;
        for (int x = 0; x < keep && int(next.size()) < width; ++x) {
            const auto &c = children[x];
            if (!seen.insert(c.key).second) continue;
            next.push_back(beam[c.source]);
            auto &s = next.back();
            int i = c.next;
            steps.push_back({s.path,i});
            s.path = int(steps.size())-1;
            s.used ^= salt[i]; s.last = i; s.value = c.value;
            s.degree[i] = -1;
            --s.due[high[i]];
            for (int j : succs[i]) --s.degree[j];
            if (reverseOrder) {
                for (int j = 0; j < n; ++j) s.loss[j] -= d.regret[i][j];
            } else {
                for (int j = 0; j < n; ++j) s.loss[j] -= d.regret[j][i];
            }
        }
        beam.swap(next);
    }
    vector<int> order(n);
    for (const auto &s : beam) {
        int k = reverseOrder ? 0 : n-1;
        for (int p = s.path; p >= 0; p = steps[p].prev) {
            order[k] = steps[p].vertex;
            k += reverseOrder ? 1 : -1;
        }
        consider(order);
    }
    return true;
}
}

void beamSeeds(double until) {
    if (elapsed() >= until || n <= 1) return;
    const double left = until-elapsed();
    const int width = max(4,min(400,int(5e6*left/(n*double(n)))));
    const double weights[] = {1.0,1.0,3.0,0.35};
    for (int i = 0; i < 4 && elapsed() < until; ++i)
        if (!route_beam::run(i%2!=0,width,weights[i],until)) break;
}
