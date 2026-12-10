// Reconnect entire contiguous route fragments; the subset determines both the
// position and cumulative output at which the next fragment begins.
namespace route_fragments {
struct Segment {
    int left, right, first, last, startLo, startHi, needs = 0;
    long long outputs = 0, prices = 0;
};

vector<int> propose(const vector<int>& order, const vector<int>& cuts, double gain,
                    double costPenalty, double until) {
    const int m = int(cuts.size())-1, full = (1<<m)-1;
    vector<Segment> blocks;
    vector<int> which(n,-1);
    for (int k = 0; k < m; ++k) {
        int l = cuts[k], h = cuts[k+1];
        Segment b{l,h,order[l],order[h-1],0,n-1};
        for (int i = l; i < h; ++i) {
            int u = order[i];
            b.startLo=max(b.startLo,lo[u]-(i-l));
            b.startHi=min(b.startHi,hi[u]-(i-l));
            b.outputs+=O[u]; b.prices+=P[u]; which[u]=k;
        }
        blocks.push_back(b);
    }
    for (int i = cuts.front(); i < cuts.back(); ++i) {
        int u = order[i], k = which[u];
        for (int v : pred[u]) if (which[v]>=0 && which[v]!=k) blocks[k].needs |= 1<<which[v];
    }
    auto weight=[&](int a,int b) { return S[a][b] - 0.002*gain*R[a][b]; };
    vector<double> edges(m*m), terminal(m), initial(m);
    for (int a = 0; a < m; ++a) {
        if (cuts.front()) initial[a] = weight(order[cuts.front()-1],blocks[a].first);
        if (cuts.back()<n) terminal[a] = weight(blocks[a].last,order[cuts.back()]);
        for (int b = 0; b < m; ++b) edges[a*m+b]=weight(blocks[a].last,blocks[b].first);
    }
    vector<double> dp((full+1)*m,-1e100);
    vector<signed char> parent((full+1)*m,-1);
    vector<int> lengths(full+1);
    vector<long long> outputs(full+1);
    const double costScale = gain*costPenalty/budget;
    for (int mask = 0; mask < full; ++mask) {
        if ((mask&255)==0 && elapsed()>=until) return {};
        if (mask) {
            int i=__builtin_ctz((unsigned)mask), rest=mask&(mask-1);
            lengths[mask]=lengths[rest]+blocks[i].right-blocks[i].left;
            outputs[mask]=outputs[rest]+blocks[i].outputs;
        }
        int pos = cuts.front()+lengths[mask];
        for (int opts = full^mask; opts; opts &= opts-1) {
            int j=__builtin_ctz((unsigned)opts), bit=1<<j;
            const auto& b=blocks[j];
            if (b.startLo>pos || b.startHi<pos || (b.needs&~mask)) continue;
            double best = mask ? -1e100 : initial[j];
            int bestLast = -1;
            for (int used=mask;used;used&=used-1) {
                int last=__builtin_ctz((unsigned)used);
                double v=dp[mask*m+last]+edges[last*m+j];
                if(v>best) {best=v;bestLast=last;}
            }
            if (best<=-1e99) continue;
            int idx=(mask|bit)*m+j;
            dp[idx]=best - costScale*(outputs[mask]*b.prices);
            parent[idx]=(signed char)bestLast;
        }
    }
    double best=-1e100; int last=-1;
    for (int i=0;i<m;++i) if(dp[full*m+i]+terminal[i]>best) {
        last=i; best=dp[full*m+i]+terminal[i];
    }
    if (last<0 || best < -1e99) return {};
    vector<int> answer=order;
    int write=cuts.back(), mask=full;
    while(mask) {
        const auto& b=blocks[last];
        write-=b.right-b.left;
        copy(order.begin()+b.left,order.begin()+b.right,answer.begin()+write);
        int prev=parent[mask*m+last];
        mask^=1<<last; last=prev;
    }
    return answer;
}
}

void fragmentImprove(vector<int> current, double until) {
    if (n<4 || int(current.size())!=n) return;
    auto e=evaluate(current);
    for (int round=0;elapsed()<until;++round) {
        const int m=min(n,8+int(rng()%5));
        int span=n;
        if (round%3 != 0) {
            int bound=min(n,round%3==1 ? 3*m : 8*m);
            span=m+int(rng()%(bound-m+1));
        }
        int l=rng()%(n-span+1), h=l+span;
        double gain=max(1.,Qsum+e.gain);
        vector<pair<double,int>> cutsByPriority;
        double bias=round%4==0 ? 1. : 0.0;
        if (round%4==1) bias=0.35;
        for (int i=l+1;i<h;++i) {
            int a=current[i-1], b=current[i];
            double loss=-S[a][b]+.002*gain*R[a][b];
#ifdef WITH_ASSIGN
            if (int(assignment_search::sourcePrice.size())==n+1) {
                loss -= assignment_search::sourcePrice[a]+assignment_search::destPrice[b];
            }
#endif
            cutsByPriority.emplace_back(bias*loss + 60.0*double(rng())/mt19937::max(),i);
        }
        vector<int> cuts{l,h};
        auto addCut = [&](int pos) {
            if(pos>l && pos<h && int(cuts.size())<m+1 &&
               find(cuts.begin(),cuts.end(),pos)==cuts.end()) cuts.push_back(pos);
        };
        if (round%3 != 2) {
            // A promising directed edge only becomes available if we cut
            // just after its source AND just before its destination. Expose
            // both, plus a short movable segment around either endpoint.
            for (int p=0; p<m/3; ++p) {
                int first=l+rng()%(span-1), a=current[first];
                double best=-1e99; int second=-1;
                for(int tries=0;tries<32;++tries) {
                    int j=l+rng()%span;
                    if(j==first || j==first+1) continue;
                    int b=current[j];
                    bool canMeet=max(lo[a],lo[b]-1)<=min(hi[a],hi[b]-1);
                    if(!canMeet) continue;
                    double v=S[a][b]-.002*gain*R[a][b];
                    if(first+1<n) {
                        int old=current[first+1];
                        v-=.45*(S[a][old]-.002*gain*R[a][old]);
                    }
                    if(j>0) {
                        int old=current[j-1];
                        v-=.45*(S[old][b]-.002*gain*R[old][b]);
                    }
                    if(v>best){best=v;second=j;}
                }
                if(second>=0) {
                    addCut(first+1);addCut(second);
                    if(rng()&1) addCut(second+1+rng()%2);
                    else addCut(first-int(rng()%2));
                }
            }
        }
        sort(cutsByPriority.begin(),cutsByPriority.end(),greater<pair<double,int>>());
        for (const auto& item:cutsByPriority) {
            if (int(cuts.size())==m+1) break;
            addCut(item.second);
        }
        sort(cuts.begin(),cuts.end());
        double penalty=e.cost>budget ? (round%3==0 ? 3.0 : 200.0) : 1.;
        auto candidate=route_fragments::propose(current,cuts,gain,penalty,until);
        if(candidate.empty()) continue;
        auto v=evaluate(candidate);
        if (!v.structural) continue;
        consider(candidate);
        bool accept=e.cost>budget ? (v.cost<=budget || v.cost<e.cost)
                                  : (v.cost<=budget && v.objective>e.objective+1e-12);
        if(accept){current.swap(candidate);e=v;}
    }
}
