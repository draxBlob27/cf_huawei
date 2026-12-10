#include <bits/stdc++.h>
using namespace std;
int n;
long long budget,L0;
vector<int> O,P,D,lo,hi;
vector<vector<int>> pred,succ;
vector<vector<double>> S,R;
double Qsum;
mt19937 rng(227341021);
const auto started = chrono::steady_clock::now();
double elapsed() {
    return chrono::duration<double>(chrono::steady_clock::now()-started).count();
}
#ifndef SEARCH_SECONDS
#define SEARCH_SECONDS 4.65
#endif
const double deadline = SEARCH_SECONDS;
struct Evaluation {
    long long cost=0;
    double gain=0, risk=0, objective=-1e100;
    bool structural=false;
};
Evaluation evaluate(const vector<int>& route) {
    Evaluation e;
    if ((int)route.size()!=n) return e;
    vector<int> pos(n,-1);
    long long tokens=L0;
    for(int i=0;i<n;i++){
        int v=route[i];
        if(v<0 || v>=n || i<lo[v] || i>hi[v] || pos[v]!=-1) return e;
        pos[v]=i;
        for(int u:pred[v]) if(pos[u]<0) return e;
        e.cost+=tokens*P[v]+1LL*O[v]*D[v];
        tokens+=O[v];
        if(i){ e.gain+=S[route[i-1]][v]; e.risk+=R[route[i-1]][v]; }
    }
    e.structural=true;
    e.objective=log(max(1e-200,Qsum+e.gain)) - e.cost/double(budget) - 0.002*e.risk;
    return e;
}
vector<int> bestRoute,cheapRoute;
double bestValue=-1e100;
long long cheapCost=LLONG_MAX;
vector<int> runBest; double runValue=-1e100; bool recordRun=false;
void consider(const vector<int>& order) {
    auto e=evaluate(order);
    if(!e.structural) return;
    if(recordRun && e.cost<=budget && e.objective>runValue){runValue=e.objective;runBest=order;}
    if(e.cost<cheapCost){cheapCost=e.cost;cheapRoute=order;}
    if(e.cost<=budget && e.objective>bestValue){bestValue=e.objective;bestRoute=order;}
}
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
// Move two disjoint blocks past each other, preserving the order within each block.
// With an empty middle block this is a rotation and includes one-agent relocation.
namespace route_search {
struct Route {
    vector<int> a, pos;
    vector<long long> op, pp;
    long long cost = 0;
    double gain = 0, risk = 0;

    explicit Route(const vector<int>& start)
        : a(start), pos(n), op(n+1), pp(n+1), gain(Qsum) {
        refresh(0,n);
        for (int j=0;j<n;++j) {
            int u=a[j];
            cost += (L0+op[j])*P[u]+1LL*O[u]*D[u];
            if (j) { gain+=S[a[j-1]][u]; risk+=R[a[j-1]][u]; }
        }
    }

    void refresh(int l,int r) {
        for(int j=l;j<r;++j) {
            int v=a[j]; pos[v]=j;
            op[j+1]=op[j]+O[v]; pp[j+1]=pp[j]+P[v];
        }
    }

    long long invert(int l,int m,int q,int r) const {
        return (op[r]-op[q])*(pp[m]-pp[l])-(op[m]-op[l])*(pp[r]-pp[q]);
    }

    bool edgeBetween(int l,int m,int q,int r) const {
        if(m==l || q==r) return false;
        if(m-l <= r-q) {
            for(int j=l;j<m;++j)
                for(int v:succ[a[j]]) if(pos[v]>=q && pos[v]<r) return true;
        } else {
            for(int j=q;j<r;++j)
                for(int u:pred[a[j]]) if(pos[u]>=l && pos[u]<m) return true;
        }
        return false;
    }

    bool shifted(int l,int r,int by) const {
        if(by>0) {
            for(int i=l;i<r;++i) if(i+by>hi[a[i]]) return false;
        } else if(by<0) {
            for(int i=l;i<r;++i) if(i+by<lo[a[i]]) return false;
        }
        return true;
    }

    bool feasible(int l,int m,int q,int r) const {
        // A B C -> C B A. Check all changed interval and precedence relations.
        return shifted(l,m,r-m) && shifted(q,r,l-q) && shifted(m,q,r-q-(m-l))
            && !edgeBetween(l,m,m,q) && !edgeBetween(l,m,q,r) && !edgeBetween(m,q,q,r);
    }

    void change(int l,int m,int q,int r) {
        if(m==q) rotate(a.begin()+l,a.begin()+m,a.begin()+r);
        else if(m-l==r-q) swap_ranges(a.begin()+l,a.begin()+m,a.begin()+q);
        else {
            rotate(a.begin()+l,a.begin()+q,a.begin()+r);
            rotate(a.begin()+l+(r-q),a.begin()+m+(r-q),a.begin()+r);
        }
        refresh(l,r);
    }
};

struct Neighbors {
    vector<vector<int>> out,in;
    Neighbors() : out(n),in(n) {
        int count=min(n-1,24);
        double gainScale=max(1.0,Qsum+80.0*(n-1));
        for(int u=0;u<n;++u) {
            vector<pair<double,int>> x,y;
            for(int v=0;v<n;++v) if(v!=u) {
                x.push_back({-S[u][v]+.002*gainScale*R[u][v],v});
                y.push_back({-S[v][u]+.002*gainScale*R[v][u],v});
            }
            partial_sort(x.begin(),x.begin()+count,x.end());
            partial_sort(y.begin(),y.begin()+count,y.end());
            for(int k=0;k<count;++k) { out[u].push_back(x[k].second); in[u].push_back(y[k].second); }
        }
    }
};
}

void improve(vector<int> order,double until) {
    using namespace route_search;
    if((int)order.size()!=n || n<2 || elapsed()>=until) return;
    static const Neighbors nbr;
    unsigned bits=rng()|1U;
    auto next=[&]() { bits^=bits<<13;bits^=bits>>17;bits^=bits<<5;return bits; };
    auto pick=[&](int k)->int { return (uint64_t(next())*k)>>32; };
    Route cur(order);
    vector<int> best=order;
    long long bestCost=cur.cost;
    auto objective=[&](double g,double e,long long c) {
        return log(max(g,1e-20))-.002*e-double(c)/budget;
    };
    double bestScore=objective(cur.gain,cur.risk,cur.cost);
    double begin=elapsed();
    double duration=max(1e-6,until-begin);
    int cycles=max(1,min(20,int(duration/(.07+.00075*n))));
    double temp=0,invBudget=1.0/budget;
    int phase=-1, accepted=0;
    const int K=(int)nbr.out[0].size();
    unsigned step=0;
    for(;;++step) {
        if((step&255)==0) {
            double t=(elapsed()-begin)/duration;
            if(t>=1) break;
            int p=min(cycles-1,int(t*cycles));
            if(p!=phase) {
                if(phase>=0) cur=Route(best);
                phase=p;
            }
            double fraction=t*cycles-p;
            // Alternating short reheats with cooling improves both random and structured paths.
            double energyUnit=.25/max(1,n)+.00045;
            double heat=(p%3==1?1.1:(p%3==2?.55:.22));
            temp=heat*energyUnit*exp(-4.8*fraction);
        }
        int l,m,q,r;
        unsigned kind=pick(100);
        if(kind<74) {
            int len=1, k=pick(100);
            if(k<38) len=2+pick(3);
            else if(k<47) len=5+pick(9);
            else if(k<51) len=2+pick(max(1,n/3));
            len=min(len,n-1);
            int i=pick(n-len+1), target;
            if(kind<35) {
                int rank=pick(K);
                if(pick(2)) rank=min(rank,pick(K));
                if(pick(2)) target=cur.pos[nbr.in[cur.a[i]][rank]]+1;
                else target=cur.pos[nbr.out[cur.a[i+len-1]][rank]];
            } else if(kind<59) {
                int radius=min(n,max(3,2+pick(28)));
                target=clamp(i+pick(2*radius+1)-radius,0,n);
            } else target=pick(n+1);
            if(target>=i && target<=i+len) continue;
            if(target<i) { l=target;m=q=i;r=i+len; }
            else { l=i;m=q=i+len;r=target; }
        } else {
            int i=pick(n), j;
            if(kind<86 && i>0) j=cur.pos[nbr.out[cur.a[i-1]][pick(K)]];
            else if(kind<94) j=clamp(i+pick(31)-15,0,n-1);
            else j=pick(n);
            if(i==j) continue;
            if(i>j) swap(i,j);
            int h=1, k=1;
            if(kind>=90 && pick(3)) {
                h=1+pick(min(5,j-i)); k=1+pick(min(5,n-j));
            }
            l=i;m=i+h;q=j;r=j+k;
        }
        // Cheap endpoint bounds reject many constrained moves before scoring.
        if(l+(r-m)>hi[cur.a[l]] || l<lo[cur.a[q]]) continue;
        long long dc=cur.invert(l,m,q,r);
        if(m<q) dc+=cur.invert(l,m,m,q)+cur.invert(m,q,q,r);
        double dg=0,de=0;
        auto add=[&](int i,int j,int sign) {
            if(i>=0 && j<n) {
                int u=cur.a[i],v=cur.a[j];
                dg+=sign*S[u][v];de+=sign*R[u][v];
            }
        };
        add(l-1,l,-1); add(l-1,q,1);
        add(r-1,r,-1); add(m-1,r,1);
        if(m==q) { add(m-1,q,-1); add(r-1,l,1); }
        else {
            add(m-1,m,-1);add(q-1,q,-1);
            add(r-1,m,1);add(q-1,l,1);
        }
        long long nc=cur.cost+dc;
        double dscore;
        if(cur.cost>budget && nc>budget) {
            dscore=-32.*double(dc)*invBudget;
            if(dc==0) dscore=(dg/max(1.,cur.gain)-.002*de)*.1;
        } else if(cur.cost>budget) dscore=1.;
        else {
            if(nc>budget) continue;
            double ratio=dg/max(cur.gain,1e-20);
            // For small relative changes the first three Taylor terms give sub-nanopoint
            // precision. For larger changes use the exact log difference.
            double logDelta=cur.gain<=1e-12 || cur.gain+dg<=1e-12?
                log(max(1e-20,cur.gain+dg))-log(max(1e-20,cur.gain)):
                (abs(ratio)<.0005?ratio*(1.-ratio*(.5-ratio/3.)):log1p(ratio));
            dscore=logDelta-.002*de-double(dc)*invBudget;
        }
        if(dscore<0 && (dscore < -12*temp || double(next())*(1./4294967296.)>=exp(dscore/temp))) continue;
        if(!cur.feasible(l,m,q,r)) continue;
        cur.change(l,m,q,r);
        cur.gain+=dg;cur.risk+=de;cur.cost=nc;
        ++accepted;
        double score=objective(cur.gain,cur.risk,nc);
        if((nc<=budget && (bestCost>budget || score>bestScore+1e-13))
           || (nc>budget && bestCost>budget && (nc<bestCost || (nc==bestCost && score>bestScore)))) {
            bestCost=nc;bestScore=score;best=cur.a;
        }
    }
    consider(best);
}
namespace route_dp {
using i64 = long long;
constexpr double impossible = -1e100;
struct Value {
    i64 cost = 0;
    double gain = 0, risk = 0;
    double rank() const {
        if (cost > budget) return -1e10 - double(cost-budget)/budget;
        return log(max(1e-100,Qsum+gain)) - double(cost)/budget - .002*risk;
    }
};
Value evaluate(const vector<int>& a) {
    Value v;
    i64 tokens=L0;
    for (int i=0;i<n;++i) {
        int j=a[i];
        v.cost += tokens*P[j] + i64(O[j])*D[j];
        tokens += O[j];
        if(i) { v.gain += S[a[i-1]][j]; v.risk += R[a[i-1]][j]; }
    }
    return v;
}

// A subset state schedules exactly the agents occupying the selected positions.
// All fixed-to-variable token charges belong to the corresponding position.
struct Slots {
    int m, full;
    vector<int> a, slots, id, needs, eligible, prefixOutput, count;
    vector<vector<i64>> charge;
    vector<vector<double>> g, r, edge, fixed;
    vector<double> dp;
    vector<int> adjacent;
    vector<vector<int>> possible;
    double wg=0,wc=0,wr=0,root=impossible;
    Slots(const vector<int>& order,const vector<int>& positions)
        :m(int(positions.size())),full((1<<m)-1),a(order),slots(positions),
         id(m),needs(m),eligible(m),prefixOutput(full+1),count(full+1),
         charge(m,vector<i64>(m)),g(m,vector<double>(m)),r(g),edge(g),fixed(g),adjacent(m),
         possible(m) {
        vector<int> idx(n,-1), pos(n);
        for(int i=0;i<n;i++) pos[a[i]]=i;
        for(int i=0;i<m;i++) { id[i]=a[slots[i]]; idx[id[i]]=i; }
        vector<i64> before(n+1),after(n+1);
        for(int i=0;i<n;i++) before[i+1]=before[i]+(idx[a[i]]<0?O[a[i]]:0);
        for(int i=n-1;i>=0;i--) after[i]=after[i+1]+(idx[a[i]]<0?P[a[i]]:0);
        for(int j=0;j<m;j++) {
            int u=id[j], l=lo[u], h=hi[u];
            for(int v:pred[u]) {
                if(idx[v]>=0) needs[j] |= 1<<idx[v];
                else l=max(l,pos[v]+1);
            }
            for(int v:succ[u]) if(idx[v]<0) h=min(h,pos[v]-1);
            for(int k=0;k<m;k++){
                int s=slots[k];
                if(s>=l && s<=h) {
                    eligible[k] |= 1<<j;
                    possible[k].push_back(j);
                }
                charge[k][j]=P[u]*before[s]+i64(O[u])*after[s+1];
                if(s>0 && idx[a[s-1]]<0) {g[k][j]+=S[a[s-1]][u];r[k][j]+=R[a[s-1]][u];}
                if(s+1<n && idx[a[s+1]]<0) {g[k][j]+=S[u][a[s+1]];r[k][j]+=R[u][a[s+1]];}
            }
        }
        for(int k=1;k<m;k++) adjacent[k]=slots[k-1]+1==slots[k];
        for(int mask=1;mask<=full;mask++) {
            int prior=mask&(mask-1);
            count[mask]=count[prior]+1;
            prefixOutput[mask]=prefixOutput[prior]+O[id[__builtin_ctz((unsigned)mask)]];
        }
    }
    double add(int mask,int k,int j) const {
        return fixed[k][j] - wc*(i64(prefixOutput[mask])*P[id[j]]);
    }
    double tail(int mask,int last) const {return dp[size_t(mask)*m+last];}

    bool solve(double gainWeight,double costWeight,double riskWeight,double until,vector<int>& result) {
        wg=gainWeight; wc=costWeight; wr=riskWeight;
        for(int k=0;k<m;k++)for(int j=0;j<m;j++){
            fixed[k][j]=wg*g[k][j]-wr*r[k][j]-wc*charge[k][j];
            edge[k][j]=wg*S[id[k]][id[j]]-wr*R[id[k]][id[j]];
        }
        dp.assign(size_t(full+1)*m,impossible);
        for(int i=0;i<m;i++)dp[size_t(full)*m+i]=0;
        root=impossible;
        for(int mask=full-1;mask>=0;--mask){
            if((mask&255)==0 && elapsed()>=until) return false;
            int k=count[mask], options=eligible[k]&~mask;
            auto* row=dp.data()+size_t(mask)*m;
            double best=impossible;
            while(options){
                int b=options&-options, j=__builtin_ctz((unsigned)b);
                options-=b;
                if((needs[j]&~mask)!=0)continue;
                double future=tail(mask|b,j);
                if(future<=impossible*.5)continue;
                double val=add(mask,k,j)+future;
                if(!adjacent[k]) best=max(best,val);
                else{
                    for(int left=mask;left;left&=left-1){
                        int last=__builtin_ctz((unsigned)left);
                        row[last]=max(row[last],val+edge[last][j]);
                    }
                }
            }
            if(!adjacent[k]){
                if(!mask) root=best;
                else for(int left=mask;left;left&=left-1) row[__builtin_ctz((unsigned)left)]=best;
            }
        }
        if(root<=impossible*.5)return false;
        result=a;
        int mask=0,last=-1;
        for(int k=0;k<m;k++){
            double highest=impossible;
            int at=-1;
            for(int j:possible[k]){
                if((mask&(1<<j)) || (needs[j]&~mask))continue;
                double v=tail(mask|(1<<j),j)+add(mask,k,j)+(adjacent[k]?edge[last][j]:0.);
                if(v>highest){highest=v;at=j;}
            }
            if(at<0)return false;
            result[slots[k]]=id[at];
            mask|=1<<at;last=at;
        }
        return true;
    }
};
}
bool exactSmall(double until) {
    using namespace route_dp;
    if(n>18 || elapsed()>=until)return false;
    vector<int> ident(n);
    iota(ident.begin(),ident.end(),0);
    if(n==1) { consider(ident); return true; }
    Slots w(ident,ident);
    vector<int> x,best;
    Value bv;
    double bestRank=impossible;
    auto accept=[&](const vector<int>& a){
        Value v=route_dp::evaluate(a);
        if(v.cost<=budget && (best.empty() || v.rank()>bestRank)) {
            best=a;bv=v;bestRank=v.rank();consider(best);
        }
        return v;
    };
    double center=max(1.,Qsum+80*(n-1));
    if(!w.solve(1/center,1./budget,.002,until,x))return false;
    Value candidate=accept(x);
    if(candidate.cost>budget){
        if(!w.solve(0,1,0,until,x))return false;
        accept(x);
        double low=1,high=64;
        for(int k=0;k<4;k++){
            double penalty=sqrt(low*high);
            if(!w.solve(1/center,penalty/budget,.002,until,x))return false;
            if(accept(x).cost>budget)low=penalty;
            else high=penalty;
        }
    }
    if(best.empty())return false;
    center=max(1e-10,Qsum+bv.gain);
    if(!w.solve(1/center,1./budget,.002,until,x))return false;
    candidate=accept(x);
    if(candidate.cost<=budget && abs(Qsum+candidate.gain-center)<1e-8 && center>1e-9)return true;
    // The tangent to log(x) is a global upper bound. The same subset table
    // bounds every completion of each DFS prefix, including under the budget.
    i64 base=0;
    for(int j=0;j<n;j++)base+=L0*P[j]+i64(O[j])*D[j];
    double off=log(center)+(Qsum-center)/center-double(base)/budget;
    int visits=0;
    bool expired=false;
    auto dfs=[&](auto&& self,int mask,int last,i64 cost,double accumulated)->void{
        if(expired || cost>budget)return;
        if((++visits&255)==0 && elapsed()>=until){expired=true;return;}
        int k=w.count[mask];
        if(mask==w.full){accept(x);return;}
        double remaining=mask?w.tail(mask,last):w.root;
        if(off+accumulated+remaining<bestRank-1e-11)return;
        for(int j:w.possible[k]){
            int bit=1<<j;
            if((mask&bit) || (w.needs[j]&~mask))continue;
            double val=w.add(mask,k,j)+(k?w.edge[last][j]:0.);
            if(off+accumulated+val+w.tail(mask|bit,j)<bestRank-1e-11)continue;
            x[k]=j;
            self(self,mask|bit,j,cost+i64(w.prefixOutput[mask])*P[j],accumulated+val);
        }
    };
    dfs(dfs,0,-1,base,0);
    return !expired;
}

void windowSearch(vector<int> order,double until) {
    using namespace route_dp;
    if(n<3 || elapsed()>=until)return;
    Value current=route_dp::evaluate(order);
    for(int it=0;elapsed()<until;it++){
        int width=min(n,9+int(rng()%4));
        int mode=it%5;
        vector<int> slots;
        if(mode<=1 || n<=width) {
            int base=rng()%(n-width+1);
            for(int k=0;k<width;k++)slots.push_back(base+k);
        }else{
            // Vary scattered and contiguous fragments. Intervening fixed
            // agents still contribute all their directed edges and token costs.
            vector<char> used(n);
            while(int(slots.size())<width) {
                int base=rng()%n;
                int len=mode==2?1:2+int(rng()%4);
                for(int s=base;s<n && s<base+len && int(slots.size())<width;s++)
                    if(!used[s]) {used[s]=true;slots.push_back(s);}
            }
            sort(slots.begin(),slots.end());
        }
        Slots w(order,slots);
        vector<int> proposal;
        double penalty=current.cost>budget && it%3!=0 ? 100 : 1;
        if(!w.solve(1/max(1e-10,Qsum+current.gain),penalty/budget,.002,until,proposal))break;
        Value v=route_dp::evaluate(proposal);
        if(v.rank()>current.rank()+1e-13){
            order.swap(proposal);current=v;
            if(v.cost<=budget)consider(order);
        }
    }
}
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
        if (mode) {
            const double strength[] = {0.0,100.0,30.0,300.0,10.0};
            for (int i = 0; i < n; ++i) {
                for (int j = 0; j < n; ++j) {
                    if (cost[i][j] < forbid) {
                        double gap = double(pos[j]-pos[i]-1) / n;
                        cost[i][j] += strength[mode] * abs(gap);
                    }
                }
                cost[n][i] += strength[mode] * pos[i] / n;
                cost[i][n] += strength[mode] * (n-1-pos[i]) / n;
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
// Maintain distinct local optima to mix paths from different starting routes.
namespace elite {
struct Entry { vector<int> route, next; double quality; };
vector<Entry> pool;
void save(const vector<int>& path) {
    auto e=evaluate(path);
    if(!e.structural || e.cost>budget)return;
    vector<int> next(n,n);
    for(int k=1;k<n;k++)next[path[k-1]]=path[k];
    int near=-1,match=-1;
    for(int k=0;k<(int)pool.size();k++){
        int same=0;for(int i=0;i<n;i++)same+=next[i]==pool[k].next[i];
        if(same>match){match=same;near=k;}
    }
    if(match*100>=n*83){
        if(e.objective<=pool[near].quality)return;
    }else if(pool.size()<8){
        pool.push_back({path,move(next),e.objective});return;
    }else {
        near=min_element(pool.begin(),pool.end(),[](const Entry& a,const Entry& b){return a.quality<b.quality;})-pool.begin();
        if(e.objective<=pool[near].quality)return;
    }
    pool[near]={path,move(next),e.objective};
}
vector<int> child(const vector<int>& first){
    if(pool.size()<2)return first;
    const Entry& other=pool[rng()%pool.size()];
    auto route=first;
    vector<int> pos(n),target(n);
    for(int i=0;i<n;i++){pos[route[i]]=i;target[other.route[i]]=i;}
    // Place one contiguous stretch in the second parent's relative order.
    // Inserting an available job forward never inverts a precedence shared by both.
    int left=rng()%n, size=2+rng()%max(2,n/2);
    vector<int> order(n);iota(order.begin(),order.end(),0);
    if(rng()%2) reverse(order.begin(),order.end());
    for(int i:order){
        int j=(left+i)%n;
        if(i>=size)continue;
        int u=other.route[j], at=pos[u];
        int after=j?pos[other.route[j-1]]+1:0;
        if(after>=at)continue;
        after=max(after,lo[u]);
        for(int v:pred[u])after=max(after,pos[v]+1);
        for(int k=at-1;k>=after;k--)if(hi[route[k]]==k){after=k+1;break;}
        if(after>=at)continue;
        rotate(route.begin()+after,route.begin()+at,route.begin()+at+1);
        for(int k=after;k<=at;k++)pos[route[k]]=k;
    }
    return route;
}
}
// Simultaneously reassign independent nonadjacent, equally sized path segments.
void assignSlots(vector<int> route,double until){
    auto cur=evaluate(route);if(!cur.structural)return;
    vector<int> pos(n),prefO(n+1),sufP(n+1),order(n),chosen,blocked(n);
    iota(order.begin(),order.end(),0);
    auto quality=[&](int a,int b){return a<0||b>=n?0.:S[a][b]-.002*(Qsum+cur.gain)*R[a][b];};
    int stamp=0;
    for(int it=0;elapsed()<until-.001;it++){
        int h=it%4==2?2:(it%4==3?3:1);if(h>=n)return;
        for(int i=0;i<n;i++){pos[route[i]]=i;prefO[i+1]=prefO[i]+O[route[i]];}
        for(int i=n-1;i>=0;i--)sufP[i]=sufP[i+1]+P[route[i]];
        shuffle(order.begin(),order.end(),rng);chosen.clear();++stamp;
        for(int i:order){
            if(i+h>n)continue;
            bool ok=true;
            for(int p=i;p<i+h;p++)if(blocked[p]==stamp){ok=false;break;}
            if(!ok)continue;
            chosen.push_back(i);
            for(int p=max(0,i-1);p<min(n,i+h+1);p++)blocked[p]=stamp;
            for(int p=i;p<i+h;p++){
                for(int u:pred[route[p]])blocked[pos[u]]=stamp;
                for(int u:succ[route[p]])blocked[pos[u]]=stamp;
            }
            if(chosen.size()==85)break;
        }
        int k=chosen.size();if(k<2)continue;
        vector<vector<double>> weights(k,vector<double>(k,1e20));
        double price=(cur.cost>budget?30.:1.)*max(1.,Qsum+cur.gain)/budget;
        for(int a=0;a<k;a++){
            int s=chosen[a],lower=0,upper=n-h;
            int out=prefO[s+h]-prefO[s],pin=sufP[s]-sufP[s+h];
            for(int j=0;j<h;j++){
                int v=route[s+j];lower=max(lower,lo[v]-j);upper=min(upper,hi[v]-j);
                for(int t:pred[v])if(pos[t]<s)lower=max(lower,pos[t]+1-j);
                for(int t:succ[v])if(pos[t]>=s+h)upper=min(upper,pos[t]-1-j);
            }
            for(int b=0;b<k;b++){
                int d=chosen[b];if(d<lower || d>upper)continue;
                double c=price*(1LL*pin*prefO[d]+1LL*out*sufP[d+h]);
                weights[a][b]=c-quality(d?route[d-1]:-1,route[s])-quality(route[s+h-1],d+h<n?route[d+h]:n);
            }
        }
        auto moves=assignment_search::cycleCover(weights,until);
        if(moves.empty())break;
        auto next=route;
        for(int j=0;j<k;j++)copy_n(route.begin()+chosen[j],h,next.begin()+chosen[moves[j]]);
        auto e=evaluate(next);
        auto improves=[&](const Evaluation& v){return v.structural && (cur.cost>budget?v.cost<cur.cost:v.cost<=budget && v.objective>cur.objective+1e-12);};
        if(improves(e)){route=move(next);cur=e;consider(route);continue;}
        // The bipartite matching decomposes into independent permutations of slots.
        // Even when their joint cost exceeds budget, individual cycles may improve.
        vector<bool> seen(k);
        for(int j=0;j<k;j++)if(!seen[j] && moves[j]!=j){
            next=route;
            int p=j;
            do{seen[p]=true;copy_n(route.begin()+chosen[p],h,next.begin()+chosen[moves[p]]);p=moves[p];}while(p!=j);
            e=evaluate(next);if(improves(e)){route=move(next);cur=e;consider(route);}
        }
    }
}
// A guided local search over directed three-cut moves. A promising new arc fixes
// two cut points. Enumerating the third considers relocations of arbitrary length.
namespace route_guided {
struct Move { int l=0,m=0,q=0,r=0; double delta=0; };
struct Search {
    route_search::Route cur;
    vector<int> storage,candidates,priority,permutation;
    int *a,width,K;
    vector<double> W,original,rowMax,colMax;
    vector<unsigned short> penalty;
    double gainScale,costRate,strength;
    vector<double> prevEdge;
    vector<int> lg;
    vector<vector<int>> spaceLeft,spaceRight;
    unsigned seed;
    bool constrained=false;
    explicit Search(const vector<int>& order)
        :cur(order),storage(n+2,n),priority(n),permutation(n),a(storage.data()+1),width(n+1),
         K(min(n-1,24)),W(width*width),original(width*width),rowMax(n,-1e90),
         colMax(n,-1e90),penalty(width*width),gainScale(max(1.,cur.gain)),
         costRate(gainScale/double(budget)),prevEdge(n+1),lg(n+1),seed(rng()|1U) {
        for(int i=2;i<=n;++i) lg[i]=1+lg[i>>1];
        spaceLeft.assign(lg[n]+1,vector<int>(n));
        spaceRight=spaceLeft;
        vector<pair<double,int>> ranked(n);
        for(int u=0;u<n;++u) {
            constrained|=!succ[u].empty();
            for(int v=0;v<n;++v) {
                double x=S[u][v]-.002*gainScale*R[u][v];
                original[u*width+v]=W[u*width+v]=x;
                if(u!=v && hi[u]+1>=lo[v] && lo[u]+1<=hi[v]) {
                    rowMax[u]=max(rowMax[u],x);colMax[v]=max(colMax[v],x);
                }
            }
        }
        candidates.assign(n*K,-1);
        for(int u=0;u<n;++u) {
            int count=0;
            for(int v=0;v<n;++v) if(u!=v && hi[u]+1>=lo[v] && lo[u]+1<=hi[v])
                ranked[count++]={-W[u*width+v]+.55*colMax[v],v};
            partial_sort(ranked.begin(),ranked.begin()+min(count,K),ranked.begin()+count);
            for(int i=0;i<min(K,count);++i) candidates[u*K+i]=ranked[i].second;
        }
        iota(permutation.begin(),permutation.end(),0);
        iota(priority.begin(),priority.end(),0);
        rebuild();
        double loss=0;
        for(int i=1;i<n;++i) loss+=regret(i);
        strength=max(1.2,min(25.,1.5+.27*loss/(n-1)));
    }
    unsigned random32() {seed^=seed<<13;seed^=seed>>17;seed^=seed<<5;return seed;}
    int pick(int lim){return (uint64_t(random32())*lim)>>32;}
    double weight(int u,int v) const {return W[u*width+v];}
    double regret(int i) const {
        int u=a[i-1],v=a[i];return max(0.,.5*(rowMax[u]+colMax[v])-original[u*width+v]);
    }
    void rebuild(){
        copy(cur.a.begin(),cur.a.end(),a);
        for(int i=0;i<=n;++i) {
            prevEdge[i]=weight(a[i-1],a[i]);
            if(i<n){spaceLeft[0][i]=i-lo[a[i]];spaceRight[0][i]=hi[a[i]]-i;}
        }
        for(int s=1;s<=lg[n];++s) {
            for(int i=0;i+(1<<s)<=n;++i) {
                int j=i+(1<<(s-1));
                spaceLeft[s][i]=min(spaceLeft[s-1][i],spaceLeft[s-1][j]);
                spaceRight[s][i]=min(spaceRight[s-1][i],spaceRight[s-1][j]);
            }
        }
    }
    inline int slack(const vector<vector<int>>& rmq,int l,int r) const {
        int k=lg[r-l];return min(rmq[k][l],rmq[k][r-(1<<k)]);
    }
    void rotation(int l,int m,int r,Move& best) const {
        int leftLen=m-l,rightLen=r-m;
        if(rightLen>slack(spaceRight,l,m) || leftLen>slack(spaceLeft,m,r)) return;
        long long dc=cur.invert(l,m,m,r);
        if(cur.cost<=budget && dc>budget-cur.cost) return;
        double d=weight(a[l-1],a[m])+weight(a[r-1],a[l])+weight(a[m-1],a[r])
            -prevEdge[l]-prevEdge[m]-prevEdge[r]-dc*costRate*(cur.cost>budget?60.:1.);
        if(d<=best.delta+1e-8) return;
        if(constrained && cur.edgeBetween(l,m,m,r)) return;
        best={l,m,m,r,d};
    }
    void swapTwo(int i,int j,Move& best) const {
        if(i<0 || i>=n || j<0 || j>=n || i==j) return;
        if(i>j) swap(i,j);
        if(i+1==j){rotation(i,j,j+1,best);return;}
        if(j>hi[a[i]] || i<lo[a[j]]) return;
        long long dc=cur.invert(i,i+1,j,j+1)+cur.invert(i,i+1,i+1,j)+cur.invert(i+1,j,j,j+1);
        if(cur.cost<=budget && dc>budget-cur.cost) return;
        double d=weight(a[i-1],a[j])+weight(a[j],a[i+1])+weight(a[j-1],a[i])+weight(a[i],a[j+1])
            -prevEdge[i]-prevEdge[i+1]-prevEdge[j]-prevEdge[j+1]-dc*costRate*(cur.cost>budget?60.:1.);
        if(d<=best.delta+1e-8 || (constrained && !cur.feasible(i,i+1,j,j+1))) return;
        best={i,i+1,j,j+1,d};
    }
    void anchored(int u,int v,Move& best) const {
        if(v<0 || v==u) return;
        int x=cur.pos[u],y=cur.pos[v];
        if(y==x+1) return;
        if(x<y) {
            int l=x+1,m=y;
            int end=min(n,m+slack(spaceRight,l,m));
            for(int r=m+1;r<=end;++r) {
                if((r-1)-(m-l)<lo[a[r-1]]) break;
                rotation(l,m,r,best);
            }
            m=x+1;int r=y;
            int lowest=max(0,m-slack(spaceLeft,m,r));
            for(l=m-1;l>=lowest;--l) {
                if(l+(r-m)>hi[a[l]]) break;
                rotation(l,m,r,best);
            }
        } else {
            int l=y,r=x+1;
            int m0=max(l+1,r-(hi[a[l]]-l));
            int m1=min(r-1,l+(r-1-lo[a[r-1]]));
            for(int m=m0;m<=m1;++m) rotation(l,m,r,best);
        }
        swapTwo(x+1,y,best);
        swapTwo(x,y-1,best);
    }
    void apply(const Move& move) {
        cur.change(move.l,move.m,move.q,move.r);
        cur.gain=Qsum;cur.risk=0;cur.cost=0;
        for(int i=0;i<n;++i) {
            int u=cur.a[i];
            cur.cost+=(L0+cur.op[i])*P[u]+1LL*O[u]*D[u];
            if(i) {cur.gain+=S[cur.a[i-1]][u];cur.risk+=R[cur.a[i-1]][u];}
        }
        rebuild();
    }
    void penalize(int count) {
        for(int j=0;j<count;++j) {
            int target=1;double best=-1;
            for(int i=1;i<n;++i) {
                int h=a[i-1]*width+a[i];
                double utility=(6.+regret(i))/(1.+penalty[h]);
                if(utility>best){best=utility;target=i;}
            }
            int h=a[target-1]*width+a[target];
            ++penalty[h];W[h]=original[h]-strength*penalty[h];prevEdge[target]=W[h];
        }
    }
};
}

void guidedSearch(vector<int> order,double until) {
    if((int)order.size()!=n || n<3 || elapsed()>=until) return;
    route_guided::Search g(order);
    vector<int> best=order;
    auto value=[&](){return log(max(1e-20,g.cur.gain))-.002*g.cur.risk-double(g.cur.cost)/budget;};
    long long bestCost=g.cur.cost;double bestValue=value();
    int sweeps=0,stalled=0;
    while(elapsed()<until) {
        for(int p=n-1;p>0;--p) swap(g.permutation[p],g.permutation[g.pick(p+1)]);
        int changes=0;
        for(int p=0;p<n;++p) {
            if((p&7)==0 && elapsed()>=until) break;
            int u=g.permutation[p];
            route_guided::Move move;
            int take=min(g.K,sweeps%5==4?20:9);
            for(int j=0;j<take;++j) g.anchored(u,g.candidates[u*g.K+j],move);
            // Local candidate arcs matter when narrow windows or a tight cost budget
            // make the best global adjacency unreachable.
            int x=g.cur.pos[u];
            g.anchored(u,g.a[g.pick(n)],move);
            for(int j=0;j<3;++j) g.anchored(u,g.a[clamp(x+g.pick(19)-9,0,n-1)],move);
            if(move.delta<=0) continue;
            g.apply(move);++changes;
            double val=value();
            if((g.cur.cost<=budget && (bestCost>budget || val>bestValue+1e-13))
               || (g.cur.cost>budget && bestCost>budget && g.cur.cost<bestCost)) {
                best=g.cur.a;bestCost=g.cur.cost;bestValue=val;stalled=0;
            }
        }
        ++sweeps; ++stalled;
        if(changes<max(2,n/30)) g.penalize(max(2,n/42));
        if(stalled>=20 && sweeps%5==0) {
            g.cur=route_search::Route(best);g.rebuild();g.penalize(max(3,n/20));stalled=0;
        }
    }
    consider(best);
}
// Exact subset DP for the overlapping position windows. Non-overlapping
// intervals reuse the same bit; after placing every expiring job, its bit
// is cleared for the next layer.
namespace window_frontier {
using Mask = unsigned long long;
struct Node {
    Mask mask;
    int last, trace;
    long long tokens;
    double value;
};
struct Trace { int prev, vertex; };
struct Layer {
    Mask active = 0, expires = 0;
    vector<int> vertex;
    vector<Mask> needs;
};
struct Layout {
    vector<Layer> layer;
    vector<int> lane;
    bool possible = true;
    Layout() : layer(n), lane(n) {
        const auto& d=construction::instance();
        auto low=d.earliest,high=d.latest;
        // All transitive ancestors need distinct slots before this agent;
        // apply their release dates when computing the earliest completion.
        vector<int> latestOrder(n), earliestOrder(n), topo(n);
        iota(topo.begin(),topo.end(),0); earliestOrder=latestOrder=topo;
        sort(topo.begin(),topo.end(),[&](int i,int j){return low[i]<low[j];});
        for(int round=0;round<2;++round) {
            sort(earliestOrder.begin(),earliestOrder.end(),[&](int i,int j){return low[i]<low[j];});
            sort(latestOrder.begin(),latestOrder.end(),[&](int i,int j){return high[i]>high[j];});
            auto oldLow=low,oldHigh=high;
            for(int v:topo) {
                int start=0,finish=n-1;
                for(int a:earliestOrder) if(d.reaches[a][v]) start=max(start,oldLow[a])+1;
                for(int a:latestOrder) if(d.reaches[v][a]) finish=min(finish,oldHigh[a])-1;
                low[v]=max(low[v],start);
                high[v]=min(high[v],finish);
            }
        }
        sort(topo.begin(),topo.end(),[&](int i,int j){return low[i]<low[j];});
        vector<int> occupiedUntil;
        for(int i:topo){
            int b=0;
            while(b<int(occupiedUntil.size()) && occupiedUntil[b]>=low[i]) ++b;
            // Dense windows give exponentially many states. The separate
            // beam constructor can handle those instances with a fixed width.
            if(b>=42){possible=false;return;}
            if(b==int(occupiedUntil.size()))occupiedUntil.push_back(-1);
            occupiedUntil[b]=high[i]; lane[i]=b;
        }
        const int width=int(occupiedUntil.size());
        for(int k=0;k<n;k++){
            auto &l=layer[k];l.vertex.assign(width,-1);l.needs.assign(width,0);
            for(int v=0;v<n;v++) if(low[v]<=k && k<=high[v]){
                int b=lane[v]; Mask bit=Mask(1)<<b;
                l.active|=bit;l.vertex[b]=v;
                if(high[v]==k)l.expires|=bit;
                for(int p:pred[v]) {
                    if(low[p]>k)l.needs[b]|=bit;
                    else if(high[p]>=k)l.needs[b]|=Mask(1)<<lane[p];
                }
            }
        }
    }
};

bool solve(const Layout &layout,double gainWeight,double riskWeight,double costWeight,
           double until,vector<int>& result){
    vector<Node> current{{0,n,-1,L0,0}};
    vector<Trace> trace;
    for(int pos=0;pos<n;++pos){
        if(elapsed()>=until) return false;
        const auto& layer=layout.layer[pos];
        unordered_map<Mask,int> ids;
        vector<Node> next;
        int reserve=int(min<size_t>(200000,1+2*current.size()));
        ids.reserve(reserve);next.reserve(reserve);
        for(size_t q=0;q<current.size();++q) {
            if((q&1023)==0 && elapsed()>=until) return false;
            const Node &s=current[q];
            Mask expired=layer.expires&~s.mask;
            if(expired&(expired-1))continue;
            Mask options=expired?expired:(layer.active&~s.mask);
            for(;options;options&=options-1){
                int b=__builtin_ctzll(options);
                if(layer.needs[b]&~s.mask)continue;
                int v=layer.vertex[b];
                Mask mask=(s.mask|(Mask(1)<<b))&~layer.expires;
                Mask key=(mask<<9)|v;
                double val=s.value-costWeight*(s.tokens*P[v]);
                if(s.last<n)val+=gainWeight*S[s.last][v]-riskWeight*R[s.last][v];
                auto [it,inserted]=ids.emplace(key,int(next.size()));
                if(inserted) {
                    if(next.size()>=250000 || trace.size()+next.size()>=4000000) return false;
                    next.push_back({mask,v,s.trace,s.tokens+O[v],val});
                } else if(val>next[it->second].value){
                    next[it->second].value=val;
                    next[it->second].trace=s.trace;
                }
            }
        }
        if(next.empty())return false;
        for(auto &s:next){trace.push_back({s.trace,s.last});s.trace=int(trace.size())-1;}
        current.swap(next);
    }
    const auto &best=*max_element(current.begin(),current.end(),[](const auto&a,const auto&b){return a.value<b.value;});
    result.resize(n);
    int p=best.trace;
    for(int i=n-1;i>=0;--i){result[i]=trace[p].vertex;p=trace[p].prev;}
    return true;
}
}

bool frontierImprove(double until) {
    if(n<3 || elapsed()>=until)return false;
    const window_frontier::Layout layout;
    if(!layout.possible)return false;
    if(bestRoute.empty() && cheapRoute.empty())return false;
    vector<int> result;
    if(bestRoute.empty()){
        if(!window_frontier::solve(layout,0,0,1,until,result))return false;
        consider(result);
        if(bestRoute.empty())return false;
    }
    double penalty=1.;
    for (int it=0;it<5 && elapsed()<until;++it) {
        auto best=evaluate(bestRoute);
        double center=Qsum+best.gain;
        if(center<=1e-12)center=1.;
        if(!window_frontier::solve(layout,1./center,.002,penalty/budget,until,result))return false;
        auto v=evaluate(result);
        consider(result);
        // A tangent upper bound for log gain, and (if needed) a Lagrange
        // multiplier for the hard budget. The fixed output charge cancels.
        double ub=log(center)+(Qsum+v.gain-center)/center-.002*v.risk
                  -penalty*(v.cost/double(budget))+(penalty-1.);
        if(ub<=bestValue+2e-13)return true;
        if(v.cost>budget)penalty=1.+(it%2==0?1.:4.)*max(0.01,penalty);
        else if(penalty>1.)penalty=1.+(penalty-1.)*.35;
    }
    return false;
}
namespace latent_order {
struct Ranker {
    const construction::StaticData& d;
    vector<double> center,symmetric,dag,price,flow;
    vector<int> by;
    Ranker():d(construction::instance()),center(n),symmetric(n),dag(n),price(n),flow(n),by(n){
        iota(by.begin(),by.end(),0);
        vector<int> widths;
        for(int u=0;u<n;u++)if(lo[u]>0 && hi[u]<n-1)widths.push_back(hi[u]-lo[u]);
        sort(widths.begin(),widths.end());
        double radius=widths.empty()?n*.2:widths[widths.size()/2]*.5;
        for(int i=0;i<n;i++){
            center[i]=.5*(lo[i]+hi[i]);
            symmetric[i]=center[i];
            if(!lo[i] && hi[i]<n-1)symmetric[i]=max(0.,hi[i]-radius);
            if(lo[i] && hi[i]==n-1)symmetric[i]=min(n-1.,lo[i]+radius);
            int pre=0,post=0;
            for(int j=0;j<n;j++){pre+=d.reaches[j][i];post+=d.reaches[i][j];}
            // Reachability yields a hard lower/upper slot and an empirical rank.
            double p=pre+.5,q=post+.5;
            dag[i]=.5*(max(d.earliest[i],pre)+min(d.latest[i],n-1-post))*.55+
                   (n-1)*p/(p+q)*.45;
            price[i]=d.costRank[i];
        }
    }
    vector<int> schedule(const vector<double>& target,bool backwards,double edgeMix){
        vector<int> degree(n),low(n),high(n),due(n),out;
        const auto& next=backwards?pred:succ;
        for(int i=0;i<n;i++){
            degree[i]=(backwards?succ[i]:pred[i]).size();
            low[i]=backwards?n-1-d.latest[i]:d.earliest[i];
            high[i]=backwards?n-1-d.earliest[i]:d.latest[i];
            ++due[high[i]];
        }
        for(int k=0;k<n;k++){
            int lim=k,left=due[k];
            while(lim+1<n && left<lim-k+1)left+=due[++lim];
            int pick=-1;double best=-1e100;
            for(int u=0;u<n;u++)if(degree[u]==0 && low[u]<=k && high[u]<=lim){
                double z=(backwards?target[u]:-target[u]);
                if(k && edgeMix){
                    int a=backwards?u:out.back(),b=backwards?out.back():u;
                    z+=edgeMix*(S[a][b]-.002*d.coefficient*R[a][b]);
                }
                if(z>best){best=z;pick=u;}
            }
            if(pick<0)return {};
            out.push_back(pick);--due[high[pick]];degree[pick]=-1;
            for(int j:next[pick])--degree[j];
        }
        if(backwards)reverse(out.begin(),out.end());
        return out;
    }
    void tryRank(const vector<double>& target,double mix,double until){
        stable_sort(by.begin(),by.end(),[&](int a,int b){return target[a]<target[b];});
        consider(by);
        for(int rev=0;rev<2 && elapsed()<until;rev++)consider(schedule(target,rev,mix));
    }
};

struct Link {int u,v; double merit;};
}
void structureSeeds(double until){
    using namespace latent_order;
    if(n<2 || elapsed()>=until)return;
    Ranker f;
    vector<double> key(n),hint(n),net(n),balance(n),bestFrom(n,-1e100),bestTo(n,-1e100);
    for(int mode=0;mode<5 && elapsed()<until;mode++){
        for(int i=0;i<n;i++){
            double eps=1e-6*f.price[i]+1e-8*i;
            if(mode==0)key[i]=f.symmetric[i]+eps;
            if(mode==1)key[i]=f.center[i]+eps;
            if(mode==2)key[i]=.66*f.dag[i]+.34*f.symmetric[i]+eps;
            if(mode==3)key[i]=.40*f.price[i]+.4*f.symmetric[i]+.2*f.dag[i]+eps;
            if(mode==4)key[i]=f.price[i]+eps;
        }
        f.tryRank(key,mode==3?n*.001:0.,until);
    }
    if(elapsed()>=until)return;
    double scale=f.d.coefficient;
    vector<vector<double>> arc(n,vector<double>(n));
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){
        double e=S[i][j]-.002*scale*R[i][j];
        arc[i][j]=e;net[i]+=e;net[j]-=e;
        if(!f.d.reaches[j][i]){bestFrom[i]=max(bestFrom[i],e);bestTo[j]=max(bestTo[j],e);}
    }
    vector<int> sorted(n);iota(sorted.begin(),sorted.end(),0);
    sort(sorted.begin(),sorted.end(),[&](int a,int b){return net[a]>net[b];});
    for(int i=0;i<n;i++)balance[sorted[i]]=i;
    for(int i=0;i<n;i++)hint[i]=.45*f.symmetric[i]+.35*f.dag[i]+.2*f.price[i];
    for(int mode=0;mode<2 && elapsed()<until;mode++){
        vector<Link> links;links.reserve(n*n);
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j && !f.d.reaches[j][i]
              && max(f.d.earliest[i],f.d.earliest[j]-1)<=min(f.d.latest[i],f.d.latest[j]-1)){
            double merit=arc[i][j];
            if(mode)merit-=.38*(bestFrom[i]+bestTo[j])+.05*abs(hint[i]+1-hint[j]);
            links.push_back({i,j,merit});
        }
        sort(links.begin(),links.end(),[](const Link&a,const Link&b){return a.merit>b.merit;});
        vector<int> component(n),next(n,-1),prev(n,-1),size(n,1),startLo=f.d.earliest,startHi=f.d.latest;
        iota(component.begin(),component.end(),0);
        auto root=[&](int x){while(x!=component[x])x=component[x]=component[component[x]];return x;};
        for(auto e:links){
            if(next[e.u]>=0 || prev[e.v]>=0)continue;
            int x=root(e.u),y=root(e.v);if(x==y)continue;
            int low=max(startLo[x],startLo[y]-size[x]),high=min(startHi[x],startHi[y]-size[x]);
            if(low>high)continue;
            // A predecessor in the following chain would invalidate this join.
            bool bad=false;
            for(int v=e.v;v>=0 && !bad;v=next[v])
                for(int u=e.u;u>=0;u=prev[u])if(f.d.reaches[v][u]){bad=true;break;}
            if(bad)continue;
            next[e.u]=e.v;prev[e.v]=e.u;
            size[x]+=size[y];startLo[x]=low;startHi[x]=high;component[y]=x;
        }
        vector<pair<double,int>> chains;
        for(int i=0;i<n;i++)if(prev[i]<0){
            double avg=0;int count=0;
            for(int v=i;v>=0;v=next[v]){avg+=hint[v];count++;}
            chains.push_back({avg/count,i});
        }
        sort(chains.begin(),chains.end());int index=0;
        for(auto c:chains)for(int v=c.second;v>=0;v=next[v])key[v]=index++;
        f.tryRank(key,n*.002,until);
    }
    if(elapsed()>=until)return;
    // Symmetric affinity reveals one-dimensional neighborhoods and clusters.
    // Landmark distances cover narrow bands where a direct gain can be noisy.
    vector<vector<pair<int,double>>> graph(n);
    int neighbors=min(n-1,max(5,min(18,int(sqrt(n)))));
    for(int i=0;i<n;i++){
        vector<pair<double,int>> row;row.reserve(n-1);
        for(int j=0;j<n;j++)if(i!=j)row.push_back({-.5*(arc[i][j]+arc[j][i]),j});
        partial_sort(row.begin(),row.begin()+neighbors,row.end());
        double span=max(1.,row[neighbors-1].first-row[0].first);
        for(int k=0;k<neighbors;k++){
            int j=row[k].second;
            double length=.3+(row[k].first-row[0].first)/span;
            graph[i].emplace_back(j,length);graph[j].emplace_back(i,length);
        }
    }
    auto distance=[&](int start){
        vector<double> d(n,1e20);d[start]=0;
        priority_queue<pair<double,int>,vector<pair<double,int>>,greater<pair<double,int>>> pq;
        pq.push({0,start});
        while(!pq.empty()){
            auto [v,u]=pq.top();pq.pop();if(v!=d[u])continue;
            for(auto [j,w]:graph[u])if(v+w<d[j]){
                d[j]=v+w;pq.push({v+w,j});
            }
        }
        return d;
    };
    vector<char> done(n);
    vector<pair<double,vector<int>>> clusters;
    for(int start=0;start<n;start++)if(!done[start]){
        auto dist0=distance(start);int far=start;
        for(int i=0;i<n;i++)if(dist0[i]<1e19 && dist0[i]>dist0[far])far=i;
        auto dA=distance(far);int farB=far;
        for(int i=0;i<n;i++)if(dA[i]<1e19 && dA[i]>dA[farB])farB=i;
        auto dB=distance(farB);vector<int> vertices;double avg=0;
        for(int i=0;i<n;i++)if(dA[i]<1e19){done[i]=true;vertices.push_back(i);avg+=hint[i];}
        sort(vertices.begin(),vertices.end(),[&](int a,int b){return dA[a]-dB[a]<dA[b]-dB[b];});
        double orient=0;
        for(int j=0;j<int(vertices.size());j++)orient+=hint[vertices[j]]*(2*j-int(vertices.size())+1);
        if(orient<0)reverse(vertices.begin(),vertices.end());
        clusters.push_back({avg/vertices.size(),move(vertices)});
    }
    sort(clusters.begin(),clusters.end());int k=0;
    for(auto& c:clusters)for(int i:c.second)key[i]=k++;
    f.tryRank(key,n*.001,until);
    if(elapsed()<until){
        for(double& x:key)x=n-1-x;
        f.tryRank(key,0,until);
    }
    if(elapsed()<until)f.tryRank(balance,n*.001,until);
}
int main(){
    ios::sync_with_stdio(false); cin.tie(nullptr);
    if(!(cin>>n>>L0>>budget))return 0;
    O.resize(n);P.resize(n);D.resize(n);lo.resize(n);hi.resize(n);
    S.assign(n,vector<double>(n)); R=S; pred.resize(n); succ.resize(n);
    for(int i=0;i<n;i++){double q;cin>>q>>O[i]>>P[i]>>D[i];Qsum+=q;}
    for(auto &row:S) for(double &x:row) cin>>x;
    for(auto &row:R) for(double &x:row) cin>>x;
    int m;cin>>m;
    for(int i=0;i<m;i++){int a,b;cin>>a>>b;--a;--b;succ[a].push_back(b);pred[b].push_back(a);}
    for(int i=0;i<n;i++){cin>>lo[i]>>hi[i];--lo[i];--hi[i];}
    vector<int> id(n);iota(id.begin(),id.end(),0);consider(id);
    reverse(id.begin(),id.end());consider(id);
    for(int k=0;k<14 && elapsed()<deadline*.12;k++) consider(construct(k));
    if(n<=9){
        sort(id.begin(),id.end());
        do{consider(id);}while(next_permutation(id.begin(),id.end()));
    }else{
        if(n<=18 && exactSmall(min(deadline*.32,elapsed()+deadline*.27))) goto output;
        if(frontierImprove(min(deadline*.22,elapsed()+.14)))goto output;
        assignmentSeeds(min(deadline*.25,elapsed()+deadline*.10));
        structureSeeds(min(deadline*.25,elapsed()+.14));
        for(int k=14;k<48 && elapsed()<deadline*.15;k++) {
            auto seed=construct(k);consider(seed);
            elite::save(seed);
        }
        for(int epoch=0;elapsed()<deadline-.012;epoch++){
            auto route=bestRoute.empty()?cheapRoute:bestRoute;
            if(route.empty()){consider(construct(epoch));continue;}
            if(epoch%4==2) route=elite::child(route);
            if(epoch%6==4 && elite::pool.size()>1) route=elite::pool[rng()%elite::pool.size()].route;
            recordRun=true;runBest.clear();runValue=-1e100;
            consider(route);
            improve(route,min(deadline,elapsed()+deadline*(epoch==0?.23:.084)));
            if(!runBest.empty()){elite::save(runBest);route=runBest;}
            guidedSearch(route,min(deadline,elapsed()+deadline*.12));
            if(epoch%2==0)assignSlots(bestRoute.empty()?cheapRoute:bestRoute,min(deadline,elapsed()+deadline*.025));
            if(epoch%4==0 && n<=100 && !bestRoute.empty())windowSearch(bestRoute,min(deadline,elapsed()+deadline*.020));
            recordRun=false;if(!runBest.empty())elite::save(runBest);
        }
    }
    output:
    auto &result=bestRoute.empty()?cheapRoute:bestRoute;
    if(result.empty())result=id;
    for(int i=0;i<n;i++) cout<<result[i]+1<<(i+1==n?'\n':' ');
}
