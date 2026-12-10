#define WITH_SEARCH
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
void consider(const vector<int>& order) {
    auto e=evaluate(order);
    if(!e.structural) return;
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

#ifdef WITH_SEARCH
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

#endif
#ifdef WITH_EXACT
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
        Value v=evaluate(a);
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
    Value current=evaluate(order);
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
        Value v=evaluate(proposal);
        if(v.rank()>current.rank()+1e-13){
            order.swap(proposal);current=v;
            if(v.cost<=budget)consider(order);
        }
    }
}

#endif
#ifdef WITH_MERGE

#endif
#ifdef WITH_ASSIGN

#endif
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
#ifdef WITH_EXACT
        if(n<=18 && exactSmall(min(deadline*.32,elapsed()+deadline*.27))) goto output;
#endif
#ifdef WITH_ASSIGN
        assignmentSeeds(min(deadline*.25,elapsed()+deadline*.10));
#endif
        for(int k=14;k<60 && elapsed()<deadline*.15;k++) consider(construct(k));
        for(int epoch=0;elapsed()<deadline-.02;epoch++){
            auto route=bestRoute.empty()?cheapRoute:bestRoute;
            if(epoch%5==3){
                auto seed=construct(14+int(rng()%70));
                if(!seed.empty())route=move(seed);
            }
            if(route.empty()){consider(construct(epoch));continue;}
#ifdef WITH_SEARCH
            improve(route,min(deadline,elapsed()+deadline*(epoch==0?.24:.115)));
#endif
#ifdef WITH_MERGE
            route=bestRoute.empty()?cheapRoute:bestRoute;
            interleave(route,min(deadline,elapsed()+deadline*.048));
#endif
#ifdef WITH_EXACT
            if(!bestRoute.empty())windowSearch(bestRoute,min(deadline,elapsed()+deadline*.052));
#endif
#if !defined(WITH_SEARCH) && !defined(WITH_MERGE) && !defined(WITH_EXACT)
            break;
#endif
        }
    }
    output:
    auto &result=bestRoute.empty()?cheapRoute:bestRoute;
    if(result.empty())result=id;
    for(int i=0;i<n;i++) cout<<result[i]+1<<(i+1==n?'\n':' ');
}
