#include <bits/stdc++.h>
#ifdef _WIN32
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>
#undef near
#undef far
#endif
using namespace std;
int n;
long long budget,L0;
vector<int> O,P,D,lo,hi;
vector<vector<int>> pred,succ;
vector<vector<double>> S,R;
double Qsum;
mt19937 rng(227341021);
const auto started = chrono::steady_clock::now();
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
namespace priced {
using Cost = long long;
using Word = unsigned long long;
using Bits = array<Word,8>;
constexpr double impossible = 1e15;
struct Cache {
  int stride;
  vector<double> table;
  Cost minimumPairs=0;
  Cache() : stride(n+1), table((n+1)*(n+1),impossible) {
    const auto &data=construction::instance();
    vector<int> id(n),rank(n);
    iota(id.begin(),id.end(),0);
    stable_sort(id.begin(),id.end(),[&](int a,int b) {
      return Cost(O[a])*P[b] < Cost(O[b])*P[a];
    });
    for(int i=0;i<n;i++)rank[id[i]]=i;
    vector<Bits> after(n),before(n);
    int words=(n+63)/64;
    auto set=[&](Bits& bits,int v){bits[rank[v]/64]|=Word(1)<<(rank[v]%64);};
    auto test=[&](const Bits& bits,int v) {return (bits[rank[v]/64]>>(rank[v]%64))&1;};
    for(int i=0;i<n;++i)for(int j=0;j<n;++j)
      if(i!=j && (data.reaches[i][j] || data.latest[i]<=data.earliest[j])) set(after[i],j);
    for(int k=0;k<n;k++)
      for(int i=0;i<n;i++)if(test(after[i],k))
        for(int w=0;w<words;w++)after[i][w]|=after[k][w];
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(test(after[i],j)) set(before[j],i);
    vector<Cost> baseFor(n),sumO(n+1),sumP(n+1);
    vector<Cost> pairBase(n*n);
    const double factor=(Qsum+80.*(n-1))/budget;
    for(int i=0;i<n;i++){
      sumO[i+1]=sumO[i]+O[id[i]];
      sumP[i+1]=sumP[i]+P[id[i]];
      for(int j=0;j<i;j++){
        Cost ij=Cost(O[i])*P[j],ji=Cost(O[j])*P[i];
        Cost best=test(after[i],j)?ij:test(after[j],i)?ji:min(ij,ji);
        pairBase[i*n+j]=pairBase[j*n+i]=best;
        baseFor[i]+=best; baseFor[j]+=best;minimumPairs+=best;
      }
    }
    for(int i=0;i<n;i++){
      if(none_of(before[i].begin(),before[i].end(),[](Word x){return x!=0;}) && data.earliest[i]==0)
        table[n*stride+i]=factor*(Cost(O[i])*(sumP[n]-P[i])-baseFor[i]);
      if(none_of(after[i].begin(),after[i].end(),[](Word x){return x!=0;}) && data.latest[i]==n-1)
        table[i*stride+n]=factor*((sumO[n]-O[i])*P[i]-baseFor[i]);
    }
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){
      if(i==j || test(after[j],i) ||
       max(data.earliest[i],data.earliest[j]-1)>min(data.latest[i],data.latest[j]-1))continue;
      Bits pre{},post{};
      bool incompatible=false;
      for(int w=0;w<words;w++){
        pre[w]=before[i][w]|before[j][w];
        post[w]=after[i][w]|after[j][w];
        if(pre[w]&post[w]){incompatible=true;break;}
      }
      if(incompatible)continue;
      pre[rank[i]/64]&=~(Word(1)<<(rank[i]%64));
      post[rank[j]/64]&=~(Word(1)<<(rank[j]%64));
      Cost out=O[i]+O[j],price=P[i]+P[j];
      int l=0,h=n;
      while(l<h){
        int k=(l+h)/2,v=id[k];
        if(Cost(O[v])*price <= out*P[v])l=k+1;
        else h=k;
      }
      Cost pair=pairBase[i*n+j];
      Cost regret=Cost(O[i])*P[j]-pair
           +sumO[l]*price+(sumP[n]-sumP[l])*out
           -min(Cost(O[i])*price,out*P[i])-min(Cost(O[j])*price,out*P[j])
           -(baseFor[i]+baseFor[j]-2*pair);
      for(int w=0;w<words;w++){
        int count=l-64*w;
        Word cheapBefore=count<=0 ? 0 : count>=64 ? ~Word(0) : (Word(1)<<count)-1;
        for(Word x=pre[w]&~cheapBefore;x;x&=x-1){
          int v=id[64*w+__builtin_ctzll(x)];
          regret+=Cost(O[v])*price-out*P[v];
        }
        for(Word x=post[w]&cheapBefore;x;x&=x-1){
          int v=id[64*w+__builtin_ctzll(x)];
          regret+=out*P[v]-Cost(O[v])*price;
        }
      }
      table[i*stride+j]=factor*regret;
    }
  }
};
const Cache& cache(){static Cache c;return c;}
double edge(int u,int v){const auto& c=cache();return c.table[u*c.stride+v];}
}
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
        x.back().first+=.70*priced::edge(u,v);
        y.back().first+=.70*priced::edge(v,u);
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
    const double multipliers[] = {0.,1.,.33,2.5,.6};
    const auto &price = priced::cache();
    for(int i=0;i<=n;i++)for(int j=0;j<=n;j++){
      double p=price.table[i*price.stride+j];
      if(p>=priced::impossible) cost[i][j]=forbid;
      else cost[i][j]+=multipliers[mode]*p;
    }
    if (mode) {
      const double strength[] = {0.0,100.0,30.0,300.0,10.0};
      double distanceRate=strength[mode];
      distanceRate*=.25;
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
namespace route_guided {
struct Move { int l=0,m=0,q=0,r=0; double delta=0; };
struct Search {
  route_search::Route cur;
  vector<int> storage,candidates,priority,permutation;
  int *a,width,K;
  vector<double> W,original,rowMax,colMax;
  vector<double> candidateWeight;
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
    candidateWeight.resize(width*width);
    for(int u=0;u<n;++u) {
      constrained|=!succ[u].empty();
      for(int v=0;v<n;++v) {
        double x=S[u][v]-.002*gainScale*R[u][v];
        original[u*width+v]=W[u*width+v]=x;
        x-=.85*priced::edge(u,v);
        candidateWeight[u*width+v]=x;
        if(u!=v && hi[u]+1>=lo[v] && lo[u]+1<=hi[v]) {
          rowMax[u]=max(rowMax[u],x);colMax[v]=max(colMax[v],x);
        }
      }
    }
    candidates.assign(n*K,-1);
    for(int u=0;u<n;++u) {
      int count=0;
      for(int v=0;v<n;++v) if(u!=v && hi[u]+1>=lo[v] && lo[u]+1<=hi[v])
        ranked[count++]={-candidate(u,v)+.55*colMax[v],v};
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
  double candidate(int u,int v) const {
    return candidateWeight[u*width+v];
  }
  double regret(int i) const {
    int u=a[i-1],v=a[i];return max(0.,.5*(rowMax[u]+colMax[v])-candidate(u,v));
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
  void bridges(Move& best) {
    struct Pair {int x,y;double gain;};
    vector<Pair> left,right;
    int count=min(18,max(6,2700/n));
    vector<Pair> row;
    for(int x=0;x<n-1;x++){
      row.clear();
      for(int y=x+2;y<=n;y++){
        double gain=weight(a[x-1],a[y])+weight(a[y-1],a[x])-prevEdge[x]-prevEdge[y];
        row.push_back({x,y,gain});
      }
      sort(row.begin(),row.end(),[](auto& u,auto& v){return u.gain>v.gain;});
      int nl=0,nr=0;
      for(auto v:row){
        if(x>0 && nr<count){right.push_back(v);++nr;}
        if(v.y<n && lo[a[v.y]]<=x && x<hi[a[x]] && nl<count){
          left.push_back(v);++nl;
        }
        if(nl==count && (nr==count || x==0))break;
      }
    }
    sort(right.begin(),right.end(),[](auto& u,auto& v){return u.gain>v.gain;});
    const int cap=min((int)right.size(),max(200,2*n));
    for(auto p:left){
      int l=p.x,q=p.y;
      for(int z=0;z<cap;z++){
        int m=right[z].x,r=right[z].y;
        if(!(l<m && m<q && q<r) || r-m>hi[a[l]]-l)continue;
        if(r-m>slack(spaceRight,l,m) || q-l>slack(spaceLeft,q,r))continue;
        int shift=(r-q)-(m-l);
        if(shift>0 && shift>slack(spaceRight,m,q))continue;
        if(shift<0 && -shift>slack(spaceLeft,m,q))continue;
        long long dc=cur.invert(l,m,m,q)+cur.invert(l,m,q,r)+cur.invert(m,q,q,r);
        if(cur.cost<=budget && dc>budget-cur.cost)continue;
        double d=p.gain+right[z].gain-dc*costRate*(cur.cost>budget?60.:1.);
        if(d<=best.delta+1e-8)continue;
        if(constrained && (cur.edgeBetween(l,m,q,r)||cur.edgeBetween(l,m,m,q)||cur.edgeBetween(m,q,q,r)))continue;
        best={l,m,q,r,d};
      }
    }
  }
  void reversals(Move& best) const {
    vector<int> lastPred(n,-1);
    for(int k=0;k<n;k++)for(int u:pred[a[k]])lastPred[k]=max(lastPred[k],cur.pos[u]);
    for(int l=0;l+1<n;l++){
      long long dc=0;
      double edges=0;
      int minSum=lo[a[l]]+l, maxSum=hi[a[l]]+l;
      for(int j=l+1;j<n;j++){
        if(lastPred[j]>=l)break;
        int u=a[j];minSum=max(minSum,lo[u]+j);maxSum=min(maxSum,hi[u]+j);
        dc+=O[u]*(cur.pp[j]-cur.pp[l])-P[u]*(cur.op[j]-cur.op[l]);
        edges+=weight(u,a[j-1])-prevEdge[j];
        if(l+j>maxSum)break;
        if(l+j<minSum || (cur.cost<=budget && dc>budget-cur.cost))continue;
        double d=edges+weight(a[l-1],u)+weight(a[l],a[j+1])-prevEdge[l]-prevEdge[j+1]
          -dc*costRate*(cur.cost>budget?60.:1.);
        if(d>best.delta+1e-8)best={l,0,-1,j+1,d};
      }
    }
  }
  void apply(const Move& move) {
    if(move.q<0){reverse(cur.a.begin()+move.l,cur.a.begin()+move.r);cur.refresh(move.l,move.r);}
    else cur.change(move.l,move.m,move.q,move.r);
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
namespace pair_search {
struct PairMove {int a=0,an=0,b=0,bn=0,p=0;double delta=0;};
struct Search {
  route_guided::Search& g;
  vector<vector<int>> lastTight,nextTight;
  explicit Search(route_guided::Search& g):g(g),lastTight(11,vector<int>(n+1)),nextTight(lastTight){refresh();}
  void refresh(){
    for(int t=1;t<=10;t++){
      int last=-1;lastTight[t][0]=-1;
      for(int i=0;i<n;i++){
        if(hi[g.a[i]]-i<t)last=i;
        lastTight[t][i+1]=last;
      }
      int next=n;nextTight[t][n]=n;
      for(int i=n-1;i>=0;i--){
        if(i-lo[g.a[i]]<t)next=i;
        nextTight[t][i]=next;
      }
    }
  }
  void tryMove(int a,int an,int b,int bn,PairMove& best) const {
    if(a<0||b<0||a+an>n||b+bn>n||!(a+an<=b||b+bn<=a))return;
    if(a+an==b)return;
    int l=min(a,b),r=max(a,b),h=a<b?an:bn,k=a<b?bn:an,H=h+k;
    auto retained=[&](int i){return i-(i>=l+h?h:0)-(i>=r+k?k:0);};
    int lower=0,upper=n-H;
    auto binds=[&](int u,int v,int c){
      if(u==v)return;
      if(c<H){
        int last=lastTight[H-c][v];
        if(last>=u)lower=max(lower,last-c+1);
      }
      if(c){
        int next=nextTight[c][u];
        if(next<v)upper=min(upper,next-c);
      }
    };
    binds(0,l,0);binds(l+h,r,h);binds(r+k,n,H);
    if(lower>upper)return;
    const auto &cur=g.cur;const auto* nodes=g.a;
    auto reserved=[&](int j){return (j>=a&&j<a+an)||(j>=b&&j<b+bn);};
    for(int z=0;z<H;z++){
      int i=z<an?a+z:b+z-an,v=nodes[i];
      lower=max(lower,lo[v]-z);upper=min(upper,hi[v]-z);
      for(int u:pred[v]){
        int j=cur.pos[u];
        if(z<an && j>=b && j<b+bn)return;
        if(!reserved(j))lower=max(lower,retained(j)+1);
      }
      for(int u:succ[v]){int j=cur.pos[u];if(!reserved(j))upper=min(upper,retained(j));}
      if(lower>upper)return;
    }
    long long oa=cur.op[a+an]-cur.op[a],ob=cur.op[b+bn]-cur.op[b];
    long long pa=cur.pp[a+an]-cur.pp[a],pb=cur.pp[b+bn]-cur.pp[b];
    long long old=cur.op[a]*pa+oa*(cur.pp[n]-cur.pp[a+an])+cur.op[b]*pb+ob*(cur.pp[n]-cur.pp[b+bn])-(a<b?oa*pb:ob*pa);
    long long fixed=oa*pb-old;
    long long ol=cur.op[l+h]-cur.op[l],pl=cur.pp[l+h]-cur.pp[l];
    long long totalO=oa+ob,totalP=pa+pb,remainP=cur.pp[n]-totalP;
    const int w=g.width;const auto* W=g.W.data();
    double diff=g.weight(nodes[a+an-1],nodes[b]);
    if(l+h==r)diff+=g.weight(nodes[l-1],nodes[r+k])-g.prevEdge[l]-g.prevEdge[r]-g.prevEdge[r+k];
    else diff+=g.weight(nodes[l-1],nodes[l+h])+g.weight(nodes[r-1],nodes[r+k])
        -g.prevEdge[l]-g.prevEdge[l+h]-g.prevEdge[r]-g.prevEdge[r+k];
    auto sweep=[&](int begin,int end,int shift,long long cutO,long long cutP){
      begin=max(lower,begin);end=min(upper,end);
      for(int p=begin;p<=end;p++){
        int j=p+shift;
        int before=p==0?n:(p==l?nodes[l-1]:p==r-h?nodes[r-1]:nodes[j-1]);
        if(l+h==r && p==l)before=nodes[l-1];
        int after=nodes[j];
        long long dc=fixed+(cur.op[j]-cutO)*totalP+totalO*(remainP-cur.pp[j]+cutP);
        if(cur.cost<=budget && dc>budget-cur.cost)continue;
        double val=diff+W[before*w+nodes[a]]+W[nodes[b+bn-1]*w+after]-W[before*w+after]
            -dc*g.costRate*(cur.cost>budget?60.:1.);
        if(val>best.delta+1e-8)best={a,an,b,bn,p,val};
      }
    };
    sweep(0,l-1,0,0,0);
    sweep(l,r-h-1,h,ol,pl);
    sweep(r-h,n-H,H,totalO,totalP);
  }
  void apply(const PairMove& mv){
    vector<int> remaining;remaining.reserve(n);
    const auto& old=g.cur.a;
    for(int j=0;j<n;j++)if(!(j>=mv.a&&j<mv.a+mv.an)&&!(j>=mv.b&&j<mv.b+mv.bn))remaining.push_back(old[j]);
    remaining.insert(remaining.begin()+mv.p,old.begin()+mv.b,old.begin()+mv.b+mv.bn);
    remaining.insert(remaining.begin()+mv.p,old.begin()+mv.a,old.begin()+mv.a+mv.an);
    g.cur=route_search::Route(remaining);
    g.rebuild();refresh();
  }
};
}
void pairSearch(vector<int> route,double until){
  if(n<4 || route.empty() || elapsed()>=until)return;
  route_guided::Search g(route);pair_search::Search p(g);
  auto best=evaluate(route);
  int it=0,stagnant=0;
  while(elapsed()<until-.001){
    shuffle(g.permutation.begin(),g.permutation.end(),rng);
    int changes=0;
    for(int u:g.permutation){
      if(elapsed()>=until)break;
      pair_search::PairMove mv;
      int a=g.cur.pos[u];
      for(int z=0;z<min(g.K,16)+4;z++){
        int v=z<min(g.K,16)?g.candidates[u*g.K+z]:g.a[clamp(a+g.pick(31)-15,0,n-1)];
        if(v<0 || v==u)continue;
        int b=g.cur.pos[v];
        if(a+1==b)continue;
        p.tryMove(a,1,b,1,mv);
        int an=1+g.pick(3),bn=1+g.pick(3);
        if(an+bn>2)p.tryMove(a-an+1,an,b,bn,mv);
      }
      if(mv.delta<=0)continue;
      p.apply(mv);++changes;
      auto e=evaluate(g.cur.a);
      if(e.structural && (best.cost>budget?e.cost<best.cost:e.cost<=budget && e.objective>best.objective+1e-12)){
        route=g.cur.a;best=e;consider(route);stagnant=0;
      }
    }
    if(changes<=max(2,n/35))g.penalize(max(2,n/28));
    if(++stagnant>25){g.cur=route_search::Route(route);g.rebuild();p.refresh();stagnant=0;}
    ++it;
  }
}
namespace systematic {
using Move=route_guided::Move;
struct Scan {
  int stride=n+1;
  vector<unsigned short> cap,back;
  vector<int> firstSucc,lastPred;
  vector<double> dp;
  vector<Move> choice;
  Scan():cap(stride*stride),back(stride*stride),firstSucc(n),lastPred(n),dp(stride),choice(stride){}
  void limits(const route_guided::Search& g) {
    const auto &a=g.cur.a; const auto &pos=g.cur.pos;
    for(int m=0;m<n;m++){
      auto b=back.data()+stride*m;
      fill(b,b+n+1,n);
      for(int j=m;j<n;j++){
        int t=j-lo[a[j]]+1;
        if(t<=n)b[t]=min<int>(b[t],j);
      }
      for(int t=1;t<=m;t++)b[t]=min(b[t],b[t-1]);
    }
    for(int l=n-1;l>=0;l--){
      auto row=cap.data()+l*stride;
      auto previous=cap.data()+(l+1)*stride;
      row[l]=n;
      fill(row+l+1,row+n+1,n);
      int v=a[l];firstSucc[l]=n;lastPred[l]=-1;
      for(int z:succ[v]){int p=pos[z];row[p]=p;firstSucc[l]=min(firstSucc[l],p);}
      for(int z:pred[v])lastPred[l]=max(lastPred[l],pos[z]);
      int nearest=n;
      for(int m=n-1;m>l;m--){
        nearest=min<int>(nearest,row[m]);
        row[m]=min({nearest,int(previous[m]),m+hi[v]-l,int(back[m*stride+m-l])});
      }
    }
  }
  int pass(route_guided::Search& g,double until){
    const auto &a=g.a;auto &cur=g.cur;
    limits(g);
    fill(dp.begin(),dp.end(),0.);
    fill(choice.begin(),choice.end(),Move{});
    double factor=g.costRate*(cur.cost>budget?80.:1.);
    long long headroom=cur.cost<=budget?budget-cur.cost:LLONG_MAX;
    const int w=g.width; const auto* mat=g.W.data();
    Move single;
    auto take=[&](int l,int m,int q,int r,double val,double prefix){
      if(val>single.delta)single={l,m,q,r,val};
      if(val>1e-7 && prefix+val>dp[r]+1e-9){
        dp[r]=prefix+val;choice[r]={l,m,q,r,val};
      }
    };
    for(int l=0;l<n-1;l++){
      if((l&15)==0 && elapsed()>=until)break;
      if(l && dp[l-1]>dp[l]){dp[l]=dp[l-1];choice[l]={};}
      double prefix=l>0?dp[l-1]:0.;
      int before=a[l-1],head=a[l];
      for(int m=l+1;m<n;m++){
        int end=cap[l*stride+m];if(end<=m)continue;
        long long so=cur.op[m]-cur.op[l],sp=cur.pp[m]-cur.pp[l];
        const int* route=a;
        auto* row=mat+route[m-1]*w;
        double fixed=mat[before*w+route[m]]-g.prevEdge[l]-g.prevEdge[m];
        for(int r=m+1;r<=end;r++){
          long long dc=(cur.op[r]-cur.op[m])*sp-so*(cur.pp[r]-cur.pp[m]);
          if(dc>headroom)continue;
          double v=fixed+mat[route[r-1]*w+head]+row[route[r]]-g.prevEdge[r]-dc*factor;
          take(l,m,m,r,v,prefix);
        }
      }
      for(int j=l+2;j<n && j<firstSucc[l] && j<=hi[head];j++){
        if(lastPred[j]>=l || l<lo[a[j]])continue;
        long long dc=cur.invert(l,l+1,j,j+1)+cur.invert(l,l+1,l+1,j)+cur.invert(l+1,j,j,j+1);
        if(dc>headroom)continue;
        double d=g.weight(a[l-1],a[j])+g.weight(a[j],a[l+1])+g.weight(a[j-1],a[l])+g.weight(a[l],a[j+1])
          -g.prevEdge[l]-g.prevEdge[l+1]-g.prevEdge[j]-g.prevEdge[j+1]-dc*factor;
        take(l,l+1,j,j+1,d,prefix);
      }
    }
    if(single.delta<=1e-7)return 0;
    int at=int(max_element(dp.begin(),dp.end())-dp.begin());
    vector<Move> edits;
    while(at>0){
      auto mv=choice[at];
      if(mv.delta<=0){--at;continue;}
      edits.push_back(mv);at=mv.l-1;
    }
    if(edits.size()<=1){g.apply(single);return 1;}
    auto old=cur.a;
    for(const auto &mv:edits)cur.change(mv.l,mv.m,mv.q,mv.r);
    auto ev=evaluate(cur.a);
    if(!ev.structural || (ev.cost>budget && headroom!=LLONG_MAX)){
      cur=route_search::Route(old);g.apply(single);return 1;
    }
    cur.cost=ev.cost;cur.gain=Qsum+ev.gain;cur.risk=ev.risk;g.rebuild();
    return edits.size();
  }
};
}
void systematicSearch(vector<int> route,double until){
  if(n<3 || route.empty() || elapsed()>=until)return;
  route_guided::Search g(route);
  systematic::Scan scan;
  auto best=evaluate(route);int stagnation=0;
  int phase=0;
  while(elapsed()<until-.003){
    int changes=scan.pass(g,until);
    auto v=evaluate(g.cur.a);
    if(v.structural && (best.cost>budget?v.cost<best.cost:v.cost<=budget && v.objective>best.objective+1e-12)){
      best=v;route=g.cur.a;consider(route);stagnation=0;
    }else ++stagnation;
    if(!changes || (phase++%3==0 && changes<=2))g.penalize(max(2,n/25));
    if(stagnation>=35){g.cur=route_search::Route(route);g.rebuild();stagnation=0;}
  }
}
void costContinuation(double until){
  if(cheapRoute.empty()||n<3||elapsed()>=until)return;
  route_guided::Search g(cheapRoute);
  systematic::Scan scanner;
  double base=g.costRate;
  for(double factor:{6.,2.6,1.45,1.,.80}){
    g.costRate=base*factor;
    for(int step=0;step<7 && elapsed()<until-.010;step++){
      if(!scanner.pass(g,until))break;
      consider(g.cur.a);
    }
    if(elapsed()>=until-.010)break;
  }
}
namespace density {
struct Edge {int v,back;long long cap;};
struct Cut {
  vector<vector<Edge>> adj;vector<int> level,at;
  explicit Cut(int size):adj(size),level(size),at(size){}
  void add(int a,int b,long long cap){
    int i=adj[a].size(),j=adj[b].size();
    adj[a].push_back({b,j,cap});adj[b].push_back({a,i,0});
  }
  bool label(int s,int t){
    fill(level.begin(),level.end(),-1);vector<int> q{s};level[s]=0;
    for(size_t i=0;i<q.size();i++)for(auto &e:adj[q[i]])if(e.cap && level[e.v]<0){
      level[e.v]=level[q[i]]+1;q.push_back(e.v);
    }
    return level[t]>=0;
  }
  long long push(int u,int t,long long cap){
    if(u==t)return cap;
    for(int &i=at[u];i<(int)adj[u].size();i++){
      auto &e=adj[u][i];if(!e.cap||level[e.v]!=level[u]+1)continue;
      auto x=push(e.v,t,min(cap,e.cap));if(x){e.cap-=x;adj[e.v][e.back].cap+=x;return x;}
    }
    return 0;
  }
  void solve(int s,int t){
    while(label(s,t)){fill(at.begin(),at.end(),0);while(push(s,t,LLONG_MAX/4)){}}
  }
};
void split(const vector<int>& jobs,vector<int>& order,double until){
  if(jobs.empty())return;
  if(jobs.size()==1 || elapsed()>=until){order.insert(order.end(),jobs.begin(),jobs.end());return;}
  long long p=0,o=0;for(int u:jobs){p+=P[u];o+=O[u];}
  int m=jobs.size(),source=m,sink=m+1;
  vector<int> idx(n,-1);
  for(int i=0;i<m;i++)idx[jobs[i]]=i;
  Cut cut(m+2);
  for(int i=0;i<m;i++){
    int u=jobs[i];long long profit=P[u]*o-O[u]*p;
    if(profit>0)cut.add(source,i,profit);else if(profit<0)cut.add(i,sink,-profit);
    for(int v:pred[u])if(idx[v]>=0)cut.add(i,idx[v],1LL<<56);
  }
  cut.solve(source,sink);
  vector<int> a,b;
  for(int i=0;i<m;i++)(cut.level[i]<0?b:a).push_back(jobs[i]);
  if(a.empty()||b.empty()){order.insert(order.end(),jobs.begin(),jobs.end());return;}
  split(a,order,until);split(b,order,until);
}
}
void densitySeeds(double until){
  if(n<3||elapsed()>=until)return;
  auto ref=construct(0);if(ref.empty())return;
  vector<int> target;density::split(ref,target,until);
  consider(target);
  for(bool backward:{false,true})for(double mix:{0.,.12,.5}){
    if(elapsed()>=until)return;
    consider(assignment_search::repair(target,backward,mix));
  }
}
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
  vector<double> center,symmetric,dag,price;
  vector<int> by;
  Ranker():d(construction::instance()),center(n),symmetric(n),dag(n),price(n),by(n){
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
  struct Group {vector<int> nodes;long long o=0,p=0;};
  for(int round=0;round<3 && elapsed()<until;round++){
    vector<Group> groups;
    for(auto& c:clusters){
      int grain=round==0?n:(round==1?max(5,int(sqrt(n))):max(4,n/12));
      for(int s=0;s<int(c.second.size());s+=grain){
        groups.emplace_back();auto& h=groups.back();
        for(int k=s;k<min(s+grain,int(c.second.size()));k++){
          int u=c.second[k];h.o+=O[u];h.p+=P[u];h.nodes.push_back(u);
        }
      }
    }
    stable_sort(groups.begin(),groups.end(),[](const Group& a,const Group& b){return a.o*b.p<b.o*a.p;});
    int offset=0;
    for(auto& h:groups){
      for(int u:h.nodes)key[u]=offset+.35*h.nodes.size()*f.price[u]/n;
      offset+=h.nodes.size();
    }
    for(double w: {0.006,0.018,0.05}) {
      if(elapsed()>=until)break;
      f.tryRank(key,n*w,until);
    }
  }
}
class Input {
  static constexpr int capacity=1<<16;
  unsigned char data[capacity];int at=0,end=0;
  int byte(){
    if(at==end){end=fread(data,1,capacity,stdin);at=0;if(end==0)return -1;}
    return data[at++];
  }
  int start(){int c;do{c=byte();}while(c>=0 && c<=32);return c;}
public:
  long long integer(){
    int c=start();long long value=0;
    while(c>='0'&&c<='9'){value=10*value+c-'0';c=byte();}
    return value;
  }
  double decimal(){
    int c=start(),v=0;
    while(c>='0'&&c<='9'){v=10*v+c-'0';c=byte();}
    if(c!='.')return v;
    int frac=0,power=1;
    for(c=byte();c>='0'&&c<='9';c=byte()){frac=10*frac+c-'0';power*=10;}
    return v+double(frac)/power;
  }
};
namespace hybrid_search {
struct ArcSet {
  vector<vector<unsigned char>> allowed;
  ArcSet():allowed(n,vector<unsigned char>(n)){
    const auto &d=construction::instance();
    for(int u=0;u<n;u++)for(int v=0;v<n;v++){
      if(u==v||d.reaches[v][u]||max(d.earliest[u],d.earliest[v]-1)>min(d.latest[u],d.latest[v]-1))continue;
      allowed[u][v]=1;
      if(d.reaches[u][v])for(int t:succ[u])if(d.reaches[t][v]){allowed[u][v]=0;break;}
    }
  }
};
struct Lists {
  vector<vector<int>> out,in;
  vector<int> used;
  int stamp=0;
  Lists():out(n),in(n),used(n){}
  void refresh(const route_guided::Search &g){
    static const ArcSet valid;
    vector<pair<double,int>> absolute,near,replace;
    absolute.reserve(n);near.reserve(n);replace.reserve(n);
    for(int rev=0;rev<2;rev++){
      auto &list=rev?in:out;
      for(int u=0;u<n;u++){
        list[u].clear();absolute.clear();near.clear();replace.clear();++stamp;
        for(int v=0;v<n;v++){
          int x=rev?v:u,y=rev?u:v;
          if(!valid.allowed[x][y])continue;
          double w=g.weight(x,y);
          if(priced::edge(x,y)>=priced::impossible)continue;
          w-=.85*priced::edge(x,y);
          double adj=rev?g.rowMax[v]:g.colMax[v];
          int ip=g.cur.pos[x],jp=g.cur.pos[y];
          double gap=double(abs(jp-ip-1))/n;
          double red=w-.63*adj;
          absolute.emplace_back(-red,v);
          near.emplace_back(-red+90*gap,v);
          replace.emplace_back(-w+.25*adj+.48*(rev?g.prevEdge[ip+1]:g.prevEdge[jp])+20*gap,v);
        }
        auto add=[&](auto &pool,int count){
          count=min(count,(int)pool.size());partial_sort(pool.begin(),pool.begin()+count,pool.end());
          for(int i=0;i<count;i++){int v=pool[i].second;if(used[v]!=stamp){used[v]=stamp;list[u].push_back(v);}}
        };
        add(absolute,8);add(near,10);add(replace,10);add(absolute,16);
      }
    }
  }
};
}
// Discount the exact cost lower bound implied by an adjacency during a
// temporary search phase. The unmodified objective records every incumbent.
void tiltWeights(route_guided::Search& g,double tilt){
  const auto& prices=priced::cache();
  for(int u=0;u<=n;u++)for(int v=0;v<=n;v++){
    int i=u*g.width+v;
    double w=(u<n && v<n)?S[u][v]-.002*g.gainScale*R[u][v]:0.;
    double regret=prices.table[i];
    if(regret<priced::impossible)w-=tilt*min(160.,max(0.,regret));
    g.original[i]=w;
    g.W[i]=w-g.strength*g.penalty[i];
  }
  g.rebuild();
}
void hybridSearch(vector<int> route,double until){
  if(route.empty() || n<4 || elapsed()>=until)return;
  route_guided::Search g(route);
  hybrid_search::Lists list;
  pair_search::Search pairer(g);
  systematic::Scan scan;
  auto best=evaluate(route);
  double lastChange=elapsed(),lastRefresh=-1;
  int round=0, since=0;
  auto keep=[&](){
    long long cost=g.cur.cost;
    double score=log(max(g.cur.gain,1e-200))-.002*g.cur.risk-double(cost)/budget;
    if(best.cost>budget?cost<best.cost:cost<=budget && score>best.objective+1e-10){
      auto e=evaluate(g.cur.a);
      if(e.structural){best=e;route=g.cur.a;consider(route);since=0;lastChange=elapsed();}
    }
  };
  double initialStrength=g.strength;
  double begin=elapsed(),duration=until-begin;int phase=-1;
  while(elapsed()<until-.004){
    int next=int((elapsed()-begin)/duration*5);
    if(next!=phase){
      static const double tilt[]={.28,.07,.48,.16,0.};
      phase=next;tiltWeights(g,tilt[min(phase,4)]);lastRefresh=-1;
    }
    if(lastRefresh<0 || (round%8==0 && elapsed()>lastRefresh+.12)){
      list.refresh(g);lastRefresh=elapsed();
    }
    int changes=0;
    if(round%4==0 && elapsed()<until-.012){changes+=scan.pass(g,until);pairer.refresh();keep();}
    shuffle(g.permutation.begin(),g.permutation.end(),rng);
    for(int x:g.permutation){
      if(elapsed()>=until-.002)break;
      route_guided::Move m;
      pair_search::PairMove p;
      bool rev=bool((round+x)&1);
      const auto &choices=rev?list.in[x]:list.out[x];
      int cnt=choices.size();
      for(int j=0;j<min(18,cnt)+2;j++){
        int y=j<min(10,cnt)?choices[j]:(j<min(18,cnt)?choices[g.pick(cnt)]:g.a[clamp(g.cur.pos[x]+g.pick(29)-14,0,n-1)]);
        int u=rev?y:x,v=rev?x:y;
        int a=g.cur.pos[u],b=g.cur.pos[v];
        if(a+1==b||u==v)continue;
        if(round%3!=1 || j<5)g.anchored(u,v,m);
        if(round%3!=0){
          p.delta=max(p.delta,m.delta);
          pairer.tryMove(a,1,b,1,p);
          int h=1+g.pick(3),k=1+g.pick(3);
          if(h+k>2)pairer.tryMove(a-h+1,h,b,k,p);
        }
      }
      if(m.delta<=0 && p.an==0)continue;
      if(p.an && p.delta>m.delta+1e-8)pairer.apply(p);
      else if(m.delta>0){g.apply(m);pairer.refresh();}else continue;
      ++changes;keep();
    }
    if(elapsed()<until-.015 && changes<3 && n<230 && round%4==1){
      route_guided::Move mv;g.reversals(mv);g.bridges(mv);
      if(mv.delta>0){g.apply(mv);pairer.refresh();keep();++changes;}
    }
    ++since;++round;
    if(changes<=max(2,n/45)){
      g.penalize(max(2,n/36));
      if(since%8==0)g.strength=clamp(initialStrength*(.55+g.pick(100)*.014),1.,33.);
    }
    double quiet=elapsed()-lastChange;
    if(quiet>.30 && since>=18+int(n/20)){
      g.cur=route_search::Route(route);
      if(round%2==0) {
        for(size_t i=0;i<g.penalty.size();i++){
          g.penalty[i]/=2;g.W[i]=g.original[i]-g.strength*g.penalty[i];
        }
      }
      g.rebuild();g.penalize(max(3,n/15));pairer.refresh();since=0;
    }
  }
}
// An ideal of a partially ordered set intersects each chain in a prefix.
// This representation can be much smaller than the set of jobs whose legal
// windows overlap. At a fixed ideal, emitted tokens are independent of order.
namespace chain_exact {
constexpr int K=10;
struct Layout{
    vector<vector<int>> chains;
    vector<array<unsigned short,K>> needs;
    vector<int> owner,index;
    vector<vector<int>> due;
    array<uint64_t,K> stride{};
    bool ready=false;
    explicit Layout(const vector<int>& order):needs(n),owner(n),index(n){
        if(order.empty())return;
        vector<int> depth(n),levels(n);
        for(int v:order){
            for(int u:pred[v])depth[v]=max(depth[v],depth[u]+1);
            if(++levels[depth[v]]>K)return;
        }
        const auto& d=construction::instance();
        vector<int> left(n,-1),right(n,-1),distance(n);
        // A matching in the transitive DAG gives a minimum chain partition.
        for(;;){
            vector<int> bfs;fill(distance.begin(),distance.end(),-1);
            for(int v:order)if(left[v]<0){distance[v]=0;bfs.push_back(v);}
            for(size_t j=0;j<bfs.size();j++){
                int u=bfs[j];
                for(int v:order)if(d.reaches[u][v] && right[v]>=0 && distance[right[v]]<0){
                    distance[right[v]]=distance[u]+1;bfs.push_back(right[v]);
                }
            }
            auto augment=[&](auto&& self,int u)->bool{
                for(int v:order)if(d.reaches[u][v]){
                    int p=right[v];
                    if(p<0 || (distance[p]==distance[u]+1 && self(self,p))){left[u]=v;right[v]=u;return true;}
                }
                distance[u]=-1;return false;
            };
            int changed=0;
            for(int u:order)if(left[u]<0 && augment(augment,u))++changed;
            if(!changed)break;
        }
        for(int u:order)if(right[u]<0){
            int c=chains.size();if(c==K)return;
            chains.emplace_back();
            for(int v=u;v!=-1;v=left[v]){owner[v]=c;index[v]=chains[c].size();chains[c].push_back(v);}
        }
        uint64_t prod=1;
        for(int c=0;c<(int)chains.size();c++){
            uint64_t radix=chains[c].size()+1;
            if(prod>UINT64_MAX/radix)return;
            stride[c]=prod;prod*=radix;
        }
        due.assign(chains.size(),vector<int>(n));
        for(int v=0;v<n;v++){
            for(int u:pred[v])needs[v][owner[u]]=max<int>(needs[v][owner[u]],index[u]+1);
            auto& row=due[owner[v]];row[hi[v]]=max(row[hi[v]],index[v]+1);
        }
        for(auto& row:due)for(int i=1;i<n;i++)row[i]=max(row[i],row[i-1]);
        ready=true;
    }
};
struct State{
    uint64_t key=0;
    array<unsigned short,K> count{};
    array<double,K> score;
    array<int,K> trace;
    long long out=0;
    State(){score.fill(-1e70);}
};

bool solve(const Layout& data,double gain,double risk,double price,double until,vector<int>& path){
    int k=data.chains.size();
    vector<State> cur(1),next;
    vector<uint32_t> links;
    unordered_map<uint64_t,int> lookup;
    vector<double> w(n*n);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)w[i*n+j]=gain*S[i][j]-risk*R[i][j];
    for(int t=0;t<n;t++){
        if(elapsed()>=until)return false;
        next.clear();lookup.clear();
        for(int q=0;q<(int)cur.size();q++){
            auto& a=cur[q];
            if((q&511)==0 && (elapsed()>=until || links.size()>12500000))return false;
            int urgent=-1;
            for(int c=0;c<k;c++)if(a.count[c]<data.due[c][t]){
                if(urgent!=-1 || a.count[c]+1<data.due[c][t]){urgent=-2;break;}
                urgent=c;
            }
            if(urgent==-2)continue;
            for(int c=0;c<k;c++){
                if((urgent>=0 && c!=urgent)||a.count[c]==data.chains[c].size())continue;
                int v=data.chains[c][a.count[c]];if(t<lo[v] || t>hi[v])continue;
                bool ok=true;for(int j=0;j<k;j++)if(a.count[j]<data.needs[v][j]){ok=false;break;}
                if(!ok)continue;
                double top=t?-1e70:0;int prev=-1;
                for(int j=0;j<k;j++)if(a.score[j]>-1e60){
                    int u=data.chains[j][a.count[j]-1];double val=a.score[j]+w[u*n+v];
                    if(val>top){top=val;prev=a.trace[j];}
                }
                auto id=a.key+data.stride[c];
                auto [it,added]=lookup.emplace(id,next.size());
                if(added){
                    if(next.size()>145000)return false;
                    next.emplace_back();auto& b=next.back();b.key=id;b.count=a.count;++b.count[c];b.out=a.out+O[v];
                }
                // Destination counts and terminal chain uniquely identify the
                // source ideal, so no other transition writes this cell.
                auto& b=next[it->second];b.score[c]=top-price*a.out*P[v];
                b.trace[c]=links.size();links.push_back((uint32_t(prev+1)<<4)|c);
            }
        }
        if(next.empty())return false;cur.swap(next);
    }
    auto& end=cur.front();int j=max_element(end.score.begin(),end.score.begin()+k)-end.score.begin();
    path.resize(n);int link=end.trace[j];
    auto left=end.count;
    for(int t=n;t-->0;){auto code=links[link];int c=code&15;path[t]=data.chains[c][--left[c]];link=int(code>>4)-1;}
    return true;
}
}
bool exactChains(double until){
    if(cheapRoute.empty() || elapsed()>=until)return false;
    chain_exact::Layout d(cheapRoute);if(!d.ready)return false;
    vector<int> route;
    if(bestRoute.empty()){
        if(!chain_exact::solve(d,0,0,1.,until,route))return false;
        consider(route);if(bestRoute.empty())return false;
    }
    double low=1.,high=0.,mult=1.;
    for(int it=0;it<7 && elapsed()<until;it++){
        auto e=evaluate(bestRoute);double center=max(1e-12,Qsum+e.gain);
        if(!chain_exact::solve(d,1./center,.002,mult/double(budget),until,route))return false;
        auto v=evaluate(route);if(!v.structural)return false;
        consider(route);
        double upper=log(center)+(Qsum+v.gain-center)/center-.002*v.risk
            -mult*(v.cost/double(budget))+(mult-1.);
        if(upper<=bestValue+2e-12)return true;
        if(v.cost>budget){
            low=mult;mult=high?(low+high)*.5:mult*2.;
        }else if(mult>1.){high=mult;mult=.5*(low+high);}
    }
    return false;
}

int main(){
  Input input;n=int(input.integer());if(n<=0)return 0;L0=input.integer();budget=input.integer();
  O.resize(n);P.resize(n);D.resize(n);lo.resize(n);hi.resize(n);
  S.assign(n,vector<double>(n));R=S;pred.resize(n);succ.resize(n);
  for(int i=0;i<n;i++){Qsum+=input.decimal();O[i]=input.integer();P[i]=input.integer();D[i]=input.integer();}
  for(auto& row:S)for(double &x:row)x=input.decimal();
  for(auto& row:R)for(double &x:row)x=input.decimal();
  int m=input.integer();for(int i=0;i<m;i++){
    int a=int(input.integer())-1,b=int(input.integer())-1;succ[a].push_back(b);pred[b].push_back(a);
  }
  for(int i=0;i<n;i++){lo[i]=int(input.integer())-1;hi[i]=int(input.integer())-1;}
  vector<int> id(n);iota(id.begin(),id.end(),0);consider(id);
  reverse(id.begin(),id.end());consider(id);
  consider(construct(0));
  consider(construct(1));
  for(int k=2;k<14 && elapsed()<deadline*.12;k++)consider(construct(k));
  for(int k=14;cheapRoute.empty() && elapsed()<deadline-.15;k++)consider(construct(k));
  if(n<=9){
    sort(id.begin(),id.end());
    do{consider(id);}while(next_permutation(id.begin(),id.end()));
  }else{
    if(n<=18 && exactSmall(min(deadline*.32,elapsed()+deadline*.27))) goto output;
    if(frontierImprove(min(deadline*.22,elapsed()+.14)))goto output;
    if(exactChains(min(deadline*.45,elapsed()+1.55)))goto output;
    assignmentSeeds(min(deadline*.25,elapsed()+deadline*.10));
    densitySeeds(min(deadline*.24,elapsed()+.055));
    structureSeeds(min(deadline*.25,elapsed()+.14));
    for(int k=14;k<30 && elapsed()<deadline*.11;k++)consider(construct(k));
    auto opt=[&](){return bestRoute.empty()?cheapRoute:bestRoute;};
    if(!opt().empty()){
      costContinuation(min(deadline*.21,elapsed()+.27));
      improve(opt(),min(deadline*.24,elapsed()+.23));
      guidedSearch(opt(),deadline*.30);
      hybridSearch(opt(),deadline*.85);
      systematicSearch(opt(),deadline-.015);
    }
  }
  output:
  auto &result=bestRoute.empty()?cheapRoute:bestRoute;
  if(result.empty())result=id;
  for(int i=0;i<n;i++) cout<<result[i]+1<<(i+1==n?'\n':' ');
}
