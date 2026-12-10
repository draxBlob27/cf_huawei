// Large-neighborhood search: remove agents and optimize their insertion order and positions
// while preserving the relative order of the retained route.
namespace route_repair {
struct Evaluated {
    double gain,risk,value;
    long long cost;
};
Evaluated evaluate(const vector<int>& order) {
    long long length=L0,cost=0;
    double gain=Qsum,risk=0;
    for(int i=0;i<n;++i) {
        int v=order[i];
        cost+=length*P[v]+1LL*D[v]*O[v];
        length+=O[v];
        if(i) {gain+=S[order[i-1]][v];risk+=R[order[i-1]][v];}
    }
    return {gain,risk,log(max(gain,1e-20))-.002*risk-double(cost)/budget,cost};
}

struct Precedence {
    vector<vector<int>> before,after;
    Precedence(const vector<int>& route) : before(n),after(n) {
        int words=(n+63)/64;
        vector<vector<unsigned long long>> reach(n,vector<unsigned long long>(words));
        for(int j=n-1;j>=0;--j) {
            int u=route[j];
            for(int v:succ[u]) {
                reach[u][v/64]|=1ULL<<(v%64);
                for(int w=0;w<words;++w) reach[u][w]|=reach[v][w];
            }
            for(int v=0;v<n;++v) if((reach[u][v/64]>>(v%64))&1ULL) {
                before[v].push_back(u);after[u].push_back(v);
            }
        }
    }
};
}

void repairSearch(vector<int> order,double until) {
    using namespace route_repair;
    if(n<3 || (int)order.size()!=n || elapsed()>=until) return;
    static const Precedence constraints(order);
    Evaluated bestEval=route_repair::evaluate(order);
    vector<int> best=order;
    unsigned seed=rng()|1U;
    auto next=[&](){seed^=seed<<13;seed^=seed>>17;seed^=seed<<5;return seed;};
    auto range=[&](int k)->int{return (uint64_t(next())*k)>>32;};
    auto uniform=[&](){return double(next())/4294967296.;};
    double gainScale=max(1.,bestEval.gain), invB=gainScale/double(budget);
    // Agent n is a sentinel for either end; sentinel edges are worth zero.
    int width=n+1;
    vector<double> edge(width*width,0);
    for(int i=0;i<n;++i) for(int j=0;j<n;++j)
        edge[i*width+j]=S[i][j]-.002*gainScale*R[i][j];
    auto weight=[&](int a,int b){return edge[a*width+b];};
    vector<int> work,removed,pos(n),basepos(n);
    work.reserve(n);removed.reserve(n);
    vector<unsigned char> gone(n);
    vector<long long> op(n+1),pp(n+1);
    double last=bestEval.value;
    int stale=0;
    for(int iteration=0;elapsed()<until;++iteration) {
        if(stale>7 || (iteration&15)==0) {order=best;last=bestEval.value;stale=0;}
        for(int i=0;i<n;++i) basepos[order[i]]=i;
        fill(gone.begin(),gone.end(),0); removed.clear(); work.clear();
        int limit=min(n-1,5+range(min(24,n)));
        int pattern=range(5);
        if(pattern==4) limit=min(n-1,3+range(min(8,n)));
        auto quality=[&](int p) {
            return weight(p?order[p-1]:n,order[p])+weight(order[p],p+1<n?order[p+1]:n);
        };
        while((int)removed.size()<limit) {
            int i=range(n),v=order[i];
            if(gone[v]) continue;
            if(pattern==0 || (pattern==1 && range(3)==0)) {
                for(int j=0;j<4;++j) {
                    int k=range(n);
                    if(!gone[order[k]] && quality(k)<quality(i)) i=k;
                }
                v=order[i];
            } else if(!removed.empty() && (pattern==2 || pattern==3) && range(3)!=0) {
                int u=removed[range((int)removed.size())];
                if(pattern==2) {
                    for(int j=0;j<8;++j) {
                        int z=order[range(n)];
                        if(!gone[z] && max(weight(u,z),weight(z,u))>max(weight(u,v),weight(v,u))) v=z;
                    }
                } else {
                    int k=clamp(basepos[u]+range(13)-6,0,n-1);
                    if(!gone[order[k]]) v=order[k];
                }
            }
            gone[v]=1;removed.push_back(v);
        }
        fill(pos.begin(),pos.end(),-1);
        for(int v:order) if(!gone[v]) {pos[v]=work.size();work.push_back(v);}
        double costBias=bestEval.cost>budget?double(16+range(64)):
            ((iteration%6)==0?1.35:((iteration%6)==1?.8:1.0));
        // Random perturbations change priority between agents competing for one position.
        double noise=range(4)==0?(.4+uniform()*2.):0.;
        bool failed=false;
        while(!removed.empty()) {
            int m=work.size(), freeAfter=n-m-1, earliestSlot=0, latestSlot=m;
            op[0]=pp[0]=0;
            for(int j=0;j<m;++j) {
                int v=work[j];op[j+1]=op[j]+O[v];pp[j+1]=pp[j]+P[v];
                if(j+1>hi[v]) earliestSlot=j+1;
                if(j+freeAfter<lo[v]) latestSlot=min(latestSlot,j);
            }
            int chosen=-1,slot=-1;
            double topPriority=-1e100;
            for(int z=0;z<(int)removed.size();++z) {
                int v=removed[z];
                int lower=max(earliestSlot,lo[v]-freeAfter), upper=min(latestSlot,hi[v]);
                for(int u:constraints.before[v]) if(pos[u]>=lower) lower=pos[u]+1;
                for(int u:constraints.after[v]) if(pos[u]>=0 && pos[u]<=upper) upper=pos[u];
                if(lower>upper) {failed=true;break;}
                double first=-1e100,second=-1e100;int at=lower;
                for(int j=lower;j<=upper;++j) {
                    int a=j?work[j-1]:n,b=j<m?work[j]:n;
                    long long added=op[j]*P[v]+(pp[m]-pp[j])*O[v];
                    double delta=weight(a,v)+weight(v,b)-weight(a,b)-added*(invB*costBias);
                    if(noise) delta+=noise*uniform();
                    if(delta>first) {second=first;first=delta;at=j;}
                    else if(delta>second) second=delta;
                }
                double priority=second<-1e90 ? 1e6+uniform() : first-second+uniform()*.003;
                if(priority>topPriority) {topPriority=priority;chosen=z;slot=at;}
            }
            if(failed) break;
            int v=removed[chosen];
            work.insert(work.begin()+slot,v);
            for(int j=slot;j<=m;++j) pos[work[j]]=j;
            removed[chosen]=removed.back();removed.pop_back();
        }
        if(failed) {++stale;continue;}
        Evaluated cand=route_repair::evaluate(work);
        bool improved=(cand.cost<=budget && (bestEval.cost>budget || cand.value>bestEval.value+1e-13))
            || (cand.cost>budget && bestEval.cost>budget && cand.cost<bestEval.cost);
        if(improved) {
            best=work;order=work;bestEval=cand;last=cand.value;stale=0;
        } else {
            ++stale;
            if(cand.cost<=budget && (cand.value>last || ((iteration%5)==2 &&
                cand.value>bestEval.value-(.3/n+.0005)*uniform()))) {
                order=work;last=cand.value;
            }
        }
    }
    consider(best);
}
