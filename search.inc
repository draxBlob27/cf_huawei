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
#ifdef WITH_PRICED
                x.back().first+=.70*priced::edge(u,v);
                y.back().first+=.70*priced::edge(v,u);
#endif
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
