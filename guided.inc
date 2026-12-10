// A guided local search over directed three-cut moves. A promising new arc fixes
// two cut points. Enumerating the third considers relocations of arbitrary length.
namespace route_guided {
struct Move { int l=0,m=0,q=0,r=0; double delta=0; };
struct Search {
    route_search::Route cur;
    vector<int> storage,candidates,priority,permutation;
    int *a,width,K;
    vector<double> W,original,rowMax,colMax;
#ifdef WITH_PRICED
    vector<double> candidateWeight;
#endif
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
#ifdef WITH_PRICED
        candidateWeight.resize(width*width);
#endif
        for(int u=0;u<n;++u) {
            constrained|=!succ[u].empty();
            for(int v=0;v<n;++v) {
                double x=S[u][v]-.002*gainScale*R[u][v];
                original[u*width+v]=W[u*width+v]=x;
#ifdef WITH_PRICED
                x-=.85*priced::edge(u,v);
                candidateWeight[u*width+v]=x;
#endif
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
#ifdef WITH_PRICED
        return candidateWeight[u*width+v];
#else
        return original[u*width+v];
#endif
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
    // Exchanging two disjoint ranges cuts four arcs. The arc change splits
    // into two independent pairs of cuts whose endpoints must interleave.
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
#ifdef WITH_BRIDGE
        if(elapsed()<until-.02 && (changes<n/8 || sweeps%2==0)){
            route_guided::Move candidate;
            g.reversals(candidate);
            g.bridges(candidate);
            if(candidate.delta>0){
                g.apply(candidate);++changes;double v=value();
                if((g.cur.cost<=budget && (bestCost>budget || v>bestValue+1e-13))
                   || (g.cur.cost>budget && bestCost>budget && g.cur.cost<bestCost)){
                    best=g.cur.a;bestCost=g.cur.cost;bestValue=v;stalled=0;
                }
            }
        }
#endif
        ++sweeps; ++stalled;
        if(changes<max(2,n/30)) g.penalize(max(2,n/42));
        if(stalled>=20 && sweeps%5==0) {
            g.cur=route_search::Route(best);g.rebuild();g.penalize(max(3,n/20));stalled=0;
        }
    }
    consider(best);
}
