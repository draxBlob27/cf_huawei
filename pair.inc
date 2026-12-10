// Cut two existing fragments, join them at a chosen directed arc, and find the
// best joint insertion position. The rest of the route keeps its relative order.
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
        // Each interval of gaps uses the same two prefix corrections.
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
