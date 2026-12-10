// Restricted-route beam with an assignment relaxation recalculated for each
// remaining vertex set. Consecutive incumbent arcs may contract into blocks.
namespace residual_beam {
using Mask=uint64_t;
constexpr int cap=48;
constexpr double inf=1e8;
struct Segment{int l,h,low,high,price=0,out=0;Mask needs=0;};
struct State{
    Mask used=0;
    int last=0,pos=0,path=-1;
    long long paid=0;
    double arc=0;
};
struct Move{double rank;State s;int parent;};
struct Relaxation{
    int size;
    double w[cap+1][cap+1]{};
    int byRow[cap+1][cap+1]{},byCol[cap+1][cap+1]{};
    explicit Relaxation(int m):size(m){}
    // Hungarian row/column prices transform full assignments by a constant.
    void price(){
        int m=size;
        double u[cap+2]{},v[cap+2]{};
        int owner[cap+2]{},via[cap+2]{};
        for(int root=1;root<=m;++root){
            owner[0]=root;int j=0;
            double d[cap+2];fill(d,d+m+1,1e99);bool seen[cap+2]{};
            do{
                seen[j]=true;int row=owner[j],best=0;double delta=1e99;
                for(int c=1;c<=m;c++)if(!seen[c]){
                    double x=w[row-1][c-1]-u[row]-v[c];
                    if(x<d[c]){d[c]=x;via[c]=j;}
                    if(d[c]<delta){delta=d[c];best=c;}
                }
                for(int c=0;c<=m;c++)if(seen[c]){u[owner[c]]+=delta;v[c]-=delta;}
                else d[c]-=delta;
                j=best;
            }while(owner[j]);
            do{int p=via[j];owner[j]=owner[p];j=p;}while(j);
        }
        for(int i=0;i<m;i++)for(int j=0;j<m;j++)w[i][j]-=u[i+1]+v[j+1];
        for(int i=0;i<m;i++){
            iota(byRow[i],byRow[i]+m,0);iota(byCol[i],byCol[i]+m,0);
            sort(byRow[i],byRow[i]+m,[&](int a,int b){return w[i][a]<w[i][b];});
            sort(byCol[i],byCol[i]+m,[&](int a,int b){return w[a][i]<w[b][i];});
        }
    }
    // Archiving a row and a column changes a row/column minimum only when
    // its minimizing partner vanished. Use second minima to price all choices.
    void bounds(Mask remaining,int last,double *bound)const{
        int sink=size-1;
        Mask rows=remaining|(Mask(1)<<last),cols=remaining|(Mask(1)<<sink);
        double rowSum=0,colSum=0,colDrop=0,loss[cap+1]{},colBase[cap+1]{};
        double lastBase=0,lastDelta=0,damaged[cap+1]{};
        int lastBest=-1;
        for(Mask r=rows;r;r&=r-1){
            int i=__builtin_ctzll(r),j0=-1,j1=-1;
            for(int rank=0;rank<size;++rank){
                int j=byRow[i][rank];
                if((cols>>j)&1){
                    if(j0<0)j0=j;
                    else{j1=j;break;}
                }
            }
            if(j1<0)j1=j0;
            double a=w[i][j0],diff=w[i][j1]-a;
            rowSum+=a;loss[j0]+=diff;
            if(i==last){lastBase=a;lastDelta=diff;lastBest=j0;}
        }
        for(Mask c=cols;c;c&=c-1){
            int j=__builtin_ctzll(c),i0=-1,i1=-1;
            for(int rank=0;rank<size;++rank){
                int i=byCol[j][rank];
                if((rows>>i)&1){
                    if(i0<0)i0=i;
                    else{i1=i;break;}
                }
            }
            if(i1<0)i1=i0;
            colBase[j]=w[i0][j];colSum+=colBase[j];
            if(i0==last){damaged[j]=w[i1][j]-colBase[j];colDrop+=damaged[j];}
        }
        for(Mask c=remaining;c;c&=c-1){
            int j=__builtin_ctzll(c);
            bound[j]=max(rowSum-lastBase+loss[j]-(j==lastBest?lastDelta:0),
                         colSum-colBase[j]+colDrop-damaged[j]);
        }
    }
};

bool pass(const vector<int>& route,const vector<int>& cuts,int width,double until,int mode){
    int k=int(cuts.size())-1;
    if(k<2 || k>cap)return false;
    auto e=evaluate(route);
    long long cost=e.cost;
    double center=max(1.,Qsum+e.gain),scale=center/budget;
    int left=cuts.front(),right=cuts.back();
    vector<int> which(n,-1);
    vector<Segment>b;
    for(int j=0;j<k;j++){
        Segment seg{cuts[j],cuts[j+1],left,right-1};
        for(int t=seg.l;t<seg.h;t++){
            int a=route[t];which[a]=j;
            seg.low=max(seg.low,lo[a]-(t-seg.l));seg.high=min(seg.high,hi[a]-(t-seg.l));
            seg.out+=O[a];seg.price+=P[a];
        }
        b.push_back(seg);
    }
    for(int i=left;i<right;i++)for(int p:pred[route[i]]){
        int a=which[p],v=which[route[i]];
        if(a>=0 && a!=v)b[v].needs|=Mask(1)<<a;
    }
    long long regret[cap][cap]{},lb=cost;
    Mask after[cap]{};
    for(int i=0;i<k;i++)for(int j=i+1;j<k;j++){
        bool forced=(b[j].needs>>i)&1;
        forced|=b[i].high<b[j].low+(b[j].h-b[j].l);
        if(forced)b[j].needs|=Mask(1)<<i;
    }
    for(int j=0;j<k;j++)for(int i=j-1;i>=0;i--)if((b[j].needs>>i)&1)b[j].needs|=b[i].needs;
    for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)if((b[j].needs>>i)&1)after[i]|=Mask(1)<<j;
    for(int i=0;i<k;i++)for(int j=i+1;j<k;j++){
        long long ij=1LL*b[i].out*b[j].price,ji=1LL*b[j].out*b[i].price;
        if(!((b[j].needs>>i)&1)){regret[i][j]=max(0LL,ij-ji);regret[j][i]=max(0LL,ji-ij);}
        lb-=regret[i][j];
    }
    auto edge=[&](int a,int z){return a<0||z<0?0.:-S[a][z]+.002*center*R[a][z];};
    Relaxation relax(k+1);
    auto &w=relax.w;
    for(int i=0;i<k;i++){
        w[k][i]=b[i].low<=left && !b[i].needs?edge(left?route[left-1]:-1,route[b[i].l]):inf;
        w[i][k]=b[i].high>=right-(b[i].h-b[i].l) && !after[i]?edge(route[b[i].h-1],right<n?route[right]:-1):inf;
        for(int j=0;j<k;j++){
            int len=b[i].h-b[i].l;
            bool no=i==j || ((after[j]>>i)&1) || (after[i]&b[j].needs) ||
                    max(b[i].low,b[j].low-len)>min(b[i].high,b[j].high-len);
            w[i][j]=no?inf:edge(route[b[i].h-1],route[b[j].l]);
        }
    }
    w[k][k]=inf;relax.price();
    vector<Mask> expired(right-left+1);
    for(int p=left;p<=right;p++)for(int j=0;j<k;j++)
        if(b[j].high<p)expired[p-left]|=Mask(1)<<j;
    struct Trace{int prev,job;};vector<Trace> trace;
    State root;root.last=k;root.pos=left;
    vector<State> beam{root};const Mask all=(Mask(1)<<k)-1;
    double incumbent=scale*(cost-lb)+w[k][0]+w[k-1][k];
    for(int j=1;j<k;j++)incumbent+=w[j-1][j];
    double before=bestValue;
    for(int level=0;level<k;level++){
        if(elapsed()>=until)return false;
        vector<Move> moves;moves.reserve(beam.size()*k);
        for(const State &s:beam){
            Mask rem=all^s.used;
            double bound[cap+1];
            relax.bounds(rem,s.last,bound);
            for(Mask opts=rem;opts;opts&=opts-1){
                int j=__builtin_ctzll(opts);Mask bit=Mask(1)<<j;
                if((b[j].needs&rem) || s.pos<b[j].low || s.pos>b[j].high || w[s.last][j]>inf/2)continue;
                State next=s;next.used|=bit;next.last=j;next.pos+=b[j].h-b[j].l;
                if(expired[next.pos-left]&~next.used)continue;
                for(Mask t=rem^bit;t;t&=t-1)next.paid+=regret[j][__builtin_ctzll(t)];
                if(next.paid+lb>budget)continue;
                next.arc+=w[s.last][j];
                double lower=next.arc+scale*next.paid+bound[j];
                if(lower>=incumbent+1e-7)continue;
                // Mild incumbent-position bias helps distinguish completions
                // with similar bounds near the beginning of a long route.
                double rank=lower;
                if(mode%3)rank+=.08*abs(s.pos-b[j].l);
                moves.push_back({rank,next,s.path});
            }
        }
        if(moves.empty())break;
        int num=min(int(moves.size()),width*7);
        auto cmp=[](const Move &a,const Move &b){return a.rank<b.rank;};
        if(num<int(moves.size()))nth_element(moves.begin(),moves.begin()+num,moves.end(),cmp);
        sort(moves.begin(),moves.begin()+num,cmp);
        unordered_set<uint64_t> seen;
        beam.clear();
        for(int t=0;t<num && int(beam.size())<width;t++){
            auto &m=moves[t];
            uint64_t key=(m.s.used<<6)|m.s.last;
            if(!seen.insert(key).second)continue;
            m.s.path=int(trace.size());trace.push_back({m.parent,m.s.last});
            beam.push_back(m.s);
        }
    }
    for(auto &s:beam)if(s.used==all){
        vector<int> result=route;int write=right;
        for(int h=s.path;h>=0;h=trace[h].prev){
            auto seg=b[trace[h].job];
            write-=seg.h-seg.l;
            copy(route.begin()+seg.l,route.begin()+seg.h,result.begin()+write);
        }
        consider(result);
    }
    return bestValue>before+1e-12;
}
}

namespace residual_beam {
// Learn which boundaries persist in good routes. Each rebuild starts from a
// weak boundary, follows possible replacement arcs, and frees adjacent cuts
// so individual vertices can move as well as their surrounding chains.
struct Policy {
    vector<float> trust;
    vector<int> previous;
    explicit Policy(int size):trust(size*size){}
    void observe(const vector<int>& a){
        if(a==previous)return;
        for(float& v:trust)v*=.85f;
        for(int j=1;j<n;j++)trust[a[j-1]*n+a[j]]+=.15f;
        previous=a;
    }
    vector<int> cuts(const vector<int>& a,int l,int h,int m,double center,int round){
        vector<int> result{l,h};
        vector<unsigned char> used(n+1);
        auto add=[&](int i){
            if(i<=l||i>=h||used[i]||int(result.size())==m+1)return;
            result.push_back(i);used[i]=1;
        };
        auto score=[&](int x,int y){return S[x][y]-.002*center*R[x][y]+18.*trust[x*n+y];};
        vector<pair<double,int>> priority;
        vector<double> old(n);
        for(int j=l+1;j<h;j++){
            old[j]=score(a[j-1],a[j]);
            priority.emplace_back(-.65*old[j]+double(rng()%10000)*.013,j);
        }
        sort(priority.begin(),priority.end(),greater<pair<double,int>>());
        if(round%4!=1){
            int t=0;
            for(int chain=0;chain<3 && int(result.size())<m;++chain){
                while(t<int(priority.size())&&used[priority[t].second])++t;
                if(t==int(priority.size()))break;
                int i=priority[t++].second;add(i);
                for(int r=0;r<m/3;++r){
                    int u=a[i-1],jbest=-1;
                    double merit=-1e100;
                    for(int j=l+1;j<h;j++)if(!used[j]){
                        int v=a[j];if(u==v)continue;
                        if(max(lo[u],lo[v]-1)>min(hi[u],hi[v]-1))continue;
                        double price=0;
#ifdef WITH_PRICED
                        if(round%3!=0)price=min(1e6,priced::edge(u,v))*.35;
#endif
                        double x=score(u,v)-.60*old[j]-price
                                -45.*abs(i-j)/(h-l)+double(rng()%1000)*.021;
                        if(x>merit){merit=x;jbest=j;}
                    }
                    if(jbest<0)break;
                    add(jbest);
                    if(rng()&1)add(i-1);
                    if(rng()&1)add(jbest+1);
                    i=jbest;
                }
            }
        }
        for(auto &kv:priority){if(int(result.size())>=m+1)break;add(kv.second);}
        sort(result.begin(),result.end());
        return result;
    }
};
}

void antImprove(double until){
    using namespace residual_beam;
    static int passNumber=0;
    static Policy policy(n);
    while(elapsed()+.001<until){
        int round=passNumber++;
        if(bestRoute.empty() || n<5)return;
        const auto route=bestRoute;
        policy.observe(route);
        int m=min(n,14+int(rng()%14));
        int span=(round%5==0)?n:min(n,m*(1+int(rng()%4))+int(rng()%m));
        int l=rng()%(n-span+1);
        const double center=Qsum+evaluate(route).gain;
        auto cuts=policy.cuts(route,l,l+span,m,center,round);
        pass(route,cuts,24+round%3*16,until,round);
    }
}
