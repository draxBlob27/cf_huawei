// Exchange two short paths. Either path may reverse during the exchange.
// External precedence bounds reduce each test to the two path endpoints.
namespace block_exchange {
struct Block {
    int s,h,first,last,low,high,earliestSucc,latestPred;
    bool rev;
    double inside;
    long long dc,out,pin;
};
struct Move {
    int l,m,q,r;
    bool revA,revB;
    double delta=0;
    long long dc;
};
struct Search {
    route_guided::Search g;
    vector<vector<Block>> blocks;
    vector<Move> single;
    vector<double> dp;
    explicit Search(const vector<int>& route):g(route),blocks(n),single(n+1),dp(n+1){}
    void build(int K,bool reverseAllowed){
        for(int i=0;i<n;i++){
            auto& row=blocks[i];row.clear();
            int l=0,h=n,rl=0,rh=n;
            bool reversible=true;
            double dg=0;long long dc=0;
            for(int j=i;j<n && j<i+K;j++){
                int u=g.a[j],k=j-i;
                l=max(l,lo[u]-k);h=min(h,hi[u]-k);
                if(k){rl--;rh--;}
                rl=max(rl,lo[u]);rh=min(rh,hi[u]);
                if(k){
                    dg+=g.weight(u,g.a[j-1])-g.prevEdge[j];
                    dc+=O[u]*(g.cur.pp[j]-g.cur.pp[i])-P[u]*(g.cur.op[j]-g.cur.op[i]);
                    for(int p:pred[u])if(g.cur.pos[p]>=i){reversible=false;break;}
                }
                if(k>=5 && k<K-1 && k!=7)continue;
                int before=-1,after=n;
                for(int p=i;p<=j;p++){
                    for(int x:pred[g.a[p]]){int t=g.cur.pos[x];if(t<i)before=max(before,t);}
                    for(int x:succ[g.a[p]]){int t=g.cur.pos[x];if(t>j)after=min(after,t);}
                }
                Block b{i,k+1,g.a[i],g.a[j],l,h,after,before,false,0,0,g.cur.op[j+1]-g.cur.op[i],g.cur.pp[j+1]-g.cur.pp[i]};
                row.push_back(b);
                if(reverseAllowed && k && reversible && rl<=rh){
                    b.first=g.a[j];b.last=g.a[i];b.low=rl;b.high=rh;b.rev=true;b.inside=dg;b.dc=dc;row.push_back(b);
                }
            }
        }
    }
    void apply(vector<int>& a,const Move& v){
        vector<int> temp;temp.reserve(v.r-v.l);
        auto add=[&](int l,int h,bool rev){
            if(rev){for(int i=h-1;i>=l;--i)temp.push_back(a[i]);}
            else temp.insert(temp.end(),a.begin()+l,a.begin()+h);
        };
        add(v.q,v.r,v.revB);add(v.m,v.q,false);add(v.l,v.m,v.revA);
        copy(temp.begin(),temp.end(),a.begin()+v.l);
    }
    int pass(double until,int k,bool rev,double factor){
        build(k,rev);auto& cur=g.cur;const auto* a=g.a;
        fill(single.begin(),single.end(),Move{});fill(dp.begin(),dp.end(),0.);
        long long headroom=budget-cur.cost;
        Move strongest{};double rate=g.costRate*factor;
        for(int l=0;l<n;l++){
            if((l&7)==0 && elapsed()>=until)break;
            if(l && dp[l-1]>dp[l]){dp[l]=dp[l-1];single[l]={};}
            double prefix=l?dp[l-1]:0;
            for(const auto &u:blocks[l]){
                int m=l+u.h;
                if(u.earliestSucc<=m || u.high<=l)continue;
                long long outU=u.out,pinU=u.pin;
                for(int q=m;q<n && q<u.earliestSucc && q<u.high+u.h;q++){
                    long long midOut=cur.op[q]-cur.op[m],midPin=cur.pp[q]-cur.pp[m];
                    int sl=q>m?g.slack(g.spaceLeft,m,q):n,sr=q>m?g.slack(g.spaceRight,m,q):n;
                    double lose=g.prevEdge[l]+g.prevEdge[m]+(q>m?g.prevEdge[q]:0.);
                    for(const auto& v:blocks[q]){
                        int r=q+v.h,newA=r-u.h;
                        if(r>u.earliestSucc || v.latestPred>=l || newA<u.low || newA>u.high || l<v.low || l>v.high)continue;
                        if(v.h-u.h>sr || u.h-v.h>sl)continue;
                        long long dc=u.dc+v.dc + v.out*pinU-outU*v.pin
                            +midOut*(pinU-v.pin)+midPin*(v.out-outU);
                        if(dc>headroom)continue;
                        double edge=g.weight(a[l-1],v.first)+g.weight(u.last,a[r])
                            +(q==m?g.weight(v.last,u.first):g.weight(v.last,a[m])+g.weight(a[q-1],u.first));
                        double delta=edge-lose-g.prevEdge[r]+u.inside+v.inside-rate*dc;
                        if(delta<=1e-7)continue;
                        Move move{l,m,q,r,u.rev,v.rev,delta,dc};
                        if(strongest.delta<delta)strongest=move;
                        if(dp[r]<prefix+delta){dp[r]=prefix+delta;single[r]=move;}
                    }
                }
            }
        }
        if(strongest.delta<=1e-7)return 0;
        int last=max_element(dp.begin(),dp.end())-dp.begin();
        vector<Move> moves;long long dc=0;
        for(int p=last;p>0;){
            const auto &v=single[p];
            if(v.delta){moves.push_back(v);dc+=v.dc;p=v.l-1;}
            else --p;
        }
        if(dc>headroom){moves.assign(1,strongest);}
        auto next=g.cur.a;
        for(auto& v:moves)apply(next,v);
        auto e=evaluate(next);
        if(!e.structural || e.cost>budget)return 0;
        consider(next);g.cur=route_search::Route(next);g.rebuild();return moves.size();
    }
};
}
void blockSearch(vector<int> order,double until){
    if(order.empty() || n<4 || elapsed()>=until-.008 || evaluate(order).cost>budget)return;
    block_exchange::Search search(order);auto& g=search.g;
    int idle=0;
    for(int p=0;elapsed()<until-.005;p++){
        int k=p%6==4?10:p%3==2?6:p%3==1?3:4;
        double factor=g.cur.cost>.987*budget && p%7==5 ? 1.8 : 1.;
        int changed=search.pass(until,k,p%5!=2,factor);
        if(changed==0||(++idle%7==0 && changed<3))g.penalize(max(2,n/32));
        if(p%40==39 && !bestRoute.empty()){
            g.cur=route_search::Route(bestRoute);g.rebuild();
        }
    }
}
