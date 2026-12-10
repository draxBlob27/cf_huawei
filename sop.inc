// Best compatible set of three-cut moves for a directed precedence-constrained path.
// A single untouched node between moves makes edge, risk and token-cost deltas additive.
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
