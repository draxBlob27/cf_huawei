// Four cuts l < m < q < r interchange the outer fragments. The token change
// is the cross product of totals over [l,q) and [m,r), despite the overlap.
// Enumerate every right-hand cut pair for each shortlisted left-hand pair.
namespace fourcut {
struct Pair{int l,q;double value;};
struct Move{int l=0,m=0,q=0,r=0;double value=0;long long dc=0;};
struct Search{
    route_guided::Search g;
    int w=n+1;
    vector<double> gain,dp;
    vector<unsigned short> reach,limit;
    vector<int> row;
    vector<Move> best;
    explicit Search(const vector<int>& path):g(path),gain(w*w),dp(w),reach(w*w),limit(w*w),row(w),best(w*w){}
    void prepare(){
        for(int i=0;i<=n;i++)for(int j=i+1;j<=n;j++){
            gain[i*w+j]=g.weight(g.a[i-1],g.a[j])+g.weight(g.a[j-1],g.a[i])-g.prevEdge[i]-g.prevEdge[j];
        }
        fill(reach.begin(),reach.end(),n);
        for(int l=n-1;l>=0;l--){
            fill(row.begin(),row.end(),n);
            for(int v:succ[g.a[l]]){int r=g.cur.pos[v];row[r]=r;}
            int next=n;for(int m=n;m>l;m--){
                next=min(next,row[m]);reach[l*w+m]=min(next,int(reach[(l+1)*w+m]));
            }
        }
        for(int q=0;q<n;q++){
            auto *cap=limit.data()+q*w;fill(cap,cap+n+1,n);
            for(int r=q;r<n;r++){
                int h=r-lo[g.a[r]]+1;if(h<=n)cap[h]=min<int>(cap[h],r);
            }
            for(int h=1;h<=q;h++)cap[h]=min(cap[h],cap[h-1]);
        }
    }
    int scan(int round,double until){
        prepare();fill(best.begin(),best.end(),Move{});
        const auto& c=g.cur;double rate=g.costRate;
        long long room=budget-c.cost;
        vector<Pair> starts,picks;
        for(int l=0;l+3<=n;l++){
            picks.clear();
            for(int q=l+2;q<n;q++){
                if(limit[q*w+q-l]<=q || hi[g.a[l]]<=l || reach[l*w+l+1]<=q)continue;
                double d=gain[l*w+q];
                double score=d+g.pick(1000)*(round%3==0?.003:.019);
                if(round%3==1)score-=65.*(q-l)/n;
                picks.push_back({l,q,score});
            }
            int k=min(int(picks.size()),n<135?28:n<310?18:14);
            partial_sort(picks.begin(),picks.begin()+k,picks.end(),[](auto& a,auto& b){return a.value>b.value;});
            starts.insert(starts.end(),picks.begin(),picks.begin()+k);
        }
        shuffle(starts.begin(),starts.end(),rng);
        int tried=0;
        for(auto p:starts){
            if((++tried&31)==0 && elapsed()>=until-.001)break;
            int l=p.l,q=p.q,cap=limit[q*w+q-l];double a=gain[l*w+q];
            long long o=c.op[q]-c.op[l],pin=c.pp[q]-c.pp[l];
            for(int m=l+1;m<q;m++){
                // No job from either left fragment may precede a job that
                // crosses it. The middle fragment shifts by r-q-(m-l).
                int h=min({cap,int(reach[l*w+m]),int(reach[m*w+q]),m+g.slack(g.spaceRight,l,m),
                           q+(m-l)+g.slack(g.spaceRight,m,q)});
                int low=max(q+1,q+(m-l)-g.slack(g.spaceLeft,m,q));
                for(int r=low;r<=h;r++){
                    long long dc=(c.op[r]-c.op[m])*pin-(c.pp[r]-c.pp[m])*o;
                    if(dc>room)continue;
                    double value=a+gain[m*w+r]-dc*rate;
                    auto &b=best[l*w+r];if(value>b.value+1e-7)b={l,m,q,r,value,dc};
                }
            }
        }
        fill(dp.begin(),dp.end(),0.);
        vector<Move> plan(w);
        Move strongest;
        for(int r=1;r<=n;r++){
            dp[r]=dp[r-1];
            for(int l=0;l+3<=r;l++){
                const auto& m=best[l*w+r];if(!m.r)continue;
                if(m.value>strongest.value)strongest=m;
                double v=(l?dp[l-1]:0.)+m.value;
                if(v>dp[r]){dp[r]=v;plan[r]=m;}
            }
        }
        if(!strongest.r)return 0;
        vector<Move> edits;long long dc=0;
        for(int r=n;r>0;){
            auto m=plan[r];if(!m.r){--r;continue;}
            edits.push_back(m);dc+=m.dc;r=m.l-1;
        }
        if(dc>room)edits={strongest};
        auto old=g.cur.a;
        for(auto m:edits)g.cur.change(m.l,m.m,m.q,m.r);
        auto ev=evaluate(g.cur.a);
        if(!ev.structural || ev.cost>budget){g.cur=route_search::Route(old);return 0;}
        consider(g.cur.a);g.cur=route_search::Route(g.cur.a);g.rebuild();return edits.size();
    }
};
}
void fourCutSearch(vector<int> route,double until){
    if(n<5 || route.empty() || elapsed()>=until-.007 || evaluate(route).cost>budget)return;
    fourcut::Search solver(route);
    for(int k=0;elapsed()<until-.007;k++){
        if(!solver.scan(k,until))solver.g.penalize(max(2,n/32));
        if(k%42==41){solver.g.cur=route_search::Route(bestRoute);solver.g.rebuild();}
    }
}
