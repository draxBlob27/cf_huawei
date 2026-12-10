// Use a second topological order to permute any interval of a feasible route.
// Every interval contains the same jobs as before, so all external precedence
// constraints and token prefixes remain valid. Combine separated profitable
// intervals using weighted interval scheduling.
namespace splice {
struct Cut {int l=-1,r=-1;long long dc=0;double delta=0;};
vector<int> combine(const vector<int>& base,const vector<int>& mate,double until,int span,double factor){
    if(base==mate || base.empty() || mate.empty() || elapsed()>=until-.002)return base;
    auto ev=evaluate(base);
    if(!ev.structural || ev.cost>budget)return base;
    vector<int> rank(n);for(int i=0;i<n;i++)rank[mate[i]]=i;
    double scale=max(1.,Qsum+ev.gain),rate=scale*factor/budget;
    auto edge=[&](int x,int y){return (x==n || y==n)?0.:S[x][y]-.002*scale*R[x][y];};
    vector<double> dp(n+1);
    vector<Cut> parent(n+1);
    Cut single;
    vector<int> seq;seq.reserve(min(span,n));
    for(int l=0;l<n;l++){
        if((l&15)==0 && elapsed()>until)break;
        if(l && dp[l-1]>dp[l]){dp[l]=dp[l-1];parent[l]={};}
        double prior=l?dp[l-1]:0.,inside=0;
        int before=l?base[l-1]:n;
        long long dc=0;seq.clear();
        int firstViolation=-1;
        for(int r=l;r<min(n,l+span);r++){
            int v=base[r];
            int at=lower_bound(seq.begin(),seq.end(),rank[v],[&](int job,int q){return rank[job]<q;})-seq.begin();
            int a=at?seq[at-1]:n,b=at<(int)seq.size()?seq[at]:n;
            inside+=edge(a,v)+edge(v,b)-edge(a,b)-(r==l?0.:edge(base[r-1],v));
            long long o=0,p=0;bool high=false;
            for(int t=at;t<(int)seq.size();t++){
                int u=seq[t];o+=O[u];p+=P[u];if(l+t+1>hi[u])high=true;
            }
            if(high || l+at>hi[v])break;
            dc+=1LL*O[v]*p-o*P[v];
            seq.insert(seq.begin()+at,v);
            if(l+at<lo[v])firstViolation=v;
            if(firstViolation>=0){
                bool bad=false;
                for(int t=0;t<(int)seq.size();t++)if(l+t<lo[seq[t]]){bad=true;firstViolation=seq[t];break;}
                if(bad)continue;
                firstViolation=-1;
            }
            if(dc>budget-ev.cost)continue;
            int after=r+1<n?base[r+1]:n;
            double d=inside+edge(before,seq.front())+edge(seq.back(),after)
                -edge(before,base[l])-edge(base[r],after)-rate*dc;
            if(d<=1e-7)continue;
            Cut move{l,r+1,dc,d};
            if(d>single.delta)single=move;
            if(dp[r+1]<prior+d){dp[r+1]=prior+d;parent[r+1]=move;}
        }
    }
    if(single.l<0)return base;
    int end=max_element(dp.begin(),dp.end())-dp.begin();
    vector<Cut> cuts;long long cost=ev.cost;
    while(end>0){
        auto m=parent[end];if(m.l<0){--end;continue;}
        cuts.push_back(m);cost+=m.dc;end=m.l-1;
    }
    if(cost>budget)cuts={single};
    auto result=base;
    for(auto c:cuts)sort(result.begin()+c.l,result.begin()+c.r,[&](int a,int b){return rank[a]<rank[b];});
    auto next=evaluate(result);
    if(next.structural && next.cost<=budget && next.objective>ev.objective+1e-12){consider(result);return result;}
    return base;
}
}
