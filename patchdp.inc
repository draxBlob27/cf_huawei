// Reassign the jobs from several separated stretches of the path. Each DP
// state schedules one subset of these jobs, fixing the token prefix exactly.
namespace patch_dp {
struct Search {
    route_guided::Search g;
    vector<int> mark,member,site;
    vector<vector<int>> incoming;
    vector<float> table;
    vector<signed char> parent;
    vector<long long> sumOut;
    int stamp=0;
    explicit Search(const vector<int>& path):g(path),mark(n),member(n),incoming(n){
        for(int u=0;u<n;u++)for(int j=0;j<min(12,g.K);j++){
            int v=g.candidates[u*g.K+j];if(v>=0)incoming[v].push_back(u);
        }
    }
    void choose(int h,int pass){
        site.clear();++stamp;
        auto add=[&](int p){if(p>=0 && p<n && mark[p]!=stamp && (int)site.size()<h){mark[p]=stamp;site.push_back(p);}};
        auto patch=[&](int p){
            add(p);int l=p,r=p;int length=1+g.pick(pass%4?4:2);
            for(int k=1;k<length;k++){if(g.pick(2))add(--l);else add(++r);}
        };
        int c=g.pick(n);
        for(int t=0;t<4;t++){int j=1+g.pick(n-1);if(!c || g.regret(j)>g.regret(c))c=j;}
        patch(c);
        for(int tries=0;(int)site.size()<h;tries++){
            if(tries>5*h){add(g.pick(n));continue;}
            int i=site[g.pick(site.size())],u=g.a[i],j=-1;
            int type=g.pick(10);
            if(type<=2){
                int v=g.candidates[u*g.K+g.pick(min(g.K,18))];
                if(v>=0){j=g.cur.pos[v];if(g.pick(2))add(i+1);else add(j-1);}
            }else if(type<=4 && !incoming[u].empty()){
                int v=incoming[u][g.pick(incoming[u].size())];j=g.cur.pos[v];
                if(g.pick(2))add(i-1);else add(j+1);
            }else if(type<=7){
                int radius=pass%4==0?10:pass%4==1?min(40,n):max(5,n/7);
                j=clamp(i+g.pick(radius*2+1)-radius,0,n-1);
            }else j=g.pick(n);
            if(j>=0)patch(j);
        }
        sort(site.begin(),site.end());
    }
    vector<int> optimize(double rate){
        int h=site.size(),M=1<<h;
        vector<int> jobs(h),allowed(h),needs(h);
        vector<double> adj(h*h),fixed(h*h);
        vector<long long> fixedOut(h),fixedPin(h);
        fill(member.begin(),member.end(),-1);
        for(int j=0;j<h;j++){jobs[j]=g.a[site[j]];member[jobs[j]]=j;}
        long long selectedOut=0,selectedPin=0;
        for(int i=0;i<h;i++)selectedPin+=P[jobs[i]];
        for(int t=0;t<h;t++){
            int p=site[t],v=jobs[t];
            fixedOut[t]=g.cur.op[p]-selectedOut;
            selectedOut+=O[v];selectedPin-=P[v];
            fixedPin[t]=g.cur.pp[n]-g.cur.pp[p+1]-selectedPin;
        }
        for(int j=0;j<h;j++){
            int v=jobs[j],l=lo[v],r=hi[v];
            for(int u:pred[v]){if(member[u]<0)l=max(l,g.cur.pos[u]+1);else needs[j]|=1<<member[u];}
            for(int u:succ[v])if(member[u]<0)r=min(r,g.cur.pos[u]-1);
            for(int i=0;i<h;i++)adj[i*h+j]=g.weight(jobs[i],v);
            for(int t=0;t<h;t++)if(l<=site[t] && site[t]<=r){
                allowed[t]|=1<<j;
                double edges=0;
                if(t==0||site[t-1]+1<site[t])edges+=g.weight(g.a[site[t]-1],v);
                if(t+1==h||site[t]+1<site[t+1])edges+=g.weight(v,g.a[site[t]+1]);
                long long dc=P[v]*(fixedOut[t]-g.cur.op[site[j]])+O[v]*(fixedPin[t]-fixedPin[j]);
                fixed[t*h+j]=edges-rate*dc;
            }
        }
        table.resize(M*h);parent.resize(M*h);sumOut.resize(M);
        fill(table.begin(),table.end(),-1e30f);sumOut[0]=0;
        for(int mask=0;mask<M-1;mask++){
            int t=__builtin_popcount(unsigned(mask));
            if(mask){int j=__builtin_ctz(unsigned(mask));sumOut[mask]=sumOut[mask&(mask-1)]+O[jobs[j]];}
            if(!(allowed[t]&~mask))continue;
            const auto* previous=table.data()+mask*h;
            int ids[16],count=0,bestLast=-1;
            for(int m=mask;m;m&=m-1){
                int i=__builtin_ctz(unsigned(m));if(previous[i]<-1e25f)continue;
                ids[count++]=i;if(bestLast<0 || previous[i]>previous[bestLast])bestLast=i;
            }
            if(mask && !count)continue;
            bool adjacent=t && site[t-1]+1==site[t];
            for(int m=allowed[t]&~mask;m;m&=m-1){
                int j=__builtin_ctz(unsigned(m));
                if(needs[j]&~mask)continue;
                int last=bestLast;
                double top=last<0?0.:previous[last];
                if(adjacent){
                    top=-1e29;
                    for(int z=0;z<count;z++){
                        int i=ids[z];double v=previous[i]+adj[i*h+j];
                        if(v>top){top=v;last=i;}
                    }
                }
                int dest=(mask|1<<j)*h+j;
                table[dest]=top+fixed[t*h+j]-rate*(sumOut[mask]*P[jobs[j]]);parent[dest]=last;
            }
        }
        int mask=M-1;
        auto end=table.data()+mask*h;
        int last=max_element(end,end+h)-end;
        if(end[last]<-1e25f)return {};
        vector<int> result=g.cur.a;
        for(int t=h;t-->0;){
            result[site[t]]=jobs[last];int prev=parent[mask*h+last];mask^=1<<last;last=prev;
        }
        return result;
    }
};
}
void patchDP(vector<int> route,double until){
    if(n<6 || route.empty() || elapsed()>=until-.012 || evaluate(route).cost>budget)return;
    patch_dp::Search search(route);auto& g=search.g;
    int idle=0;
    for(int r=0;elapsed()<until-.005;r++){
        int h=min(n,8+g.pick(4));
        search.choose(h,r);
        double rate=g.costRate;
        for(int i=0;i<2;i++){
            auto next=search.optimize(rate);if(next.empty())break;
            auto v=evaluate(next);if(!v.structural)break;
            if(v.cost<=budget){
                consider(next);
                if(next!=g.cur.a){g.cur=route_search::Route(next);g.rebuild();idle=0;}
                else ++idle;
                break;
            }
            rate*=3.1;
        }
        if(idle>=15){g.penalize(max(2,n/35));idle=0;}
        if(r%200==199){g.cur=route_search::Route(bestRoute);g.rebuild();}
    }
}
