// A partial assignment cycle gives the old successor of each cut to the previous cut.
// Close it after an odd number of cuts, then check the resulting route fragments.
namespace arc_exchange {
constexpr int MaxCuts=7;
struct Chain {
    array<int,MaxCuts> cut{};
    int size=0;
    double merit=0, bound=0;
};
struct Search {
    route_guided::Search g;
    vector<vector<int>> forward,backward;
    vector<double> change;
    vector<int> dagPrefix;
    vector<int> order;
    vector<int> nextPath;
    double bestDelta=0;
    int stride=n+1;
    explicit Search(const vector<int>& path):g(path),forward(n+1),backward(n+1),
        change(strideSize()),dagPrefix(strideSize()),order(n+1) {
        iota(order.begin(),order.end(),0);
    }
    static int strideSize(){return (n+1)*(n+1);}
    void prepare(int pass){
        int s=stride;
        auto &d=construction::instance();
        fill(dagPrefix.begin(),dagPrefix.end(),0);
        for(int a=0;a<n;a++)for(int b:succ[g.a[a]])dagPrefix[(a+1)*s+g.cur.pos[b]+1]=1;
        for(int a=1;a<=n;a++){
            int sum=0;
            for(int b=1;b<=n;b++){sum+=dagPrefix[a*s+b];dagPrefix[a*s+b]=sum+dagPrefix[(a-1)*s+b];}
        }
        for(int a=0;a<=n;a++)for(int b=0;b<=n;b++){
            int x=g.a[a-1],y=g.a[b];
            bool valid=(x==n || y==n)? (x!=y && (x!=n || !d.earliest[y]) && (y!=n || d.latest[x]==n-1)):
                x!=y && !d.reaches[y][x] && max(d.earliest[x],d.earliest[y]-1)<=min(d.latest[x],d.latest[y]-1);
            change[a*s+b]=valid?g.weight(x,y)-.5*(g.prevEdge[a]+g.prevEdge[b]):-1e12;
        }
        for(int rev=0;rev<2;rev++)for(int a=0;a<=n;a++){
            auto& out=rev?backward[a]:forward[a];out.clear();
            vector<pair<double,int>> picks,near;
            for(int b=0;b<=n;b++)if(a!=b){
                double merit=rev?change[b*s+a]:change[a*s+b];
                if(merit<-1e10)continue;
                int x=rev?g.a[b-1]:g.a[a-1],y=rev?g.a[a]:g.a[b];
                double price=priced::edge(x,y);
                if(price>=priced::impossible)continue;
                merit-=.5*price;
                picks.emplace_back(-merit,b);
                near.emplace_back(-merit+abs(a-b)*(pass%3==0?100.:230.)/n,b);
            }
            auto take=[&](auto& row,int limit){
                limit=min(limit,(int)row.size());partial_sort(row.begin(),row.begin()+limit,row.end());
                for(int k=0;k<limit;k++)if(find(out.begin(),out.end(),row[k].second)==out.end())out.push_back(row[k].second);
            };
            take(near,7);take(picks,7);
        }
    }
    bool edgeBetween(int l,int r,int u,int v) const {
        const auto& p=dagPrefix;int s=stride;
        return p[r*s+v]-p[l*s+v]-p[r*s+u]+p[l*s+u]>0;
    }
    void close(const Chain& chain,double quality) {
        const int k=chain.size;
        int jump[MaxCuts+2],bounds[MaxCuts+2],segments[MaxCuts+1],count=0;
        // Include the fixed path boundaries even when they are not active cuts.
        bounds[0]=0;int used=1;
        for(int i=0;i<k;i++)if(chain.cut[i] && chain.cut[i]<n){
            int j=used++;while(j>0 && bounds[j-1]>chain.cut[i]){bounds[j]=bounds[j-1];--j;}
            bounds[j]=chain.cut[i];
        }
        bounds[used]=n;
        for(int i=0;i<=used;i++)jump[i]=i;
        int loc[MaxCuts];
        for(int i=0;i<k;i++)loc[i]=lower_bound(bounds,bounds+used+1,chain.cut[i])-bounds;
        for(int i=0;i<k;i++)jump[loc[i]]=loc[i+1==k?0:i+1];
        int j=jump[0],at=0;
        long long tokens=0,dc=0;
        while(j!=used){
            int l=bounds[j],r=bounds[j+1],shift=at-l;
            if(shift>0 && shift>g.slack(g.spaceRight,l,r))return;
            if(shift<0 && -shift>g.slack(g.spaceLeft,l,r))return;
            segments[count++]=j;at+=r-l;
            dc+=(tokens-g.cur.op[l])*(g.cur.pp[r]-g.cur.pp[l]);
            tokens+=g.cur.op[r]-g.cur.op[l];j=jump[j+1];
        }
        if(count!=used || dc>budget-g.cur.cost)return;
        double delta=quality-dc*g.costRate;
        if(delta<=bestDelta+1e-7)return;
        for(int i=0;i<count;i++)for(int h=i+1;h<count;h++){
            int a=segments[h],b=segments[i];
            if(a<b && edgeBetween(bounds[a],bounds[a+1],bounds[b],bounds[b+1]))return;
        }
        bestDelta=delta;nextPath.clear();
        for(int i=0;i<count;i++){
            int t=segments[i];nextPath.insert(nextPath.end(),g.a+bounds[t],g.a+bounds[t+1]);
        }
    }
    void explore(int start,int pass,double until) {
        Chain initial;initial.cut[0]=start;initial.size=1;
        vector<Chain> beam{initial},pool;pool.reserve(1500);
        int depth=pass%4==2?7:5;
        int beamWidth=pass%3==1?16:9;
        int seen[MaxCuts*6+96];
        for(int d=1;d<depth && elapsed()<until;d++){
            pool.clear();
            for(const auto& cur:beam){
                int l=cur.cut[0],r=cur.cut[d-1],count=0;
                bool rev=(d+pass)%2;
                auto add=[&](int target){
                    if(target<0||target>n || find(seen,seen+count,target)!=seen+count)return;
                    seen[count++]=target;
                    if(find(cur.cut.begin(),cur.cut.begin()+d,target)!=cur.cut.begin()+d)return;
                    double gain=rev?change[target*stride+l]:change[r*stride+target];
                    if(gain < -1e10)return;
                    Chain v=cur;v.size=d+1;v.merit+=gain;
                    if(rev){for(int i=d;i;i--)v.cut[i]=v.cut[i-1];v.cut[0]=target;}
                    else v.cut[d]=target;
                    double closeGain=change[v.cut[d]*stride+v.cut[0]];
                    if(d%2==0 && closeGain>-1e10)close(v,v.merit+closeGain);
                    if(v.size<depth){
                        v.bound=v.merit+.12*max(-55.,closeGain)-abs(target-(rev?l:r))*(pass%3?50.:10.)/n
                            +g.pick(1000)*.013;
                        pool.push_back(v);
                    }
                };
                for(int e:(rev?backward[l]:forward[r]))add(e);
                if(d>=2)for(int e:(rev?forward[r]:backward[l]))add(e);
                for(int i=0;i<d;i++){add(cur.cut[i]-1);add(cur.cut[i]+1);}
                if(d+1==depth && n<=160 && pass%3==0){
                    for(int t=0;t<=n;t++){
                        if(find(cur.cut.begin(),cur.cut.begin()+d,t)!=cur.cut.begin()+d || find(seen,seen+count,t)!=seen+count)continue;
                        double h=change[r*stride+t]+change[t*stride+l];
                        if(h+cur.merit < bestDelta-35.)continue;
                        Chain v=cur;v.cut[d]=t;v.size=d+1;close(v,cur.merit+h);
                    }
                }
            }
            int keep=min(beamWidth,(int)pool.size());
            partial_sort(pool.begin(),pool.begin()+keep,pool.end(),[](const Chain& a,const Chain& b){return a.bound>b.bound;});
            beam.assign(pool.begin(),pool.begin()+keep);
        }
    }
};
}
void exchangeSearch(vector<int> path,double until){
    if(n<7 || path.empty() || elapsed()>=until-.02 || evaluate(path).cost>budget)return;
    arc_exchange::Search search(path);auto &g=search.g;
    for(int pass=0;elapsed()<until-.018;pass++){
        search.prepare(pass);shuffle(search.order.begin(),search.order.end(),rng);
        for(int i=0;i<=n && elapsed()<until-.002;i++){
            search.bestDelta=0;search.nextPath.clear();
            search.explore(search.order[i],pass,until);
            if(search.nextPath.empty())continue;
            auto e=evaluate(search.nextPath);
            if(e.structural && e.cost<=budget){
                consider(search.nextPath);g.cur=route_search::Route(search.nextPath);g.rebuild();break;
            }
        }
        if(pass%5==4)g.penalize(max(2,n/30));
    }
}
