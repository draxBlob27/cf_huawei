namespace latent_order {
struct Ranker {
    const construction::StaticData& d;
    vector<double> center,symmetric,dag,price;
    vector<int> by;
    Ranker():d(construction::instance()),center(n),symmetric(n),dag(n),price(n),by(n){
        iota(by.begin(),by.end(),0);
        vector<int> widths;
        for(int u=0;u<n;u++)if(lo[u]>0 && hi[u]<n-1)widths.push_back(hi[u]-lo[u]);
        sort(widths.begin(),widths.end());
        double radius=widths.empty()?n*.2:widths[widths.size()/2]*.5;
        for(int i=0;i<n;i++){
            center[i]=.5*(lo[i]+hi[i]);
            symmetric[i]=center[i];
            if(!lo[i] && hi[i]<n-1)symmetric[i]=max(0.,hi[i]-radius);
            if(lo[i] && hi[i]==n-1)symmetric[i]=min(n-1.,lo[i]+radius);
            int pre=0,post=0;
            for(int j=0;j<n;j++){pre+=d.reaches[j][i];post+=d.reaches[i][j];}
            // Reachability yields a hard lower/upper slot and an empirical rank.
            double p=pre+.5,q=post+.5;
            dag[i]=.5*(max(d.earliest[i],pre)+min(d.latest[i],n-1-post))*.55+
                   (n-1)*p/(p+q)*.45;
            price[i]=d.costRank[i];
        }
    }
    vector<int> schedule(const vector<double>& target,bool backwards,double edgeMix){
        vector<int> degree(n),low(n),high(n),due(n),out;
        const auto& next=backwards?pred:succ;
        for(int i=0;i<n;i++){
            degree[i]=(backwards?succ[i]:pred[i]).size();
            low[i]=backwards?n-1-d.latest[i]:d.earliest[i];
            high[i]=backwards?n-1-d.earliest[i]:d.latest[i];
            ++due[high[i]];
        }
        for(int k=0;k<n;k++){
            int lim=k,left=due[k];
            while(lim+1<n && left<lim-k+1)left+=due[++lim];
            int pick=-1;double best=-1e100;
            for(int u=0;u<n;u++)if(degree[u]==0 && low[u]<=k && high[u]<=lim){
                double z=(backwards?target[u]:-target[u]);
                if(k && edgeMix){
                    int a=backwards?u:out.back(),b=backwards?out.back():u;
                    z+=edgeMix*(S[a][b]-.002*d.coefficient*R[a][b]);
                }
                if(z>best){best=z;pick=u;}
            }
            if(pick<0)return {};
            out.push_back(pick);--due[high[pick]];degree[pick]=-1;
            for(int j:next[pick])--degree[j];
        }
        if(backwards)reverse(out.begin(),out.end());
        return out;
    }
    void tryRank(const vector<double>& target,double mix,double until){
        stable_sort(by.begin(),by.end(),[&](int a,int b){return target[a]<target[b];});
        consider(by);
        for(int rev=0;rev<2 && elapsed()<until;rev++)consider(schedule(target,rev,mix));
    }
};

struct Link {int u,v; double merit;};
}
void structureSeeds(double until){
    using namespace latent_order;
    if(n<2 || elapsed()>=until)return;
    Ranker f;
    vector<double> key(n),hint(n),net(n),balance(n),bestFrom(n,-1e100),bestTo(n,-1e100);
    for(int mode=0;mode<5 && elapsed()<until;mode++){
        for(int i=0;i<n;i++){
            double eps=1e-6*f.price[i]+1e-8*i;
            if(mode==0)key[i]=f.symmetric[i]+eps;
            if(mode==1)key[i]=f.center[i]+eps;
            if(mode==2)key[i]=.66*f.dag[i]+.34*f.symmetric[i]+eps;
            if(mode==3)key[i]=.40*f.price[i]+.4*f.symmetric[i]+.2*f.dag[i]+eps;
            if(mode==4)key[i]=f.price[i]+eps;
        }
        f.tryRank(key,mode==3?n*.001:0.,until);
    }
    if(elapsed()>=until)return;
    double scale=f.d.coefficient;
    vector<vector<double>> arc(n,vector<double>(n));
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){
        double e=S[i][j]-.002*scale*R[i][j];
        arc[i][j]=e;net[i]+=e;net[j]-=e;
        if(!f.d.reaches[j][i]){bestFrom[i]=max(bestFrom[i],e);bestTo[j]=max(bestTo[j],e);}
    }
    vector<int> sorted(n);iota(sorted.begin(),sorted.end(),0);
    sort(sorted.begin(),sorted.end(),[&](int a,int b){return net[a]>net[b];});
    for(int i=0;i<n;i++)balance[sorted[i]]=i;
    for(int i=0;i<n;i++)hint[i]=.45*f.symmetric[i]+.35*f.dag[i]+.2*f.price[i];
    for(int mode=0;mode<2 && elapsed()<until;mode++){
        vector<Link> links;links.reserve(n*n);
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j && !f.d.reaches[j][i]
              && max(f.d.earliest[i],f.d.earliest[j]-1)<=min(f.d.latest[i],f.d.latest[j]-1)){
            double merit=arc[i][j];
            if(mode)merit-=.38*(bestFrom[i]+bestTo[j])+.05*abs(hint[i]+1-hint[j]);
            links.push_back({i,j,merit});
        }
        sort(links.begin(),links.end(),[](const Link&a,const Link&b){return a.merit>b.merit;});
        vector<int> component(n),next(n,-1),prev(n,-1),size(n,1),startLo=f.d.earliest,startHi=f.d.latest;
        iota(component.begin(),component.end(),0);
        auto root=[&](int x){while(x!=component[x])x=component[x]=component[component[x]];return x;};
        for(auto e:links){
            if(next[e.u]>=0 || prev[e.v]>=0)continue;
            int x=root(e.u),y=root(e.v);if(x==y)continue;
            int low=max(startLo[x],startLo[y]-size[x]),high=min(startHi[x],startHi[y]-size[x]);
            if(low>high)continue;
            // A predecessor in the following chain would invalidate this join.
            bool bad=false;
            for(int v=e.v;v>=0 && !bad;v=next[v])
                for(int u=e.u;u>=0;u=prev[u])if(f.d.reaches[v][u]){bad=true;break;}
            if(bad)continue;
            next[e.u]=e.v;prev[e.v]=e.u;
            size[x]+=size[y];startLo[x]=low;startHi[x]=high;component[y]=x;
        }
        vector<pair<double,int>> chains;
        for(int i=0;i<n;i++)if(prev[i]<0){
            double avg=0;int count=0;
            for(int v=i;v>=0;v=next[v]){avg+=hint[v];count++;}
            chains.push_back({avg/count,i});
        }
        sort(chains.begin(),chains.end());int index=0;
        for(auto c:chains)for(int v=c.second;v>=0;v=next[v])key[v]=index++;
        f.tryRank(key,n*.002,until);
    }
    if(elapsed()>=until)return;
    // Symmetric affinity reveals one-dimensional neighborhoods and clusters.
    // Landmark distances cover narrow bands where a direct gain can be noisy.
    vector<vector<pair<int,double>>> graph(n);
    int neighbors=min(n-1,max(5,min(18,int(sqrt(n)))));
    for(int i=0;i<n;i++){
        vector<pair<double,int>> row;row.reserve(n-1);
        for(int j=0;j<n;j++)if(i!=j)row.push_back({-.5*(arc[i][j]+arc[j][i]),j});
        partial_sort(row.begin(),row.begin()+neighbors,row.end());
        double span=max(1.,row[neighbors-1].first-row[0].first);
        for(int k=0;k<neighbors;k++){
            int j=row[k].second;
            double length=.3+(row[k].first-row[0].first)/span;
            graph[i].emplace_back(j,length);graph[j].emplace_back(i,length);
        }
    }
    auto distance=[&](int start){
        vector<double> d(n,1e20);d[start]=0;
        priority_queue<pair<double,int>,vector<pair<double,int>>,greater<pair<double,int>>> pq;
        pq.push({0,start});
        while(!pq.empty()){
            auto [v,u]=pq.top();pq.pop();if(v!=d[u])continue;
            for(auto [j,w]:graph[u])if(v+w<d[j]){
                d[j]=v+w;pq.push({v+w,j});
            }
        }
        return d;
    };
    vector<char> done(n);
    vector<pair<double,vector<int>>> clusters;
    for(int start=0;start<n;start++)if(!done[start]){
        auto dist0=distance(start);int far=start;
        for(int i=0;i<n;i++)if(dist0[i]<1e19 && dist0[i]>dist0[far])far=i;
        auto dA=distance(far);int farB=far;
        for(int i=0;i<n;i++)if(dA[i]<1e19 && dA[i]>dA[farB])farB=i;
        auto dB=distance(farB);vector<int> vertices;double avg=0;
        for(int i=0;i<n;i++)if(dA[i]<1e19){done[i]=true;vertices.push_back(i);avg+=hint[i];}
        sort(vertices.begin(),vertices.end(),[&](int a,int b){return dA[a]-dB[a]<dA[b]-dB[b];});
        double orient=0;
        for(int j=0;j<int(vertices.size());j++)orient+=hint[vertices[j]]*(2*j-int(vertices.size())+1);
        if(orient<0)reverse(vertices.begin(),vertices.end());
        clusters.push_back({avg/vertices.size(),move(vertices)});
    }
    sort(clusters.begin(),clusters.end());int k=0;
    for(auto& c:clusters)for(int i:c.second)key[i]=k++;
    f.tryRank(key,n*.001,until);
    if(elapsed()<until){
        for(double& x:key)x=n-1-x;
        f.tryRank(key,0,until);
    }
    if(elapsed()<until)f.tryRank(balance,n*.001,until);
    // Visit affinity communities in Smith-ratio order, mixing nearby community
    // ranks with the cost rank of individual jobs and their directed arcs.
    struct Group {vector<int> nodes;long long o=0,p=0;};
    for(int round=0;round<3 && elapsed()<until;round++){
        vector<Group> groups;
        for(auto& c:clusters){
            int grain=round==0?n:(round==1?max(5,int(sqrt(n))):max(4,n/12));
            for(int s=0;s<int(c.second.size());s+=grain){
                groups.emplace_back();auto& h=groups.back();
                for(int k=s;k<min(s+grain,int(c.second.size()));k++){
                    int u=c.second[k];h.o+=O[u];h.p+=P[u];h.nodes.push_back(u);
                }
            }
        }
        stable_sort(groups.begin(),groups.end(),[](const Group& a,const Group& b){return a.o*b.p<b.o*a.p;});
        int offset=0;
        for(auto& h:groups){
            for(int u:h.nodes)key[u]=offset+.35*h.nodes.size()*f.price[u]/n;
            offset+=h.nodes.size();
        }
        for(double w: {0.006,0.018,0.05}) {
            if(elapsed()>=until)break;
            f.tryRank(key,n*w,until);
        }
    }
}
