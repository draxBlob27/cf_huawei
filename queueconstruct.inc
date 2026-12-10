// Jobs with similar incoming and outgoing interactions form separate queues.
// A beam constructs the route by merging the queues. Within each queue the
// order follows a feasible reference and every inter-queue token change is exact.
namespace queue_construct {
constexpr int cap=12;
struct Roles {
    vector<array<float,48>> feature,mean;
    vector<int> label;
    double fit=0;
    Roles(int k,double center):feature(n),mean(k),label(n){
        vector<int> spread(n);iota(spread.begin(),spread.end(),0);shuffle(spread.begin(),spread.end(),rng);
        for(int i=0;i<n;i++)for(int j=0;j<24;j++){
            int a=spread[j%n];
            feature[i][2*j]=S[i][a]-.002*center*R[i][a];
            feature[i][2*j+1]=S[a][i]-.002*center*R[a][i];
        }
        array<float,48> avg{};
        for(auto& v:feature)for(int j=0;j<48;j++)avg[j]+=v[j]/n;
        double total=0,error=0;
        for(auto &v:feature)for(int j=0;j<48;j++){v[j]-=avg[j];total+=v[j]*v[j];}
        for(int i=0;i<k;i++)mean[i]=feature[spread[i]];
        vector<int> count(k);
        for(int iter=0;iter<8;iter++){
            error=0;fill(count.begin(),count.end(),0);
            for(int i=0;i<n;i++){
                float best=1e35;
                for(int c=0;c<k;c++){
                    float v=0;for(int j=0;j<48;j++){float z=mean[c][j]-feature[i][j];v+=z*z;}
                    if(v<best){best=v;label[i]=c;}
                }
                count[label[i]]++;error+=best;
            }
            for(auto &v:mean)v.fill(0);
            for(int i=0;i<n;i++)for(int j=0;j<48;j++)mean[label[i]][j]+=feature[i][j];
            for(int i=0;i<k;i++){
                if(!count[i])mean[i]=feature[spread[(i+iter*k)%n]];
                else for(auto& x:mean[i])x/=count[i];
            }
        }
        fit=1.-error/max(1.,total);
    }
};
struct State{
    array<unsigned short,cap> used{};
    double score=0,rank=0;
    long long cost=0;
    unsigned long long key=0;
    int last,trace=-1;
};
struct Node{int prev,id;};
struct Merge {
    const vector<int>& a;const vector<int>& role;
    int K;
    vector<int> pos,which,step;
    vector<vector<int>> queues,outputs,prices;
    vector<array<unsigned short,cap>> req,prior;
    vector<vector<unsigned short>> due;
    vector<unsigned long long> salt;
    vector<double> arc;
    double rate;
    long long refCost;
    Merge(const vector<int>& path,const vector<int>& membership,int k,double center,double mult):
        a(path),role(membership),K(k),pos(n),which(n),step(n),queues(k),outputs(k),prices(k),
        req(n),prior(n),due(k,vector<unsigned short>(n)),salt(n),arc((n+1)*n),rate(center*mult/budget),refCost(evaluate(path).cost){
        for(int i=0;i<n;i++){
            int u=a[i],c=role[u];
            pos[u]=i;which[u]=c;step[u]=queues[c].size();
            for(int j=0;j<K;j++)prior[u][j]=queues[j].size();
            queues[c].push_back(u);salt[u]=(uint64_t(rng())<<32)|rng();
        }
        for(int c=0;c<K;c++){
            outputs[c]={0};prices[c]={0};
            for(int u:queues[c]){
                outputs[c].push_back(outputs[c].back()+O[u]);
                prices[c].push_back(prices[c].back()+P[u]);
                due[c][hi[u]]=max<int>(due[c][hi[u]],step[u]+1);
            }
            for(int i=1;i<n;i++)due[c][i]=max(due[c][i],due[c][i-1]);
        }
        for(int u=0;u<n;u++){
            for(int v:pred[u])req[u][which[v]]=max<int>(req[u][which[v]],step[v]+1);
            for(int v=0;v<n;v++)arc[u*n+v]=S[u][v]-.002*center*R[u][v];
        }
    }
    void run(int width,double until){
        vector<State> beam(1),pool;beam.front().last=n;
        pool.reserve(K*width);vector<Node> trace;trace.reserve(n*width);
        for(int at=0;at<n;at++){
            if(elapsed()>until-.002)return;
            pool.clear();
            for(auto& src:beam){
                int urgent=-1;
                for(int c=0;c<K;c++)if(src.used[c]<due[c][at]){
                    if(urgent!=-1 || src.used[c]+1<due[c][at]){urgent=-2;break;}
                    urgent=c;
                }
                if(urgent==-2)continue;
                for(int c=0;c<K;c++){
                    int h=src.used[c];
                    if((urgent>=0 && c!=urgent)||h==(int)queues[c].size())continue;
                    int u=queues[c][h];
                    if(at<lo[u]||at>hi[u])continue;
                    int oo=0,pp=0;bool ok=true;
                    for(int j=0;j<K;j++){
                        int t=src.used[j];
                        if(t<req[u][j]){ok=false;break;}
                        int v=prior[u][j];if(v>t){oo+=outputs[j][v]-outputs[j][t];pp+=prices[j][v]-prices[j][t];}
                    }
                    if(!ok)continue;
                    State s=src;
                    long long dc=1LL*O[u]*pp-1LL*P[u]*oo;
                    s.cost+=dc;s.score+=arc[src.last*n+u]-dc*rate;
                    s.rank=s.score-rate*6.*max(0LL,refCost+s.cost-budget);
                    if(at+1<n)s.rank-=.26*max(0,pos[u]-at);
                    s.used[c]++;s.last=u;s.key^=salt[u];pool.push_back(s);
                }
            }
            if(pool.empty())return;
            int take=min(int(pool.size()),width*4);
            auto cmp=[](const State& x,const State& y){return x.rank>y.rank;};
            if(take<(int)pool.size())nth_element(pool.begin(),pool.begin()+take,pool.end(),cmp);
            sort(pool.begin(),pool.begin()+take,cmp);
            unordered_set<uint64_t> seen;seen.reserve(width*2);beam.clear();
            for(int i=0;i<take && (int)beam.size()<width;i++){
                auto s=pool[i];if(!seen.insert(s.key+salt[s.last]).second)continue;
                trace.push_back({s.trace,s.last});s.trace=trace.size()-1;beam.push_back(s);
            }
            int count=at+1==n?width:((at+1)%max(8,n/6)==0?3:0);
            for(auto &s:beam){
                if(!count--)break;
                vector<int> seq;vector<unsigned char> placed(n);
                for(int h=s.trace;h>=0;h=trace[h].prev){seq.push_back(trace[h].id);placed[trace[h].id]=1;}
                reverse(seq.begin(),seq.end());for(auto u:a)if(!placed[u])seq.push_back(u);consider(seq);
            }
        }
    }
};
}
void queueSeeds(double until){
    if(n<20 || cheapRoute.empty() || elapsed()>=until-.012)return;
    int k=min(10,max(5,(int)sqrt(n)/2));
    double center=Qsum+80.*(n-1);
    queue_construct::Roles roles(k,center);
    if(roles.fit<.30)return;
    auto cheap=cheapRoute;
    for(int r=0;r<5 && elapsed()<until-.012;r++){
        auto base=r%2 && !bestRoute.empty()?bestRoute:cheap;
        if(r==2)roles=queue_construct::Roles(k,center);
        queue_construct::Merge merge(base,roles.label,k,center,r==3?1.8:1.);
        merge.run(n>310?100:160,until);
    }
}
