// A state schedules a prefix out of a sliding rank window. Scheduling j now
// crosses exactly the unselected jobs that precede j in the reference, giving
// its exact change to the full schedule's pairwise token cost.
namespace rank_beam {
using Bits=uint64_t;
struct State {Bits mask;double total,rank;long long dc;int p,last,trace;};
struct Trace {int prev,id;};
struct Solver {
    vector<int> a,pos,low,high,out,pin;
    vector<double> arc,source,target;
    vector<Bits> needs,due;
    vector<Trace> trace;
    long long refCost;
    int w,width;
    bool backward;
    double rate;
    Solver(vector<int> ref,int span,int beams,bool rev,double penalty):
        a(move(ref)),pos(n),low(n),high(n),out(n),pin(n),arc((n+1)*(n+1)),
        source(n+1),target(n+1),needs(n*span),due(n*(n+1)),w(span),width(beams),backward(rev){
        auto ev=evaluate(a);refCost=ev.cost;double scale=max(1.,Qsum+ev.gain);
        rate=scale*penalty/budget;
        if(rev)reverse(a.begin(),a.end());
        for(int j=0;j<n;j++)pos[a[j]]=j;
        for(int j=0;j<n;j++){
            int v=a[j];low[j]=rev?n-1-hi[v]:lo[v];high[j]=rev?n-1-lo[v]:hi[v];
            out[j]=rev?P[v]:O[v];pin[j]=rev?O[v]:P[v];
            auto& predList=rev?succ[v]:pred[v];
            for(int p=max(0,j-w+1);p<=j;p++){
                for(int u:predList)if(pos[u]>=p)needs[p*w+j-p]|=Bits(1)<<(pos[u]-p);
                due[high[j]*(n+1)+p]|=Bits(1)<<(j-p);
            }
        }
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){
            int x=rev?a[j]:a[i],y=rev?a[i]:a[j];
            arc[i*(n+1)+j]=S[x][y]-.002*scale*R[x][y];
        }
        // Row and column offsets sum to a constant along a complete path.
        // Fit offsets from feasible arcs near each price rank to account for
        // rare agents with intrinsically poor incoming or outgoing options.
        vector<double> row(n+1),col(n+1);
        for(int iter=0;iter<4;iter++){
            bool forward=iter%2==0;
            for(int i=0;i<n;i++){
                double best=-1e30,second=best;
                for(int j=max(0,i-w);j<min(n,i+w+1);j++)if(i!=j){
                    int x=forward?i:j,y=forward?j:i;
                    if(max(low[x],low[y]-1)>min(high[x],high[y]-1))continue;
                    double v=arc[x*(n+1)+y]-(forward?col[y]:row[x]);
                    if(v>best){second=best;best=v;}else second=max(second,v);
                }
                if(best>-1e15)(forward?row[i]:col[i])=.65*best+.35*max(second,best-15.);
            }
        }
        for(int i=0;i<=n;i++)for(int j=0;j<n;j++)
            arc[i*(n+1)+j]-=row[i]+col[j];
        for(int i=0;i<n;i++)arc[i*(n+1)+n]=-row[i];
    }
    void record(int path){
        vector<unsigned char> used(n);vector<int> seq;
        for(int h=path;h>=0;h=trace[h].prev){
            int j=trace[h].id;seq.push_back(a[j]);used[j]=1;
        }
        reverse(seq.begin(),seq.end());
        for(int j=0;j<n;j++)if(!used[j])seq.push_back(a[j]);
        if(backward)reverse(seq.begin(),seq.end());
        consider(seq);
    }
    void run(double until){
        vector<State> beam{{0,0,0,0,0,n,-1}},pool;
        vector<int> byLast(n);
        pool.reserve(width*w);trace.reserve(n*width);
        for(int k=0;k<n;k++){
            if(elapsed()>=until-.001)return;
            pool.clear();
            for(auto& cur:beam){
                int p=cur.p;Bits promised=due[k*(n+1)+p]&~cur.mask;
                if(promised&(promised-1))continue;
                long long sumOut=0,sumPin=0;
                for(int j=p;j<min(n,p+w);j++){
                    int h=j-p;Bits bit=Bits(1)<<h;
                    if(cur.mask&bit)continue;
                    long long dc=cur.dc+out[j]*sumPin-pin[j]*sumOut;
                    sumOut+=out[j];sumPin+=pin[j];
                    if((promised && bit!=promised) || low[j]>k || high[j]<k || (needs[p*w+h]&~cur.mask))continue;
                    Bits mask=cur.mask|bit;int shift=__builtin_ctzll(~mask);
                    double score=cur.total+arc[cur.last*(n+1)+j]-rate*(dc-cur.dc);
                    double rank=score-rate*3.*max(0LL,refCost+dc-budget);
                    int q=p+shift;
                    if(q<n)rank-=.10*(k+1-q)*(k+1-q)+max(0,5-(high[q]-k))*.35;
                    if(k+1==n)rank+=arc[j*(n+1)+n];
                    pool.push_back({mask>>shift,score,rank,dc,q,j,cur.trace});
                }
            }
            if(pool.empty())return;
            int keep=min(int(pool.size()),width*5);
            auto better=[](const State& a,const State& b){return a.rank>b.rank;};
            if(keep<(int)pool.size())nth_element(pool.begin(),pool.begin()+keep,pool.end(),better);
            sort(pool.begin(),pool.begin()+keep,better);
            unordered_set<Bits> seen;seen.reserve(2*width);
            fill(byLast.begin(),byLast.end(),0);beam.clear();
            for(int i=0;i<keep && (int)beam.size()<width;i++){
                auto s=pool[i];
                Bits key=(s.mask*0x9e3779b185ebca87ULL)^(uint64_t(s.p)*(n+1)+s.last);
                if(byLast[s.last]>=max(8,width/6) && k+12<n)continue;
                if(!seen.insert(key).second)continue;
                ++byLast[s.last];trace.push_back({s.trace,s.last});s.trace=trace.size()-1;
                beam.push_back(s);
            }
            if(beam.empty())return;
            if(k+1==n){
                for(auto& s:beam)if(refCost+s.dc<=budget)record(s.trace);
            }else if((k+1)%max(6,n/8)==0)for(int b=0;b<min(5,(int)beam.size());b++)record(beam[b].trace);
        }
    }
};
}
void beamConstruct(double until){
    if(cheapRoute.empty()||n<8)return;
    auto first=cheapRoute;
    for(int it=0;elapsed()<until-.015;it++){
        auto ref=it%3==2 && !bestRoute.empty()?bestRoute:first;
        int w=min(n,it%4==0?24:it%4==1?32:it%4==2?17:48);
        int width=n>300?68:110;
        double penalty=it%4==1?1.7:1.;
        rank_beam::Solver beam(ref,w,width,it&1,penalty);beam.run(until);
    }
}
