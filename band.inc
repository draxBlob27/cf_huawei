namespace band_route {
struct Blocks {
    vector<vector<int>> jobs, parent;
    vector<int> begin,end,out,price,low,high,sz,prefixLen;
    vector<long long> prefixOut;
    vector<vector<double>> edge;
    int b;
    Blocks(const vector<int>& a,int mean,double gain) {
        auto merit=[&](int s){
            if(s==n)return -1e6;
            return S[a[s-1]][a[s]]/gain-.002*R[a[s-1]][a[s]];
        };
        for(int i=0;i<n;){
            int reach=min(n-i,2*mean-1);
            int cut=i+1+rng()%reach;
            if(mean>1 && rng()%4!=0){
                int alt=i+1+rng()%reach;
                if(merit(alt)<merit(cut))cut=alt;
            }
            jobs.emplace_back(a.begin()+i,a.begin()+cut);
            i=cut;
        }
        b=int(jobs.size());
        vector<int> blockOf(n);
        for(int i=0;i<b;i++) for(int u:jobs[i]) blockOf[u]=i;
        prefixLen.assign(b+1,0);prefixOut.assign(b+1,0);
        for(int i=0;i<b;i++){
            const auto& j=jobs[i];
            begin.push_back(j.front());end.push_back(j.back());
            sz.push_back(int(j.size()));
            int l=0,h=n,x=0,p=0;
            vector<int> from;
            for(int t=0;t<int(j.size());t++){
                int u=j[t];
                l=max(l,lo[u]-t);h=min(h,hi[u]-t);
                x+=O[u];p+=P[u];
                for(int v:pred[u]) if(blockOf[v]!=i) from.push_back(blockOf[v]);
            }
            sort(from.begin(),from.end());from.erase(unique(from.begin(),from.end()),from.end());
            parent.push_back(move(from));low.push_back(l);high.push_back(h);
            out.push_back(x);price.push_back(p);
            prefixLen[i+1]=prefixLen[i]+sz[i];prefixOut[i+1]=prefixOut[i]+x;
        }
        edge.assign(b,vector<double>(b));
        for(int i=0;i<b;i++)for(int j=0;j<b;j++)
            edge[i][j]=S[end[i]][begin[j]]/gain-.002*R[end[i]][begin[j]];
    }
};
struct Pattern {
    int w,width,states;
    vector<int> masks,rank;
    vector<vector<pair<int,int>>> options;
    vector<vector<int>> lasts;
    explicit Pattern(int w):w(w),width(2*w+1),rank(1<<(2*w),-1){
        for(int m=0;m<int(rank.size());m++)if(__builtin_popcount((unsigned)m)==w){
            rank[m]=int(masks.size());masks.push_back(m);
        }
        states=int(masks.size());options.resize(states);lasts.resize(states);
        for(int i=0;i<states;i++){
            int mask=masks[i];
            for(int d=0;d<width;d++){
                if(d==0 || ((mask>>(d-1))&1))lasts[i].push_back(d);
                if((mask>>d)&1)continue;
                if(d && !(mask&1))continue;
                options[i].push_back({d,rank[(mask|(1<<d))>>1]});
            }
        }
    }
};

// A state records which blocks near the moving frontier have been placed.
// Prefix length and tokens are determined by this set even for unequal blocks.
vector<int> optimize(const Blocks& data,int w,double lambda,double until){
    static vector<unique_ptr<Pattern>> cached(8);
    if(!cached[w])cached[w]=make_unique<Pattern>(w);
    auto& pat=*cached[w];
    int b=data.b,W=pat.width,N=pat.states;
    int rowSize=N*W;
    vector<double> old(rowSize,-1e90),next(rowSize,-1e90);
    vector<signed char> trace(size_t(b+1)*rowSize,-1);
    int start=pat.rank[(1<<w)-1];
    old[start*W+w]=0;
    vector<int> active(1,start),pending,seen(N,-1);
    vector<int> req(W), lengths(W),outputs(W);
    double unit=lambda/budget;
    for(int k=0;k<b;k++){
        if((k&3)==0 && elapsed()>until)return {};
        int base=k-w;
        for(int j=0;j<W;j++){
            int u=base+j, mask=0;
            if(u<0 || u>=b){lengths[j]=outputs[j]=0;req[j]=0;continue;}
            lengths[j]=data.sz[u];outputs[j]=data.out[u];
            for(auto it=data.parent[u].rbegin();it!=data.parent[u].rend() && *it>=base;++it)
                mask|=1<<(*it-base);
            req[j]=mask;
        }
        for(int state:active) {
            auto* values=old.data()+state*W;
            int mask=pat.masks[state],position=data.prefixLen[max(0,base)];
            long long tokens=data.prefixOut[max(0,base)];
            for(int bits=mask;bits;bits&=bits-1) {
                int j=__builtin_ctz((unsigned)bits);
                position+=lengths[j];tokens+=outputs[j];
            }
            for(auto [j,other]:pat.options[state]){
                int u=base+j;
                if(u<0 || u>=b || (req[j]&~mask) || position<data.low[u] || position>data.high[u])continue;
                int parent=-1;
                double top=-1e90;
                for(int d:pat.lasts[state]){
                    if(values[d]<-1e85)continue;
                    int prev=base+d-1;
                    double val=values[d]+(k?data.edge[prev][u]:0.);
                    if(val>top){top=val;parent=d;}
                }
                if(parent<0)continue;
                if(seen[other]!=k) {
                    seen[other]=k;pending.push_back(other);
                    fill_n(next.data()+other*W,W,-1e90);
                }
                int cell=other*W+j;
                // (other,j) uniquely determines the source mask.
                next[cell]=top-unit*(tokens*data.price[u]);
                trace[size_t(k+1)*rowSize+cell]=static_cast<signed char>(parent);
            }
        }
        if(pending.empty())return {};
        swap(old,next);swap(active,pending);pending.clear();
    }
    int state=-1,last=-1;double top=-1e90;
    for(int i:active)for(int d:pat.lasts[i])if(old[i*W+d]>top){state=i;last=d;top=old[i*W+d];}
    if(state<0)return {};
    vector<int> blockOrder(b);
    for(int k=b;k>0;k--){
        blockOrder[k-1]=k-1-w+last;
        int previous=trace[size_t(k)*rowSize+state*W+last];
        state=pat.rank[((pat.masks[state]<<1)|1)^(1<<last)];
        last=previous;
    }
    vector<int> result;result.reserve(n);
    for(int c:blockOrder)result.insert(result.end(),data.jobs[c].begin(),data.jobs[c].end());
    return result;
}
}
void bandSearch(vector<int> route,double until){
    using namespace band_route;
    if(n<4 || int(route.size())!=n || elapsed()>=until)return;
    auto current=evaluate(route);
    if(!current.structural)return;
    static unsigned round=0;
    for(int it=0;elapsed()<until;it++){
        unsigned r=round++;
        static constexpr int span[]={1,2,4,1,3,6,1,2,5};
        double gain=max(1.,Qsum+current.gain);
        Blocks b(route,span[r%9],gain);
        if(b.b<2)continue;
        int w=min(6,max(2,b.b/3));
        if(until-elapsed()<.11 || b.b>320)w=min(w,5);
        if(until-elapsed()<.025)w=min(w,4);
        double lambda=current.cost>budget?(it%4?16.:1000.):1.;
        for(int retry=0;retry<3 && elapsed()<until;retry++){
            auto candidate=optimize(b,w,lambda,until);
            if(candidate.empty())break;
            auto v=evaluate(candidate);
            if(!v.structural)break;
            if((v.cost<=budget && (current.cost>budget || v.objective>current.objective+1e-14))
               || (current.cost>budget && v.cost<current.cost)){
                route.swap(candidate);current=v;consider(route);break;
            }
            if(v.cost<=budget)break;
            lambda*=4;
        }
    }
}
