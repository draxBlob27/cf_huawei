// Price joint insertions from the receiving gap. A job that forms a strong
// left boundary can meet one with a strong right boundary even when the
// internal arc is outside both jobs' nearest-neighbor lists.
bool matchAtGap(route_guided::Search& g,pair_search::Search& pairs,double until,int step){
    const auto& cur=g.cur;const auto* a=g.a;
    if(cur.cost>budget || elapsed()>=until-.002)return false;
    vector<double> removal(n);
    vector<int> low(n),high(n);
    for(int i=0;i<n;i++){
        int u=a[i];removal[i]=g.weight(a[i-1],a[i+1])-g.prevEdge[i]-g.prevEdge[i+1];
        low[i]=lo[u]-2;high[i]=hi[u]+2;
        for(int v:pred[u])low[i]=max(low[i],cur.pos[v]-1);
        for(int v:succ[u])high[i]=min(high[i],cur.pos[v]+2);
    }
    struct Candidate{int i,j;double score;};
    vector<Candidate> pool;
    vector<pair<double,int>> left,right;left.reserve(n);right.reserve(n);
    for(int p=0;p<=n;p++){
        left.clear();right.clear();
        for(int i=0;i<n;i++)if(p>=low[i] && p<=high[i] && i!=p && i+1!=p){
            int u=a[i];
            long long dc=(cur.op[p]-cur.op[i])*P[u]-(cur.pp[p]-cur.pp[i])*O[u];
            double z=removal[i]-dc*g.costRate;
            left.emplace_back(z+g.weight(a[p-1],u),i);
            right.emplace_back(z+g.weight(u,a[p]),i);
        }
        int k=min(int(left.size()),(step%3==0)?14:9);
        partial_sort(left.begin(),left.begin()+k,left.end(),greater<pair<double,int>>());
        partial_sort(right.begin(),right.begin()+k,right.end(),greater<pair<double,int>>());
        Candidate top[4]={{0,0,-1e30},{0,0,-1e30},{0,0,-1e30},{0,0,-1e30}};
        for(int x=0;x<k;x++)for(int y=0;y<k;y++){
            int i=left[x].second,j=right[y].second;if(abs(i-j)<=1)continue;
            int u=a[i],v=a[j];if(priced::edge(u,v)>=priced::impossible)continue;
            long long diff=1LL*O[u]*P[v]-1LL*O[v]*P[u];
            int cross=1+int(i<j)-int(p<=j)-int(i<p);
            double score=left[x].first+right[y].first+g.weight(u,v)-g.prevEdge[p]
                -diff*cross*g.costRate;
            if(score<=top[3].score)continue;
            int z=3;while(z>0 && top[z-1].score<score){top[z]=top[z-1];--z;}
            top[z]={i,j,score};
        }
        for(auto m:top)if(m.score>-1e20)pool.push_back(m);
        if((p&15)==0 && elapsed()>=until-.001)break;
    }
    sort(pool.begin(),pool.end(),[](auto& a,auto& b){return a.score>b.score;});
    vector<unsigned char> tried(n*n);
    pair_search::PairMove move;
    int count=0;
    for(auto v:pool){
        int idx=v.i*n+v.j;if(tried[idx])continue;tried[idx]=1;
        if(count>24 && v.score<move.delta-12.)break;
        pairs.tryMove(v.i,1,v.j,1,move);
        if(step%3 && count<64){
            pairs.tryMove(v.i-1,2,v.j,1,move);
            pairs.tryMove(v.i,1,v.j,2,move);
        }
        if(++count>=max(90,n/2) || ((count&15)==0 && elapsed()>=until))break;
    }
    if(!move.an)return false;
    pairs.apply(move);return true;
}
