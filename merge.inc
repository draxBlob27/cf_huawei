// Search all feasible ways to interleave three subsequences of consecutive blocks.
// A lattice state fixes the emitted tokens exactly, so cost is additive.
namespace merge_search {
struct Block {
    int head, tail, start, size, earliest, latest;
    long long out=0, price=0;
    array<int,3> need{};
};
struct Cell {
    double value[3]={-1e90,-1e90,-1e90};
    signed char parent[3]={-1,-1,-1};
};
vector<int> mergeOnce(const vector<int>& route, const Evaluation& base, int left,int right,int count,double until) {
    const int len=right-left;
    vector<pair<double,int>> cuts;
    double scale=max(1.,Qsum+base.gain), noise=5.+rng()%150;
    for(int i=left+1;i<right;i++){
        int u=route[i-1],v=route[i];
        cuts.push_back({S[u][v]-.002*scale*R[u][v]+noise*(double(rng())/rng.max()),i});
    }
    count=min(count,len);
    if(count<2)return route;
    nth_element(cuts.begin(),cuts.begin()+count-2,cuts.end());
    vector<int> starts={left,right};
    for(int i=0;i<count-1;i++)starts.push_back(cuts[i].second);
    sort(starts.begin(),starts.end());
    vector<Block> blocks;
    array<vector<int>,3> chains;
    vector<int> chainOf(n,-1),stepOf(n);
    int partition=rng()%3;
    for(int i=0;i<count;i++){
        int start=starts[i],end=starts[i+1];
        int chain=partition==0?i*3/count:(partition==1?i%3:rng()%3);
        int k=chains[chain].size();
        chains[chain].push_back(i);
        Block b{route[start],route[end-1],start,end-start,0,n-1};
        for(int j=start;j<end;j++){
            int u=route[j];
            chainOf[u]=chain;stepOf[u]=k;
            b.earliest=max(b.earliest,lo[u]-(j-start));
            b.latest=min(b.latest,hi[u]-(j-start));
            b.out+=O[u];b.price+=P[u];
        }
        blocks.push_back(b);
    }
    for(auto &b:blocks){
        for(int j=b.start;j<b.start+b.size;j++){
            int u=route[j];
            for(int v:pred[u])if(chainOf[v]>=0 && chainOf[v]!=chainOf[u])
                b.need[chainOf[v]]=max(b.need[chainOf[v]],stepOf[v]+1);
        }
    }
    array<vector<int>,3> plen, pout;
    for(int d=0;d<3;d++){
        plen[d]={0};pout[d]={0};
        for(int id:chains[d]){
            plen[d].push_back(plen[d].back()+blocks[id].size);
            pout[d].push_back(pout[d].back()+blocks[id].out);
        }
    }
    int X=chains[0].size(),Y=chains[1].size(),Z=chains[2].size();
    int stride[3]={(Y+1)*(Z+1),Z+1,1};
    vector<Cell> cells((X+1)*stride[0]);
    const double gainScale=1./scale;
    double costScale=1./budget;
    if(base.cost>budget)costScale*=100.;
    else if(base.cost>budget*.975 && rng()%3==0)costScale*=1.2;
    auto edge=[&](int a,int b){return a<0 || b<0?0.:S[a][b]*gainScale-.002*R[a][b];};
    for(int x=0;x<=X;x++){
        if(elapsed()>=until)return route;
        for(int y=0;y<=Y;y++)for(int z=0;z<=Z;z++){
            int p[3]={x,y,z};
            int idx=x*stride[0]+y*stride[1]+z, at=left+plen[0][x]+plen[1][y]+plen[2][z];
            long long out=pout[0][x]+pout[1][y]+pout[2][z];
            Cell& src=cells[idx];
            for(int d=0;d<3;d++){
                if(p[d]==(int)chains[d].size())continue;
                const auto &b=blocks[chains[d][p[d]]];
                if(at<b.earliest || at>b.latest || x<b.need[0] || y<b.need[1] || z<b.need[2])continue;
                double val=-1e90;int prev=-1;
                if(idx==0)val=edge(left?route[left-1]:-1,b.head);
                else for(int k=0;k<3;k++)if(src.value[k]>-1e89){
                    double trial=src.value[k]+edge(blocks[chains[k][p[k]-1]].tail,b.head);
                    if(trial>val){val=trial;prev=k;}
                }
                // State and chosen last block uniquely determine the predecessor cell.
                Cell& dest=cells[idx+stride[d]];
                dest.value[d]=val-costScale*out*b.price;
                dest.parent[d]=prev;
            }
        }
    }
    int idx=int(cells.size())-1,p[3]={X,Y,Z},d=-1;
    double val=-1e89;
    for(int k=0;k<3;k++)if(p[k]){
        double trial=cells[idx].value[k]+edge(blocks[chains[k].back()].tail,right<n?route[right]:-1);
        if(trial>val){val=trial;d=k;}
    }
    if(d<0)return route;
    vector<int> result=route;
    int end=right;
    while(idx){
        int prev=cells[idx].parent[d]; idx-=stride[d];
        const auto& b=blocks[chains[d][--p[d]]];
        end-=b.size;copy_n(route.begin()+b.start,b.size,result.begin()+end);
        d=prev;
    }
    return result;
}
}
void interleave(vector<int> route,double until){
    auto cur=evaluate(route);
    if(!cur.structural)return;
    for(int it=0;elapsed()<until-.001;it++){
        int len=it%3==0?n:min(n,18+int(rng()%max(1,min(n,150))));
        int left=rng()%(n-len+1);
        auto alt=merge_search::mergeOnce(route,cur,left,left+len,18+rng()%32,until);
        auto v=evaluate(alt);
        if(!v.structural)continue;
        bool better=cur.cost>budget ? v.cost<cur.cost : v.cost<=budget && v.objective>cur.objective+1e-12;
        if(better){route=move(alt);cur=v;consider(route);}
    }
}
