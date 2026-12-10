// Optimize a whole row of small path problems jointly. All possible outgoing
// endpoints of one group remain available to the next. Every block keeps its
// internal order and the subset fixes both its position and its token prefix.
namespace chunk_path {
struct Block{int l,r,head,tail,low,high,requiresMask=0;long long out=0,pin=0;};
struct Group{
    vector<Block> b;
    vector<signed char> parent;
    int start=0;
};
struct Search{
    route_guided::Search g;
    vector<Group> groups;
    vector<int> cluster,inside;
    explicit Search(const vector<int>& a):g(a),cluster(n),inside(n){}
    void split(int pass){
        groups.clear();
        int h=7+g.pick(3),grain=pass%5==0?1:1+g.pick(5);
        int i=0;
        while(i<n){
            int size=groups.empty()?3+g.pick(h-2):h;
            Group group;group.start=i;
            for(int j=0;j<size && i<n;j++){
                int l=i,reach=min(n,i+2*grain-1);
                int r=i+1+g.pick(reach-i);
                if(grain>1)for(int z=0;z<2;z++){
                    int p=i+1+g.pick(reach-i);
                    if(p==n || (r<n && g.regret(p)>g.regret(r)))r=p;
                }
                Block block{l,r,g.a[l],g.a[r-1],0,n,0,g.cur.op[r]-g.cur.op[l],g.cur.pp[r]-g.cur.pp[l]};
                for(int k=l;k<r;k++){
                    int v=g.a[k];cluster[v]=groups.size();inside[v]=j;
                    block.low=max(block.low,lo[v]-(k-l));block.high=min(block.high,hi[v]-(k-l));
                }
                group.b.push_back(block);i=r;
            }
            groups.push_back(move(group));
        }
        for(int c=0;c<(int)groups.size();c++)for(int j=0;j<(int)groups[c].b.size();j++){
            auto& block=groups[c].b[j];
            for(int k=block.l;k<block.r;k++)for(int u:pred[g.a[k]])
                if(cluster[u]==c && inside[u]!=j)block.requiresMask|=1<<inside[u];
        }
    }
    vector<int> solve(double rate,double until){
        double prior[12]={0};int tails[12]={n},count=1;
        vector<float> table;
        for(auto& group:groups){
            if(elapsed()>=until)return {};
            int h=group.b.size(),M=1<<h;
            table.assign(M*h,-1e30f);
            group.parent.resize(M*h);
            int len[1024]{};long long outputs[1024]{};
            double arcs[12][12]{};
            for(int j=0;j<h;j++)for(int k=0;k<h;k++)arcs[j][k]=g.weight(group.b[j].tail,group.b[k].head);
            for(int mask=0;mask<M-1;mask++){
                if(mask){
                    int j=__builtin_ctz(unsigned(mask));
                    len[mask]=len[mask&(mask-1)]+group.b[j].r-group.b[j].l;
                    outputs[mask]=outputs[mask&(mask-1)]+group.b[j].out;
                }
                int at=group.start+len[mask];
                int endings[12],used=0;
                for(int left=mask;left;left&=left-1){
                    int j=__builtin_ctz(unsigned(left));if(table[mask*h+j]>-1e25f)endings[used++]=j;
                }
                if(mask && !used)continue;
                for(int left=(M-1)^mask;left;left&=left-1){
                    int k=__builtin_ctz(unsigned(left));const auto& b=group.b[k];
                    if((b.requiresMask&~mask)||at<b.low || at>b.high)continue;
                    int from=0;double top=-1e30;
                    if(!mask){
                        for(int j=0;j<count;j++){double v=prior[j]+g.weight(tails[j],b.head);if(v>top){top=v;from=j;}}
                    }else for(int z=0;z<used;z++){
                        int j=endings[z];double v=table[mask*h+j]+arcs[j][k];if(v>top){top=v;from=j;}
                    }
                    long long dc=(outputs[mask]+g.cur.op[group.start]-g.cur.op[b.l])*b.pin;
                    int dest=(mask|1<<k)*h+k;table[dest]=top-dc*rate;group.parent[dest]=from;
                }
            }
            count=h;
            for(int j=0;j<h;j++){tails[j]=group.b[j].tail;prior[j]=table[(M-1)*h+j];}
        }
        int last=max_element(prior,prior+count)-prior;
        if(prior[last]<-1e25f)return {};
        vector<int> result(n);int write=n;
        for(int c=groups.size();c-->0;){
            const auto& group=groups[c];int h=group.b.size(),mask=(1<<h)-1;
            while(mask){
                const auto& b=group.b[last];
                write-=b.r-b.l;copy(g.a+b.l,g.a+b.r,result.begin()+write);
                int from=group.parent[mask*h+last];mask^=1<<last;last=from;
            }
        }
        return result;
    }
};
}
void chunkPath(vector<int> route,double until){
    if(n<6 || route.empty() || elapsed()>=until-.007 || evaluate(route).cost>budget)return;
    chunk_path::Search search(route);auto& g=search.g;int noChange=0;
    for(int r=0;elapsed()<until-.007;r++){
        search.split(r);
        double rate=g.costRate;
        for(int t=0;t<3;t++){
            auto next=search.solve(rate,until);if(next.empty())break;
            auto ev=evaluate(next);if(!ev.structural)break;
            if(ev.cost<=budget){
                consider(next);
                if(next!=g.cur.a){g.cur=route_search::Route(next);g.rebuild();noChange=0;}
                else ++noChange;
                break;
            }
            rate*=t?2.5:1.4;
        }
        if(noChange>=3){g.penalize(max(2,n/27));noChange=0;}
        if(r%50==49){g.cur=route_search::Route(bestRoute);g.rebuild();}
    }
}
