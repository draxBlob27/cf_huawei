// Keep the backbone order and exactly reinsert a small set of detached blocks
// under a linearization of the objective. Every subset fixes both the token
// prefix and the number of occupied positions.
namespace selected_route {
struct Block {
    int start,end,length,low,high,left,right,requiresMask=0,price=0,output=0;
};
vector<int> reinsert(const vector<int>& a,const vector<pair<int,int>>& ranges,double gain,
                     double penalty,double until){
    int h=ranges.size(),H=h+1,M=1<<h;
    vector<int> type(n,-1),backbone,index(n),req;
    vector<Block> blocks;
    for(auto [l,r]:ranges){
        int id=blocks.size();
        Block b{a[l],a[r-1],r-l,0,n,0,n};
        for(int t=l;t<r;t++){
            int v=a[t];
            type[v]=id;
            b.low=max(b.low,lo[v]-(t-l));b.high=min(b.high,hi[v]-(t-l));
            b.output+=O[v];b.price+=P[v];
        }
        blocks.push_back(b);
    }
    for(int v:a)if(type[v]<0){index[v]=backbone.size();backbone.push_back(v);}
    int N=backbone.size();
    req.assign(N,0);
    for(int t=0;t<n;t++){
        int v=a[t],j=type[v];
        for(int u:pred[v]){
            int i=type[u];if(i==j)continue;
            if(i<0)blocks[j].left=max(blocks[j].left,index[u]+1);
            else if(j<0){
                req[index[v]]|=1<<i;
                blocks[i].right=min(blocks[i].right,index[v]);
            }else blocks[j].requiresMask|=1<<i;
        }
    }
    vector<int> len(M),out(M);
    for(int mask=1;mask<M;mask++){
        int b=__builtin_ctz((unsigned)mask),less=mask&(mask-1);
        len[mask]=len[less]+blocks[b].length;out[mask]=out[less]+blocks[b].output;
    }
    double wc=penalty*gain/budget,risk=.002*gain;
    auto edge=[&](int u,int v){return u<0 || v<0?0.:S[u][v]-risk*R[u][v];};
    double links[10][10]={};
    for(int i=0;i<h;i++)for(int j=0;j<h;j++)links[i][j]=edge(blocks[i].end,blocks[j].start);
    int stride=M*H;
    vector<double> old(stride,-1e100),next(stride,-1e100);
    vector<signed char> parent(size_t(N+1)*stride,-1);
    old[h]=0;
    long long backboneOut=0;
    for(int t=0;t<=N;t++){
        if((t&3)==0 && elapsed()>=until)return {};
        int last=t?backbone[t-1]:-1,v=t<N?backbone[t]:-1;
        for(int i=0;i<h;i++){
            links[h][i]=edge(last,blocks[i].start);
            links[i][h]=edge(blocks[i].end,v);
        }
        links[h][h]=edge(last,v);
        fill(next.begin(),next.end(),-1e100);
        for(int mask=0;mask<M;mask++){
            auto src=old.data()+mask*H;
            double tokens=wc*(backboneOut+out[mask]);
            int pos=t+len[mask];
            auto bestLink=[&](int to,int& from){
                double top=src[h]+links[h][to];from=h;
                for(int left=mask;left;left&=left-1){
                    int j=__builtin_ctz((unsigned)left);
                    double z=src[j]+links[j][to];
                    if(z>top){top=z;from=j;}
                }
                return top;
            };
            if(t<N && pos>=lo[v] && pos<=hi[v] && !(req[t]&~mask)){
                int from;double z=bestLink(h,from);
                if(z>-1e80){
                    next[mask*H+h]=z-tokens*P[v];
                    parent[size_t(t+1)*stride+mask*H+h]=static_cast<signed char>(from);
                }
            }
            for(int avail=(M-1)^mask;avail;avail&=avail-1){
                int j=__builtin_ctz((unsigned)avail);
                const auto& b=blocks[j];
                if(t<b.left || t>b.right || (b.requiresMask&~mask) || pos<b.low || pos>b.high)continue;
                int from;double z=bestLink(j,from);
                if(z<-1e80)continue;
                int at=(mask|(1<<j))*H+j;
                old[at]=z-tokens*b.price;
                parent[size_t(t)*stride+at]=static_cast<signed char>(from);
            }
        }
        if(t==N)break;
        old.swap(next);backboneOut+=O[v];
    }
    int t=N,mask=M-1,j=0;
    while(j<h && old[mask*H+j]<-1e80)++j;
    for(int i=j+1;i<=h;i++)if(old[mask*H+i]>old[mask*H+j])j=i;
    if(old[mask*H+j]<-1e80)return {};
    vector<int> result;result.reserve(n);
    while(t || mask){
        int before=parent[size_t(t)*stride+mask*H+j];
        if(j==h){result.push_back(backbone[--t]);}
        else{int l=ranges[j].first,r=ranges[j].second;while(r>l)result.push_back(a[--r]);mask^=1<<j;}
        j=before;
    }
    reverse(result.begin(),result.end());return result;
}

struct Defects {
    vector<double> loss,edges;
    vector<int> desired;
    vector<vector<pair<double,int>>> moves;
    vector<vector<double>> weight;
    Defects(const vector<int>& a,double gain,double penalty):loss(n),edges(n),desired(n){
        vector<long long> oo(n+1),pp(n+1);
        double wc=penalty*gain/budget;
        for(int i=0;i<n;i++){oo[i+1]=oo[i]+O[a[i]];pp[i+1]=pp[i]+P[a[i]];}
        for(int i=0;i<n;i++){
            int u=a[i];long long best=0;
            desired[i]=i;
            int step=max(1,(hi[u]-lo[u])/42);
            for(int k=lo[u];k<=hi[u];k+=step){
                long long dc=k<i?1LL*O[u]*(pp[i]-pp[k])-1LL*P[u]*(oo[i]-oo[k]):
                    1LL*P[u]*(oo[k+1]-oo[i+1])-1LL*O[u]*(pp[k+1]-pp[i+1]);
                if(-dc>best){best=-dc;desired[i]=k;}
            }
            loss[i]=wc*best;
            if(i+1<n)edges[i]=S[u][a[i+1]]-.002*gain*R[u][a[i+1]];
        }
        moves.resize(n);weight.assign(n,vector<double>(n,-1e12));
        vector<int> at(n);for(int i=0;i<n;i++)at[a[i]]=i;
        auto edge=[&](int u,int v){return u<0 || v<0?0.:S[u][v]-.002*gain*R[u][v];};
        for(int i=0;i<n;i++){
            int u=a[i],left=lo[u],right=hi[u];
            for(int v:pred[u])left=max(left,at[v]);
            for(int v:succ[u])right=min(right,at[v]);
            for(int j=left;j<=right;j++)if(abs(i-j)>1){
                int x=j?a[j-1]:-1,y=j+1<n?a[j+1]:-1,v=a[j];
                // Centering the cost gradient by a position potential keeps
                // cycle gains unchanged and avoids favoring a path endpoint.
                double dc=(oo[j]-oo[i])*(P[u]-double(pp[n])/n)
                         -(pp[j]-pp[i])*(O[u]-double(oo[n])/n);
                double z=edge(x,u)+edge(u,y)-edge(x,v)-edge(v,y)-wc*dc;
                weight[i][j]=z;moves[i].push_back({z,j});
            }
            int keep=min(10,int(moves[i].size()));
            partial_sort(moves[i].begin(),moves[i].begin()+keep,moves[i].end(),greater<pair<double,int>>());
            moves[i].resize(keep);
        }
    }
    vector<int> cycle(int h) const {
        vector<int> best;double overall=-1e90;
        for(int rep=0;rep<35;rep++){
            int start=rng()%n,last=start;
            int chain[9]={start};double total=0;
            for(int depth=1;depth<h;depth++){
                int next=-1;double high=-1e90;
                for(auto [z,v]:moves[last]){
                    if(find(chain,chain+depth,v)!=chain+depth)continue;
                    double score=z+double(rng()%1000)*.018;
                    if(score>high){high=score;next=v;}
                }
                if(next<0)break;
                total+=weight[last][next];chain[depth]=next;last=next;
                if(depth<2 || weight[last][start]<-1e10)continue;
                double merit=(total+weight[last][start])/(2.+.2*depth)+double(rng()%1000)*.01;
                if(merit>overall){overall=merit;best.assign(chain,chain+depth+1);}
            }
        }
        return best;
    }
};
}

void selectedDP(vector<int> route,double until){
    using namespace selected_route;
    if(int(route.size())!=n || n<4 || elapsed()>=until)return;
    auto cur=evaluate(route);if(!cur.structural)return;
    double gain=max(1.,Qsum+cur.gain),penalty=cur.cost>budget?24.:1.;
    Defects defect(route,gain,penalty);
    static unsigned tick=0;
    vector<int> marked(n);int stamp=0;
    for(;elapsed()<until;++tick){
        ++stamp;
        int mode=tick%6,h=min(n-1,4+int(rng()%4));
        if(until-elapsed()<.035)h=min(h,5);
        vector<pair<int,int>> ranges;
        int forced=-1;
        if((tick&1)==0){
            auto cycle=defect.cycle(h);
            for(int i:cycle){marked[i]=stamp;ranges.push_back({i,i+1});}
        }
        for(int b=int(ranges.size());b<h;b++){
            int i=-1;double high=-1e100;
            for(int q=0;q<12;q++){
                int k=rng()%n;if(q==0 && forced>=0)k=forced;
                if(marked[k]==stamp)continue;
                double z=0;
                if(mode==0 || mode==3 || mode==5)z+=defect.loss[k];
                if(mode!=0)z-=.5*((k?defect.edges[k-1]:0)+(k+1<n?defect.edges[k]:0));
                if(mode==4)z=0;
                z+=double(rng()%1000)*.014;
                if(k==forced)z+=1e5;
                if(z>high){high=z;i=k;}
            }
            if(i<0)break;
            int l=i,r=i+1;
            if((mode==3 || mode==5) && rng()%3!=0){
                int extent=1+rng()%3;
                while(extent--){
                    double left=l && marked[l-1]!=stamp?defect.edges[l-1]:-1e10;
                    double right=r<n && marked[r]!=stamp?defect.edges[r-1]:-1e10;
                    if(max(left,right)<-1e9)break;
                    if(left>right)--l;else++r;
                }
            }
            ranges.push_back({l,r});for(int k=l;k<r;k++)marked[k]=stamp;
            forced=-1;
            if((mode==0 || mode==5) && b%2==0 && defect.desired[i]!=i)
                forced=defect.desired[i];
            if(mode==2 && b%2==0) {
                double best=-1e100;
                for(int q=0;q<24;q++){
                    int k=rng()%n;if(marked[k]==stamp)continue;
                    double z=S[route[i]][route[k]]-.002*gain*R[route[i]][route[k]];
                    if(z>best){best=z;forced=k;}
                }
            }
        }
        if(ranges.empty())return;
        auto next=reinsert(route,ranges,gain,penalty,until);
        if(next.empty())continue;
        auto val=evaluate(next);
        if((cur.cost>budget && val.structural && val.cost<cur.cost) ||
           (val.structural && val.cost<=budget && val.objective>cur.objective+1e-13)){
            route.swap(next);cur=val;consider(route);
            gain=max(1.,Qsum+cur.gain);penalty=cur.cost>budget?24.:1.;
            defect=Defects(route,gain,penalty);
        }else if(cur.cost<=budget)penalty=val.cost>budget?min(16.,penalty*2):1.;
    }
}
