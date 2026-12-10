// Reconnect many path fragments at once. A minimum-cost cycle cover prices
// each endpoint and a beam search enforces deadlines, precedence and one path.
namespace multicut {
using Mask=uint64_t;
struct Block {
    int first,last,len,lo,hi;
    long long out=0,price=0;
    Mask needs=0;
};
struct BeamNode {Mask used;int last,position,trace;double spent;};
struct Step {int parent,block;};
struct Choice {Mask used;int block,from;double spent,estimate;};
struct Problem {
    int m,l,r;
    vector<int> cuts;
    vector<Block> b;
    vector<vector<double>> reduced;
    vector<vector<int>> rows,cols;
    vector<vector<array<float,256>>> regret;
    double bound=1e90;
    Problem(const vector<int>& a,vector<int> split,const Evaluation& e,double until)
        :m(split.size()-1),l(split.front()),r(split.back()),cuts(move(split)),b(m),reduced(m+1,vector<double>(m+1)),rows(m+1),cols(m+1),
        regret(m,vector<array<float,256>>((m+7)/8)){
        vector<int> group(n,-1);
        for(int j=0;j<m;j++){
            auto &z=b[j];z={a[cuts[j]],a[cuts[j+1]-1],cuts[j+1]-cuts[j],l,r};
            for(int i=cuts[j];i<cuts[j+1];i++){
                int u=a[i];group[u]=j;z.out+=O[u];z.price+=P[u];
                z.lo=max(z.lo,lo[u]-i+cuts[j]);z.hi=min(z.hi,hi[u]-i+cuts[j]);
            }
        }
        for(int j=0;j<m;j++){
            for(int i=cuts[j];i<cuts[j+1];i++)for(int u:pred[a[i]])if(group[u]>=0&&group[u]!=j)
                b[j].needs|=1ULL<<group[u];
            // Groups are indexed by their order in a valid incumbent.
            for(int i=j-1;i>=0;i--)if(b[j].needs>>i&1)b[j].needs|=b[i].needs;
        }
        double scale=max(1.,Qsum+e.gain),ratio=scale/budget;
        for(int i=0;i<=m;i++){
            int u=i==m?(l==0?-1:a[l-1]):b[i].last;
            for(int j=0;j<=m;j++){
                int v=j==m?(r==n?-1:a[r]):b[j].first;
                double w=u<0||v<0?0.:-S[u][v]+.002*scale*R[u][v];
                if(i==j || (i<m && j<m && ((b[i].needs>>j&1) ||
                    max(b[i].lo,b[j].lo-b[i].len)>min(b[i].hi,b[j].hi-b[i].len))))w=1e7;
                if(i==m && j<m && (b[j].lo>l||b[j].needs))w=1e7;
                if(j==m && i<m && b[i].hi<r-b[i].len)w=1e7;
                reduced[i][j]=w;
            }
        }
        if(assignment_search::cycleCover(reduced,until,true).empty())return;
        for(int i=0;i<=m;i++)for(int j=0;j<=m;j++)reduced[i][j]-=assignment_search::sourcePrice[i]+assignment_search::destPrice[j];
        for(int i=0;i<=m;i++){
            rows[i].resize(m+1);iota(rows[i].begin(),rows[i].end(),0);cols[i]=rows[i];
            sort(rows[i].begin(),rows[i].end(),[&](int u,int v){return reduced[i][u]<reduced[i][v];});
            sort(cols[i].begin(),cols[i].end(),[&](int u,int v){return reduced[u][i]<reduced[v][i];});
        }
        for(int i=0;i<m;i++)for(int z=0;z<(m+7)/8;z++){
            auto& table=regret[i][z];table[0]=0;
            for(int mask=1;mask<256;mask++){
                int bit=__builtin_ctz((unsigned)mask),j=z*8+bit;
                double term=0;
                if(j<m && i!=j && !(b[j].needs>>i&1) && !(b[i].needs>>j&1))
                    term=ratio*max(0LL,b[i].out*b[j].price-b[j].out*b[i].price);
                table[mask]=table[mask&(mask-1)]+term;
            }
        }
        bound=0;Mask pending=(1ULL<<m)-1;
        for(int j=0;j<m;j++){pending^=1ULL<<j;bound+=reduced[j?j-1:m][j]+loss(j,pending);}
        bound+=reduced[m-1][m];
    }
    double loss(int u,Mask rem) const {
        double sum=0;int k=0;
        for(;rem;rem>>=8,++k)sum+=regret[u][k][rem&255];
        return sum;
    }
    vector<int> search(int width,double until) const {
        if(rows[0].empty())return {};
        const Mask full=(1ULL<<m)-1,dummy=1ULL<<m;
        vector<BeamNode> states{{0,m,l,-1,0}};
        vector<Step> steps;
        vector<Choice> candidates;
        for(int level=0;level<m;level++){
            if(elapsed()>=until)return {};
            candidates.clear();
            for(int si=0;si<(int)states.size();si++){
                auto &s=states[si];Mask rem=full^s.used;
                Mask sources=rem|(1ULL<<s.last),dests=rem|dummy;
                double col1[48]{},col2[48]{},rowExtra[48]{},sumRows=0,sumCols=0,rowLast=0,lastExtra=0,colExtra=0;
                int winner[48]{},lastDestination=-1,urgent=-1,firstDue=n+1,secondDue=n+1;
                for(Mask todo=sources;todo;todo&=todo-1){
                    int i=__builtin_ctzll(todo),first=-1,second=-1;
                    for(int j:rows[i])if(dests>>j&1){if(first<0)first=j;else{second=j;break;}}
                    double low=reduced[i][first],inc=second<0?0.:reduced[i][second]-low;
                    sumRows+=low;rowExtra[first]+=inc;
                    if(i==s.last){rowLast=low;lastExtra=inc;lastDestination=first;}
                }
                for(Mask todo=dests;todo;todo&=todo-1){
                    int j=__builtin_ctzll(todo),first=-1,second=-1;
                    if(j<m){int h=b[j].hi;if(h<firstDue){secondDue=firstDue;firstDue=h;urgent=j;}else secondDue=min(secondDue,h);}
                    for(int i:cols[j])if(sources>>i&1){if(first<0)first=i;else{second=i;break;}}
                    col1[j]=reduced[first][j];col2[j]=second<0?0.:reduced[second][j]-col1[j];
                    sumCols+=col1[j];winner[j]=first;if(first==s.last)colExtra+=col2[j];
                }
                for(Mask todo=rem;todo;todo&=todo-1){
                    int j=__builtin_ctzll(todo);
                    if((b[j].needs&rem)||s.position<b[j].lo || s.position>b[j].hi ||
                       (level+1<m && s.position+b[j].len>(j==urgent?secondDue:firstDue)))continue;
                    double paid=s.spent+reduced[s.last][j]+loss(j,rem^(1ULL<<j));
                    double rowBound=sumRows-rowLast+rowExtra[j]-(lastDestination==j?lastExtra:0.);
                    double colBound=sumCols-col1[j]+colExtra-(winner[j]==s.last?col2[j]:0.);
                    double estimate=paid+max(rowBound,colBound);
                    if(estimate>bound+1e-4)continue;
                    candidates.push_back({s.used|(1ULL<<j),j,si,paid,estimate});
                }
            }
            if(candidates.empty())return {};
            auto cmp=[](const Choice&a,const Choice&b){return a.estimate<b.estimate;};
            int keep=min((int)candidates.size(),5*width);
            if(keep<(int)candidates.size())nth_element(candidates.begin(),candidates.begin()+keep,candidates.end(),cmp);
            sort(candidates.begin(),candidates.begin()+keep,cmp);
            unordered_set<Mask> seen;vector<BeamNode> next;
            for(int k=0;k<keep && int(next.size())<width;k++){
                auto &x=candidates[k];if(!seen.insert((x.used<<6)|x.block).second)continue;
                auto &s=states[x.from];
                next.push_back({x.used,x.block,s.position+b[x.block].len,(int)steps.size(),x.spent});
                steps.push_back({s.trace,x.block});
            }
            states.swap(next);
        }
        if(states.empty())return {};
        vector<int> order;
        for(int t=states.front().trace;t>=0;t=steps[t].parent)order.push_back(steps[t].block);
        reverse(order.begin(),order.end());return order;
    }
};
}
void multicutSearch(vector<int> route,double until){
    if(n<8 || route.empty() || elapsed()>=until)return;
    auto best=evaluate(route);
    static unsigned calls=0;
    while(elapsed()<until-.004){
        unsigned it=calls++;
        int m=min(n,14+int(rng()%15));
        int len=min(n,m*(it%4==0?8:1+int(rng()%4)));
        int l=rng()%(n-len+1),r=l+len;
        vector<pair<double,int>> cutList;
        for(int j=l+1;j<r;j++){
            int a=route[j-1],b=route[j];
            double merit=S[a][b]-.002*(Qsum+best.gain)*R[a][b]+(rng()%11000)*.01;
            cutList.emplace_back(merit,j);
        }
        if(m<len)nth_element(cutList.begin(),cutList.begin()+m-1,cutList.end());
        vector<int> cuts{l,r};
        for(int j=0;j<m-1;j++)cuts.push_back(cutList[j].second);sort(cuts.begin(),cuts.end());
        multicut::Problem sub(route,cuts,best,until);
        auto order=sub.search(30+rng()%55,until);
        if(order.empty())continue;
        auto alt=route;int at=l;
        for(int j:order){copy(route.begin()+cuts[j],route.begin()+cuts[j+1],alt.begin()+at);at+=cuts[j+1]-cuts[j];}
        auto e=evaluate(alt);
        if(e.structural && (best.cost>budget?e.cost<best.cost:e.cost<=budget && e.objective>best.objective+1e-12)){
            best=e;route=move(alt);consider(route);
        }
    }
}
