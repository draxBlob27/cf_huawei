// Cyclically reassign up to eight agents to arbitrary positions. An open chain
// leaves its last agent at its first slot. Only that closing assignment may
// temporarily violate a window or precedence constraint.
namespace cyclic_search {
constexpr int depthLimit=8;
struct Chain {
    array<int,depthLimit> pos{};
    int len=0;
    long long costDelta=0;
    double edgeDelta=0,rank=0;
    uint64_t key=0;
};
struct Scan{
    route_guided::Search &g;
    const vector<int> &a;
    vector<int> left,right;
    vector<vector<int>> targets,sources;
    vector<double> replace;
    vector<uint64_t> salts;
    explicit Scan(route_guided::Search& state):g(state),a(g.cur.a),left(n),right(n),targets(n),sources(n),replace(n*n),salts(n){
        for(auto &x:salts)x=(uint64_t(rng())<<32)|rng();
    }
    void prepare(){
        auto &r=g.cur;
        for(int i=0;i<n;i++){
            int v=a[i],l=lo[v],h=hi[v];
            for(int u:pred[v])l=max(l,r.pos[u]+1);
            for(int u:succ[v])h=min(h,r.pos[u]-1);
            left[i]=l;right[i]=h;
        }
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){
            int v=a[i],l=j?a[j-1]:n,h=j+1<n?a[j+1]:n;
            double length=double(abs(j-i))/n;
            // Rank insertion slots using the exact token change of relocating
            // this job there and the two incident arc opportunities.
            long long o=r.op[j]-r.op[i],p=r.pp[j]-r.pp[i];
            if(j>i){o+=O[a[j]]-O[v];p+=P[a[j]]-P[v];}
            auto cost=o*P[v]-p*O[v];
            double edge=g.weight(l,v)+g.weight(v,h)-g.prevEdge[j]-g.prevEdge[j+1];
            replace[i*n+j]=edge-cost*g.costRate-9*length;
        }
        auto lists=[&](int source,bool rev,vector<int>& out){
            vector<pair<double,int>> cand;
            out.clear();
            for(int t=0;t<n;t++){
                int i=rev?t:source,j=rev?source:t;
                if(i!=j && j>=lo[a[i]] && j<=hi[a[i]])
                    cand.emplace_back(-replace[i*n+j]+((j<left[i]||j>right[i])?28.:0.),t);
            }
            int count=min(16,(int)cand.size());
            partial_sort(cand.begin(),cand.begin()+count,cand.end());
            for(int h=0;h<count;h++)out.push_back(cand[h].second);
        };
        for(int i=0;i<n;i++){lists(i,false,targets[i]);lists(i,true,sources[i]);}
    }
    int job(const Chain &s,int p)const{
        if(p<0||p==n)return n;
        for(int i=0;i<s.len;i++)if(s.pos[i]==p)return a[s.pos[i?i-1:s.len-1]];
        return a[p];
    }
    int slot(const Chain &s,int v)const{
        int p=g.cur.pos[v];
        for(int i=0;i<s.len;i++)if(s.pos[i]==p)return s.pos[(i+1)%s.len];
        return p;
    }
    int violation(const Chain &s)const {
        int total=0;
        for(int t=0;t<s.len;t++){
            int orig=s.pos[t],v=a[orig],p=s.pos[(t+1)%s.len];
            total+=p<lo[v]||p>hi[v];
            if(p>=left[orig] && p<=right[orig]){
                // An edge can still be inverted if both endpoints moved.
                for(int z=0;z<s.len;z++)if(z!=t && g.cur.pos[a[s.pos[z]]]<orig && s.pos[(z+1)%s.len]>p)
                    total+=construction::instance().reaches[a[s.pos[z]]][v];
            }else{
                for(int u:pred[v])total+=slot(s,u)>=p;
                for(int u:succ[v])total+=slot(s,u)<=p;
            }
        }
        return total;
    }
    Chain extend(const Chain& s,int target)const{
        Chain next=s;
        int start=s.pos[0],l=min(start,target),r=max(start,target);
        int x=job(s,l),y=job(s,r);
        long long o=g.cur.op[r]-g.cur.op[l+1],p=g.cur.pp[r]-g.cur.pp[l+1];
        for(int t=0;t<s.len;t++)if(s.pos[t]>l && s.pos[t]<r){
            int v=a[s.pos[t]],u=a[s.pos[t?t-1:s.len-1]];
            o+=O[u]-O[v];p+=P[u]-P[v];
        }
        next.costDelta+=1LL*O[y]*P[x]-1LL*O[x]*P[y]+(O[y]-O[x])*p+(P[x]-P[y])*o;
        int before=job(s,l-1),after=job(s,r+1);
        next.edgeDelta+=g.weight(before,y)-g.weight(before,x)+g.weight(x,after)-g.weight(y,after);
        if(r==l+1)next.edgeDelta+=g.weight(y,x)-g.weight(x,y);
        else{
            int lh=job(s,l+1),rl=job(s,r-1);
            next.edgeDelta+=g.weight(y,lh)-g.weight(x,lh)+g.weight(rl,x)-g.weight(rl,y);
        }
        next.pos[next.len++]=target;
        next.key^=salts[target];
        return next;
    }
    bool search(int start,double until){
        Chain init;init.pos[0]=start;init.len=1;init.key=salts[start];
        vector<Chain> beam{init},next;
        Chain best;
        double bestDelta=0;
        vector<int> seen(n,-1);int step=0;
        double rate=g.costRate*(g.cur.cost>budget?50.:1.);
        for(int h=2;h<=depthLimit && !beam.empty() && elapsed()<until;h++){
            next.clear();
            for(const auto& s:beam){
                int hole=s.pos[s.len-1];
                ++step;
                for(int t=0;t<s.len;t++)seen[s.pos[t]]=step;
                auto visit=[&](int j){
                    if(seen[j]==step)return;
                    seen[j]=step;
                    if(j<lo[a[hole]] || j>hi[a[hole]])return;
                    auto c=extend(s,j);
                    double delta=c.edgeDelta-rate*c.costDelta;
                    int faults=violation(c);
                    if(!faults && delta>bestDelta+1e-7 && (g.cur.cost>budget||c.costDelta<=budget-g.cur.cost)){
                        bestDelta=delta;best=c;
                    }
                    if(h<depthLimit){
                        c.rank=delta-12.*min(10,faults)+(g.pick(1000)*.004);
                        if(g.cur.cost<=budget)c.rank-=max(0LL,g.cur.cost+c.costDelta-budget)*rate*8.;
                        next.push_back(c);
                    }
                };
                for(int j:targets[hole])visit(j);
                for(int j:sources[start])visit(j);
                for(int z=0;z<5;z++)visit(g.pick(n));
            }
            if(next.empty())break;
            int width=4+(n<100?4:0),cap=min(int(next.size()),width*3);
            partial_sort(next.begin(),next.begin()+cap,next.end(),[](auto& x,auto& y){return x.rank>y.rank;});
            beam.clear();
            for(int i=0;i<cap && int(beam.size())<width;i++){
                bool dup=false;
                for(auto& b:beam)if(b.key==next[i].key && b.pos[h-1]==next[i].pos[h-1]){dup=true;break;}
                if(!dup)beam.push_back(next[i]);
            }
        }
        if(best.len==0)return false;
        auto order=a;
        for(int t=0;t<best.len;t++)order[best.pos[(t+1)%best.len]]=a[best.pos[t]];
        auto e=evaluate(order);
        if(!e.structural || (g.cur.cost<=budget && e.cost>budget))return false;
        g.cur=route_search::Route(order);g.rebuild();consider(order);
        return true;
    }
};
}
void cyclicSearch(vector<int> order,double until){
    if(order.empty()||n<4||elapsed()>=until)return;
    route_guided::Search g(order);cyclic_search::Scan scan(g);
    while(elapsed()<until-.008){
        scan.prepare();
        vector<pair<double,int>> priorities;
        for(int i=0;i<n;i++){
            double gap=(i?g.regret(i):0)+(i+1<n?g.regret(i+1):0);
            priorities.emplace_back(-gap-.08*g.pick(650),i);
        }
        sort(priorities.begin(),priorities.end());
        int hits=0;
        for(auto [priority,i]:priorities){
            if(elapsed()>=until-.002)break;
            if(scan.search(i,until)){hits++;break;}
        }
        if(!hits)g.penalize(max(2,n/30));
    }
}
