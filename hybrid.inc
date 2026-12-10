// Candidate arcs admit both a feasible relative order and overlapping position
// windows. Incoming candidates cover agents whose best predecessors otherwise
// favor several alternative successors.
namespace hybrid_search {
struct ArcSet {
    vector<vector<unsigned char>> allowed;
    ArcSet():allowed(n,vector<unsigned char>(n)){
        const auto &d=construction::instance();
        for(int u=0;u<n;u++)for(int v=0;v<n;v++){
            if(u==v||d.reaches[v][u]||max(d.earliest[u],d.earliest[v]-1)>min(d.latest[u],d.latest[v]-1))continue;
            allowed[u][v]=1;
            if(d.reaches[u][v])for(int t:succ[u])if(d.reaches[t][v]){allowed[u][v]=0;break;}
        }
    }
};
struct Lists {
    vector<vector<int>> out,in;
    vector<int> used;
    int stamp=0;
    Lists():out(n),in(n),used(n){}
    void refresh(const route_guided::Search &g){
        static const ArcSet valid;
        vector<pair<double,int>> absolute,near,replace;
        absolute.reserve(n);near.reserve(n);replace.reserve(n);
        for(int rev=0;rev<2;rev++){
            auto &list=rev?in:out;
            for(int u=0;u<n;u++){
                list[u].clear();absolute.clear();near.clear();replace.clear();++stamp;
                for(int v=0;v<n;v++){
                    int x=rev?v:u,y=rev?u:v;
                    if(!valid.allowed[x][y])continue;
                    double w=g.weight(x,y);
#ifdef WITH_PRICED
                    if(priced::edge(x,y)>=priced::impossible)continue;
                    w-=.85*priced::edge(x,y);
#endif
                    double adj=rev?g.rowMax[v]:g.colMax[v];
                    int ip=g.cur.pos[x],jp=g.cur.pos[y];
                    double gap=double(abs(jp-ip-1))/n;
                    double red=w-.63*adj;
                    absolute.emplace_back(-red,v);
                    near.emplace_back(-red+90*gap,v);
                    replace.emplace_back(-w+.25*adj+.48*(rev?g.prevEdge[ip+1]:g.prevEdge[jp])+20*gap,v);
                }
                auto add=[&](auto &pool,int count){
                    count=min(count,(int)pool.size());partial_sort(pool.begin(),pool.begin()+count,pool.end());
                    for(int i=0;i<count;i++){int v=pool[i].second;if(used[v]!=stamp){used[v]=stamp;list[u].push_back(v);}}
                };
                add(absolute,8);add(near,10);add(replace,10);add(absolute,16);
            }
        }
    }
};
}
void hybridSearch(vector<int> route,double until){
    if(route.empty() || n<4 || elapsed()>=until)return;
    route_guided::Search g(route);
    hybrid_search::Lists list;
    pair_search::Search pairer(g);
    systematic::Scan scan;
    auto best=evaluate(route);
    double lastChange=elapsed(),lastRefresh=-1;
    int round=0, since=0;
    auto keep=[&](){
        long long cost=g.cur.cost;
        double score=log(max(g.cur.gain,1e-200))-.002*g.cur.risk-double(cost)/budget;
        if(best.cost>budget?cost<best.cost:cost<=budget && score>best.objective+1e-10){
            auto e=evaluate(g.cur.a);
            if(e.structural){best=e;route=g.cur.a;consider(route);since=0;lastChange=elapsed();}
        }
    };
    double initialStrength=g.strength;
    while(elapsed()<until-.004){
        if(lastRefresh<0 || (round%8==0 && elapsed()>lastRefresh+.12)){
            list.refresh(g);lastRefresh=elapsed();
        }
        int changes=0;
        if(round%4==0 && elapsed()<until-.012){changes+=scan.pass(g,until);pairer.refresh();keep();}
        shuffle(g.permutation.begin(),g.permutation.end(),rng);
        for(int x:g.permutation){
            if(elapsed()>=until-.002)break;
            route_guided::Move m;
            pair_search::PairMove p;
            bool rev=bool((round+x)&1);
            const auto &choices=rev?list.in[x]:list.out[x];
            int cnt=choices.size();
            for(int j=0;j<min(18,cnt)+2;j++){
                int y=j<min(10,cnt)?choices[j]:(j<min(18,cnt)?choices[g.pick(cnt)]:g.a[clamp(g.cur.pos[x]+g.pick(29)-14,0,n-1)]);
                int u=rev?y:x,v=rev?x:y;
                int a=g.cur.pos[u],b=g.cur.pos[v];
                if(a+1==b||u==v)continue;
                if(round%3!=1 || j<5)g.anchored(u,v,m);
                if(round%3!=0){
                    p.delta=max(p.delta,m.delta);
                    pairer.tryMove(a,1,b,1,p);
                    int h=1+g.pick(3),k=1+g.pick(3);
                    if(h+k>2)pairer.tryMove(a-h+1,h,b,k,p);
                }
            }
            if(m.delta<=0 && p.an==0)continue;
            if(p.an && p.delta>m.delta+1e-8)pairer.apply(p);
            else if(m.delta>0){g.apply(m);pairer.refresh();}else continue;
            ++changes;keep();
        }
        if(elapsed()<until-.015 && changes<3 && n<230 && round%4==1){
            route_guided::Move mv;g.reversals(mv);g.bridges(mv);
            if(mv.delta>0){g.apply(mv);pairer.refresh();keep();++changes;}
        }
        ++since;++round;
        if(changes<=max(2,n/45)){
            g.penalize(max(2,n/36));
            if(since%8==0)g.strength=clamp(initialStrength*(.55+g.pick(100)*.014),1.,33.);
        }
        double quiet=elapsed()-lastChange;
        if(quiet>.30 && since>=18+int(n/20)){
            g.cur=route_search::Route(route);
            if(round%2==0) {
                for(size_t i=0;i<g.penalty.size();i++){
                    g.penalty[i]/=2;g.W[i]=g.original[i]-g.strength*g.penalty[i];
                }
            }
            g.rebuild();g.penalize(max(3,n/15));pairer.refresh();since=0;
        }
    }
}
