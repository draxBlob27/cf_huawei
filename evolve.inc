namespace population_search {
int tournament() {
    int a=rng()%elite::pool.size(),b=rng()%elite::pool.size();
    return elite::pool[a].quality>=elite::pool[b].quality?a:b;
}
vector<int> mix(const vector<int>& base,const vector<int>& guide,double until) {
    route_guided::Search g(base);
    pair_search::Search pairer(g);
    vector<int> different;
    const double bonus=22.+rng()%52;
    for(int j=1;j<n;j++){
        int u=guide[j-1],v=guide[j];
        g.W[u*g.width+v]+=bonus;
        if(g.cur.pos[u]+1!=g.cur.pos[v])different.push_back(j);
    }
    g.rebuild();
    shuffle(different.begin(),different.end(),rng);
    int changed=0,goal=2+rng()%max(3,min(26,(int)different.size()/2+1));
    for(int j:different){
        if(elapsed()>until || changed>=goal)break;
        int u=guide[j-1],v=guide[j],a=g.cur.pos[u],b=g.cur.pos[v];
        if(a+1==b)continue;
        route_guided::Move m;m.delta=-1e70;g.anchored(u,v,m);
        pair_search::PairMove p;p.delta=m.delta;pairer.tryMove(a,1,b,1,p);
        int h=1+rng()%3,k=1+rng()%3;
        pairer.tryMove(a-h+1,h,b,k,p);
        if(p.delta<-bonus*.25)continue;
        if(p.an){pairer.apply(p);}else if(m.r>m.l){g.apply(m);pairer.refresh();}else continue;
        ++changed;
    }
    return g.cur.a;
}
void run(double until) {
    if(bestRoute.empty()){
        if(!cheapRoute.empty())improve(cheapRoute,min(until,elapsed()+.65));
        if(bestRoute.empty())return;
    }
    const auto seed=bestRoute;
    double begin=elapsed(),available=until-begin;
    recordRun=true;runBest=seed;runValue=bestValue;
    improve(seed,min(until,begin+available*.12));
    systematicSearch(runBest,min(until,begin+available*.20));
    elite::save(runBest);
    int round=0;
    while(elapsed()<until-.012){
        auto route=bestRoute;
        double slice=min(.27,.049+n*.00043);
        if(round%5<=1 && round>0 && elite::pool.size()>1)route=elite::pool[tournament()].route;
        auto other=construct(14+rng()%100);
        if(elite::pool.size()>=2 && round%4){
            int k=rng()%elite::pool.size();
            for(int t=0;t<4 && elite::pool[k].route==route;t++)k=rng()%elite::pool.size();
            if(elite::pool[k].route!=route)other=elite::pool[k].route;
        }
        if(!other.empty() && round%4!=0)route=mix(route,other,min(until,elapsed()+slice*.27));
        else if(!other.empty() && round==4)route=other;
        auto e=evaluate(route);
        if(!e.structural || e.cost>budget)route=bestRoute;
        runValue=-1e100;runBest=route;consider(route);
        if(round%3==0 || round%7==2)guidedSearch(runBest,min(until,elapsed()+slice));
        else systematicSearch(runBest,min(until,elapsed()+slice*.85));
        if(round%3==1)improve(runBest,min(until,elapsed()+slice*.60));
        else pairSearch(runBest,min(until,elapsed()+slice*.75));
        elite::save(runBest);round++;
    }
    recordRun=false;
}
}
