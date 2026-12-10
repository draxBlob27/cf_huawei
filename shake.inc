// Escape a local optimum by forcing a short succession of attractive new
// arcs. Each forced arc uses the least damaging feasible three-cut or paired
// insertion. Penalize only the discarded arcs before resuming ordinary search.
void shakeRoute(route_guided::Search& g,hybrid_search::Lists& lists,
                pair_search::Search& pairs,int number,double until){
    auto current=g.cur.a;
    int horizon=3+g.pick(4);
    vector<pair<int,int>> discarded;
    for(int kick=0;kick<horizon && elapsed()<until-.003;kick++){
        route_guided::Move best;pair_search::PairMove bestPair;
        double chosen=-1e90;
        for(int probe=0;probe<12;probe++){
            int pos=g.pick(n);
            if(!pos)pos=1;
            for(int k=0;k<2;k++){int j=1+g.pick(n-1);if(g.regret(j)>g.regret(pos))pos=j;}
            bool rev=g.pick(2);
            int x=rev?g.a[pos]:g.a[pos-1];
            auto& candidates=rev?lists.in[x]:lists.out[x];
            if(candidates.empty())continue;
            int y=candidates[g.pick(min(12,int(candidates.size())))];
            int u=rev?y:x,v=rev?x:y;
            int i=g.cur.pos[u],j=g.cur.pos[v];
            if(i+1==j || i==j)continue;
            route_guided::Move m;m.delta=-1e75;g.anchored(u,v,m);
            pair_search::PairMove p;p.delta=m.delta;
            if((probe+kick)%2==0)pairs.tryMove(i,1,j,1,p);
            double delta=p.an?p.delta:m.delta;
            if((!m.r && !p.an) || delta< -100)continue;
            double priority=delta+g.pick(1000)*(.019+.005*(number%4));
            if(priority>chosen){chosen=priority;best=m;bestPair=p;}
        }
        if(chosen<-1e85)break;
        auto old=g.cur.a;
        if(bestPair.an)pairs.apply(bestPair);
        else{g.apply(best);pairs.refresh();}
        for(int i=1;i<n;i++){
            int a=old[i-1],b=old[i];if(g.cur.pos[a]+1!=g.cur.pos[b])discarded.emplace_back(a,b);
        }
        consider(g.cur.a);
    }
    for(auto [u,v]:discarded){
        int h=u*g.width+v;
        g.penalty[h]+=1+(number%3==2);
        g.W[h]=g.original[h]-g.strength*g.penalty[h];
    }
    g.rebuild();
}
