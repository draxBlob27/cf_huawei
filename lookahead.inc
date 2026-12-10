// Search pairs of three-cut moves. The second move cuts a new arc introduced
// by the first. Range tables bound its other cuts before precedence tests.
namespace two_move {
using Move=route_guided::Move;
struct Candidate {Move mv;double promise;};
struct Lookahead {
    route_guided::Search g;
    vector<vector<int>> incoming;
    explicit Lookahead(const vector<int>& a):g(a),incoming(n) {
        vector<pair<double,int>> order;
        for(int v=0;v<n;++v) {
            order.clear();
            for(int u=0;u<n;++u)if(u!=v && lo[u]+1<=hi[v] && hi[u]+1>=lo[v])
                order.emplace_back(-g.candidate(u,v)+.55*g.rowMax[u],u);
            int k=min(10,int(order.size()));partial_sort(order.begin(),order.begin()+k,order.end());
            for(int i=0;i<k;++i)incoming[v].push_back(order[i].second);
        }
    }

    vector<Candidate> firstMoves(int from,int to,int pass) {
        vector<Candidate> choices;
        for(int z=from;z<to;++z) {
            int u=g.permutation[z],p=g.cur.pos[u];
            for(int j=0;j<20;++j) {
                int x=u,y=-1;
                if(j<8) y=g.candidates[u*g.K+min(g.K-1,(pass%3==0?j:g.pick(g.K)))];
                else if(j<13 && !incoming[u].empty()) {
                    x=incoming[u][g.pick(incoming[u].size())];y=u;
                }else y=g.a[clamp(p+g.pick(29)-14,0,n-1)];
                if(x<0 || y<0 || x==y || g.cur.pos[x]+1==g.cur.pos[y])continue;
                Move mv;mv.delta=-1e50;g.anchored(x,y,mv);
                if(!mv.r)continue;
                // Some attractive continuations require a first move with one
                // unusually poor new arc that the next move will replace.
                double weakest=-1e9;
                auto bad=[&](int a,int b){
                    if(a!=n && b!=n) weakest=max(weakest,.5*(g.rowMax[a]+g.colMax[b])-g.weight(a,b));
                };
                const int l=mv.l,m=mv.m,q=mv.q,r=mv.r;
                bad(g.a[l-1],g.a[q]);bad(g.a[m-1],g.a[r]);
                if(m==q)bad(g.a[r-1],g.a[l]);
                else {bad(g.a[r-1],g.a[m]);bad(g.a[q-1],g.a[l]);}
                double promise=mv.delta+.42*max(0.,weakest)+g.pick(1300)*.01;
                choices.push_back({mv,promise});
            }
        }
        sort(choices.begin(),choices.end(),[](const Candidate& a,const Candidate& b){
            if(a.mv.l!=b.mv.l)return a.mv.l<b.mv.l;
            if(a.mv.m!=b.mv.m)return a.mv.m<b.mv.m;
            if(a.mv.q!=b.mv.q)return a.mv.q<b.mv.q;
            if(a.mv.r!=b.mv.r)return a.mv.r<b.mv.r;
            return a.promise>b.promise;
        });
        choices.erase(unique(choices.begin(),choices.end(),[](const Candidate& a,const Candidate& b){
            return a.mv.l==b.mv.l && a.mv.m==b.mv.m && a.mv.q==b.mv.q && a.mv.r==b.mv.r;
        }),choices.end());
        sort(choices.begin(),choices.end(),[](const Candidate& a,const Candidate& b){return a.promise>b.promise;});
        return choices;
    }

    void atCut(int cut,Move& best) {
        // roles A: cut=l, B: cut=m, C: cut=r. For fixed middle cut and
        // left bound, feasibility is monotone in the end of the right block.
        for(int l=cut-1;l>=0;--l) {
            if(hi[g.a[l]]<=l)break;
            int end=min(n,cut+g.slack(g.spaceRight,l,cut));
            for(int r=cut+1;r<=end;++r) {
                if(r-1-(cut-l)<lo[g.a[r-1]])break;
                g.rotation(l,cut,r,best);
            }
        }
        if(cut<n) {
            for(int m=cut+1;m<n;++m) {
                if(hi[g.a[m-1]]<m)break;
                int end=min(n,m+g.slack(g.spaceRight,cut,m));
                for(int r=m+1;r<=end;++r) {
                    if(r-1-(m-cut)<lo[g.a[r-1]])break;
                    g.rotation(cut,m,r,best);
                }
            }
            for(int j=0;j<n;++j) {g.swapTwo(cut,j,best);if(cut)g.swapTwo(cut-1,j,best);}
        }
        for(int m=cut-1;m>=1;--m) {
            if(lo[g.a[m]]>=m)break;
            int begin=max(0,m-g.slack(g.spaceLeft,m,cut));
            for(int l=m-1;l>=begin;--l) {
                if(l+cut-m>hi[g.a[l]])break;
                g.rotation(l,m,cut,best);
            }
        }
    }

    void secondMoves(int cut,Move& second,bool exhaustive) {
        if(exhaustive){atCut(cut,second);return;}
        if(cut) {
            int u=g.a[cut-1];
            for(int j=0;j<min(15,g.K);++j)g.anchored(u,g.candidates[u*g.K+j],second);
            for(int j=0;j<6;++j)g.anchored(u,g.a[clamp(cut+g.pick(29)-14,0,n-1)],second);
        }
        if(cut<n){
            int v=g.a[cut];
            for(int u:incoming[v])g.anchored(u,v,second);
        }
    }
    double augmented() const {
        double value=-g.cur.cost*g.costRate;
        for(int i=1;i<n;++i)value+=g.prevEdge[i];
        return value;
    }
    bool extend(const Move& first,vector<int>& path,double until,bool exhaustive){
        double initial=augmented();
        g.apply(first);
        if(first.delta<=1e-10){
            Move second;second.delta=max(0.,-first.delta-.002);
            int cuts[]={first.l,first.l+(first.r-first.q),first.r-(first.m-first.l),first.r};
            for(int j=0;j<4 && elapsed()<until;++j)if(!j || cuts[j]!=cuts[j-1])
                secondMoves(cuts[j],second,exhaustive);
            if(second.r)g.apply(second);
        }
        auto e=evaluate(g.cur.a);
        if(e.structural && e.cost<=budget && augmented()>initial+1e-7) {
            path=g.cur.a;consider(path);return true;
        }
        g.cur=route_search::Route(path);g.rebuild();
        return false;
    }
};
}

void lookaheadSearch(vector<int> route,double until) {
    if(n<5 || int(route.size())!=n || elapsed()>=until-.002)return;
    auto ref=evaluate(route);
    if(!ref.structural || ref.cost>budget)return;
    two_move::Lookahead search(route);
    vector<int> best=route;int pass=0,idle=0;
    while(elapsed()<until-.002) {
        shuffle(search.g.permutation.begin(),search.g.permutation.end(),rng);
        bool changed=false;
        int group=n<80?20:32;
        for(int from=0;from<n && elapsed()<until-.002;from+=group) {
            auto choices=search.firstMoves(from,min(n,from+group),pass);
            int cap=min((int)choices.size(),pass%3==2?16:6);
            for(int k=0;k<cap && elapsed()<until-.002;++k) {
                bool exhaustive=(n<65 || (pass+k)%17==3);
                if(search.extend(choices[k].mv,route,until,exhaustive)){
                    auto value=evaluate(route);
                    if(value.objective>ref.objective+1e-12){ref=value;best=route;idle=0;}
                    changed=true;break;
                }
            }
            if(changed)break;
        }
        ++pass;++idle;
        if(!changed || (idle%7==0))search.g.penalize(max(2,n/23));
        if(idle>=35){
            route=best;search.g.cur=route_search::Route(best);search.g.rebuild();idle=0;
        }
    }
}
