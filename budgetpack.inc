// Each separated region has a menu of feasible reorderings. The relative
// order of jobs in different regions and their token charges stay fixed.
// Select one option per region under a single shared token-cost budget.
namespace budget_pack {
using Cost=long long;
struct Option { Cost cost; double merit; uint32_t sequence; };
struct Menu { vector<int> slots,jobs;vector<Option> options;vector<vector<int>> variants; };

Menu enumerate(const vector<int>& a,const vector<int>& pos,const vector<int>& slots,double center) {
    Menu menu;menu.slots=slots;
    const int k=int(slots.size()),full=(1<<k)-1;
    vector<int> idx(n,-1);
    for(int j=0;j<k;j++){idx[a[slots[j]]]=j;menu.jobs.push_back(a[slots[j]]);}
    int need[8]{}, allowed[8]{}, outputs[256]{};
    double fixedEdge[8][8]{},edge[8][8]{};
    Cost fixedCost[8][8]{},beforeOutput[8]{},afterPrice[8]{};
    bool adjacent[8]{};
    auto w=[&](int u,int v){return S[u][v]-.002*center*R[u][v];};
    int left=slots.front(),right=slots.back();
    Cost so=0,sp=0;int t=0;
    for(int h=left;h<=right;h++){
        if(idx[a[h]]<0)so+=O[a[h]];
        else beforeOutput[t++]=so;
    }
    t=k-1;
    for(int h=right;h>=left;h--){
        if(idx[a[h]]<0)sp+=P[a[h]];
        else afterPrice[t--]=sp;
    }
    for(int j=0;j<k;j++){
        int u=menu.jobs[j],l=lo[u],r=hi[u];
        for(int p:pred[u]){if(idx[p]<0)l=max(l,pos[p]+1);else need[j]|=1<<idx[p];}
        for(int p:succ[u])if(idx[p]<0)r=min(r,pos[p]-1);
        for(int s=0;s<k;s++){
            int h=slots[s];
            if(l<=h && h<=r)allowed[s]|=1<<j;
            fixedCost[s][j]=beforeOutput[s]*P[u]+afterPrice[s]*O[u];
            if(h>0 && idx[a[h-1]]<0)fixedEdge[s][j]+=w(a[h-1],u);
            if(h+1<n && idx[a[h+1]]<0)fixedEdge[s][j]+=w(u,a[h+1]);
            edge[j][s]=w(u,menu.jobs[s]);
        }
    }
    for(int s=1;s<k;s++)adjacent[s]=slots[s-1]+1==slots[s];
    for(int mask=1;mask<=full;mask++)outputs[mask]=outputs[mask&(mask-1)]+O[menu.jobs[__builtin_ctz((unsigned)mask)]];
    Cost baseCost=0;double baseMerit=0;
    for(int j=0;j<k;j++){
        baseCost+=fixedCost[j][j]+Cost(outputs[(1<<j)-1])*P[menu.jobs[j]];
        baseMerit+=fixedEdge[j][j]+(adjacent[j]?edge[j-1][j]:0.);
    }
    auto dfs=[&](auto&& self,int slot,int mask,int last,Cost cost,double merit,uint32_t code)->void{
        int eligible=allowed[slot]&~mask;
        for(;eligible;eligible&=eligible-1){
            int j=__builtin_ctz((unsigned)eligible);
            if(need[j]&~mask)continue;
            Cost c=cost+fixedCost[slot][j]+Cost(outputs[mask])*P[menu.jobs[j]];
            double v=merit+fixedEdge[slot][j]+(adjacent[slot]?edge[last][j]:0.);
            uint32_t x=code | (uint32_t(j)<<(slot*3));
            if(slot+1==k)menu.options.push_back({c-baseCost,v-baseMerit,x});
            else self(self,slot+1,mask|(1<<j),j,c,v,x);
        }
    };
    dfs(dfs,0,0,0,0,0.,0);
    sort(menu.options.begin(),menu.options.end(),[](const Option&a,const Option&b){
        return a.cost==b.cost?a.merit>b.merit:a.cost<b.cost;
    });
    double best=-1e100;size_t size=0;
    for(Option x:menu.options)if(x.merit>best+1e-8){menu.options[size++]=x;best=x.merit;}
    menu.options.resize(size);
    return menu;
}

struct Pick { Cost c=0;double utility=0;vector<int> opt; };
Pick choose(const vector<Menu>& menus,double extra,double tokenScale){
    Pick p;p.opt.reserve(menus.size());
    for(auto &m:menus){
        int jbest=0;double best=-1e100;
        for(int j=0;j<int(m.options.size());j++){
            const auto &x=m.options[j];
            double v=x.merit-(1.+extra)*tokenScale*x.cost;
            if(v>best){best=v;jbest=j;}
        }
        auto &x=m.options[jbest];
        p.opt.push_back(jbest);p.c+=x.cost;p.utility+=x.merit-tokenScale*x.cost;
    }
    return p;
}

void compose(const vector<int>& a,const vector<Menu>& menus,Cost slack,double scale,double until){
    if(menus.empty())return;
    auto emit=[&](const vector<int>& selection){
        vector<int> r=a;
        for(int h=0;h<int(menus.size());h++){
            auto &m=menus[h];uint32_t seq=m.options[selection[h]].sequence;
            if(m.variants.empty())for(int s:m.slots){r[s]=m.jobs[seq&7];seq>>=3;}
            else copy(m.variants[seq].begin(),m.variants[seq].end(),r.begin()+m.slots.front());
        }
        consider(r);
    };
    auto trial=choose(menus,0,scale);
    if(trial.c<=slack){emit(trial.opt);return;}
    double low=0,high=.125;
    do{trial=choose(menus,high,scale);if(trial.c<=slack)break;low=high;high*=4.;}while(high<1e12);
    if(trial.c>slack)return;
    Pick feasible=trial;
    for(int k=0;k<28;k++){
        double mid=(low+high)*.5;
        trial=choose(menus,mid,scale);
        if(trial.c>slack)low=mid;
        else{high=mid;feasible=move(trial);}
    }
    emit(feasible.opt);
    double price=high*scale,best=max(0.,feasible.utility);
    double bound=feasible.utility+price*(slack-feasible.c);
    if(bound<best+1e-7 || elapsed()>=until)return;
    struct State{Cost c;double util;int prev,j;};
    vector<vector<State>> hist(1,vector<State>{{0,0.,-1,-1}});
    vector<Cost> minRest(menus.size()+1);
    vector<double> dualRest(menus.size()+1);
    for(int i=int(menus.size())-1;i>=0;--i){
        auto &m=menus[i];minRest[i]=minRest[i+1]+m.options.front().cost;
        const auto &x=m.options[feasible.opt[i]];
        dualRest[i]=dualRest[i+1]+x.merit-(scale+price)*x.cost;
    }
    for(int i=0;i<int(menus.size());i++){
        if(elapsed()>=until)return;
        auto &m=menus[i];
        vector<State> pool;
        for(int j=0;j<int(m.options.size());j++) {
            const auto& x=m.options[j];double gain=x.merit-scale*x.cost;
            double loss=dualRest[i]-dualRest[i+1]-gain+price*x.cost;
            if(bound-loss<best-1e-8)continue;
            const auto& prev=hist.back();
            for(int p=0;p<int(prev.size());p++){
                auto &s=prev[p];Cost cost=s.c+x.cost;double util=s.util+gain;
                if(cost+minRest[i+1]>slack)break;
                if(util+dualRest[i+1]+price*(slack-cost)<best-1e-8)continue;
                pool.push_back({cost,util,p,j});
            }
            if(pool.size()>150000)return;
        }
        if(pool.empty())return;
        sort(pool.begin(),pool.end(),[](auto const&x,auto const&y){return x.c==y.c?x.util>y.util:x.c<y.c;});
        size_t keep=0;double value=-1e100;
        for(auto s:pool)if(s.util>value+1e-10){pool[keep++]=s;value=s.util;}
        if(keep>4000)return;
        pool.resize(keep);hist.push_back(move(pool));
    }
    auto &end=hist.back();int idx=int(end.size())-1;
    if(end[idx].util<=best+1e-8)return;
    vector<int> opt(menus.size());
    for(int i=int(opt.size());i;i--){
        const auto &s=hist[i][idx];opt[i-1]=s.j;idx=s.prev;
    }
    emit(opt);
}
}

void budgetPack(double until){
    using namespace budget_pack;
    static int iteration=0;
    while(elapsed()+.002<until && !bestRoute.empty() && n>=6){
        int round=iteration++;auto base=bestRoute;auto e=evaluate(base);
        double center=max(1.,Qsum+e.gain),scale=center/budget;
        vector<int> pos(n);for(int i=0;i<n;i++)pos[base[i]]=i;
        vector<Menu> menus;
        int k=6+int(rng()%2),width=k;
        if(round%5)width+=rng()%max(1,min(n/5,round%3==0?12:48));
        int l=rng()%min(n,1+width/3);
        for(;l<n-2 && elapsed()+.0005<until;l+=width+1){
            int h=min(n,l+width);vector<int> slots;
            for(int j=l;j<h;j++)slots.push_back(j);
            if(int(slots.size())>k){
                shuffle(slots.begin(),slots.end(),rng);
                slots.resize(k);sort(slots.begin(),slots.end());
            }
            auto m=enumerate(base,pos,slots,center);
            if(!m.options.empty())menus.push_back(move(m));
        }
        compose(base,menus,budget-e.cost,scale,until);
    }
}

#if defined(WITH_SOP) || defined(PACK_SOP)
namespace budget_exchange {
struct Move{int l,m,q,r;long long cost;double base;};
struct List{vector<int> choices;long long cost=0;double value=0;};
struct Pool{
    vector<Move> moves;
    vector<vector<int>> ending;
    double rate;
    long long slack;
    Pool(const vector<int>& route,int round,double until):ending(n+1){
        route_guided::Search g(route);systematic::Scan scan;scan.limits(g);
        const auto& c=g.cur;const int* a=g.a;rate=c.gain/budget;slack=budget-c.cost;
        auto W=[&](int i,int j){return g.weight(a[i],a[j]);};
        auto tryMove=[&](int l,int m,int q,int r,double gross,long long dc,bool check){
            double profit=gross-rate*dc;
            if(profit<=1e-8 && (dc>=0 || profit<rate*dc*120.))return;
            if(check && !c.feasible(l,m,q,r))return;
            ending[r].push_back(int(moves.size()));moves.push_back({l,m,q,r,dc,profit});
        };
        for(int l=0;l<n-1;l++){
            if((l&3)==0 && elapsed()>=until)break;
            for(int m=l+1;m<n;m++){
                int end=scan.cap[l*scan.stride+m];
                if(end<=m)continue;
                int maxEnd=min(end,m+4+(round%3==1?5:0));
                if(m-l<=3 || (m-l<=8 && round%2))maxEnd=end;
                long long o=c.op[m]-c.op[l],p=c.pp[m]-c.pp[l];
                double fixed=W(l-1,m)-g.prevEdge[l]-g.prevEdge[m]; 
                for(int r=m+1;r<=maxEnd;r++){
                    long long dc=(c.op[r]-c.op[m])*p-o*(c.pp[r]-c.pp[m]);
                    double delta=fixed+W(r-1,l)+W(m-1,r)-g.prevEdge[r];
                    tryMove(l,m,m,r,delta,dc,false);
                }
            }
            for(int j=l+2;j<n;j++){
                int maxLen=round%4==0?2:3;
                for(int h=1;h<=maxLen && l+h<j;h++){
                    int m=l+h;
                    for(int len=1;len<=maxLen && j+len<=n;len++){
                        int r=j+len;
                        if(r-m>hi[a[l]]-l || l<lo[a[j]])continue;
                        long long dc=c.invert(l,m,j,r)+c.invert(l,m,m,j)+c.invert(m,j,j,r);
                        double delta=W(l-1,j)+W(r-1,m)+W(j-1,l)+W(m-1,r)
                            -g.prevEdge[l]-g.prevEdge[m]-g.prevEdge[j]-g.prevEdge[r];
                        tryMove(l,m,j,r,delta,dc,true);
                    }
                }
            }
        }
    }
    List run(double lambda,const vector<int>& route){
        vector<double> dp(n+1);
        vector<int> choices(n+1,-1);
        for(int r=1;r<=n;r++){
            dp[r]=dp[r-1];
            for(int i:ending[r]){
                const auto& x=moves[i];
                double val=dp[max(0,x.l-1)]+x.base-lambda*rate*x.cost;
                if(val>dp[r]+1e-9){dp[r]=val;choices[r]=i;}
            }
        }
        List list;
        for(int i=n;i>0;){
            int j=choices[i];
            if(j<0){--i;continue;}
            const auto& x=moves[j];list.choices.push_back(j);list.cost+=x.cost;
            list.value+=x.base;i=x.l-1;
        }
        if(list.value>1e-7 && list.cost<=slack && !list.choices.empty()){
            route_search::Route out(route);
            for(int j:list.choices){const auto &m=moves[j];out.change(m.l,m.m,m.q,m.r);}
            consider(out.a);
        }
        return list;
    }
    void solve(const vector<int>& route,double until){
        auto highRoute=run(0,route);
        if(highRoute.cost<=slack)return;
        double low=0,high=.25;List safe;
        while(elapsed()<until && high<=256){
            safe=run(high,route);if(safe.cost<=slack)break;
            low=high;high*=4.;
        }
        for(int it=0;it<20 && elapsed()<until;it++){
            double mid=(low+high)*.5;
            // Intersect the two incumbent dual lines. This usually discovers
            // a new supported solution in fewer passes than interval halving.
            if(highRoute.cost>safe.cost){
                double crossed=(highRoute.value-safe.value)/(rate*(highRoute.cost-safe.cost));
                if(crossed>low+1e-7 && crossed<high-1e-7)mid=crossed;
            }
            auto trial=run(mid,route);
            if(trial.cost==highRoute.cost && trial.cost==safe.cost)break;
            if(trial.cost>slack){low=mid;highRoute=move(trial);}
            else{high=mid;safe=move(trial);}
            if(high-low<1e-6)break;
        }
    }
};
}
void budgetExchange(double until){
    if(bestRoute.empty()||n<3)return;
    static int counter=0;
    while(elapsed()+.001<until){
        auto route=bestRoute;double before=bestValue;
        budget_exchange::Pool p(route,counter++,until);
        p.solve(route,until);
        if(bestValue<before+1e-12 && counter%4==0)break;
    }
}
#endif

#if defined(WITH_SEARCH) || defined(PACK_SOP)
namespace budget_pack {
Menu sample(const vector<int>& base,int l,int r,double center,double until,int round){
    route_search::Route cur(base),origin=cur;
    int span=r-l;
    Menu menu;menu.slots.push_back(l);
    menu.options.push_back({0,0.,0});menu.variants.emplace_back(base.begin()+l,base.begin()+r);
    const double rate=center/budget;
    unsigned rnd=rng()|1;
    auto bits=[&](){rnd^=rnd<<13;rnd^=rnd>>17;rnd^=rnd<<5;return rnd;};
    auto pick=[&](int k){return int((uint64_t(bits())*k)>>32);};
    double merit=0,started=elapsed(),duration=until-started,heat=0,lambda=1,peak=-1e100;
    double schedule[]={3.,1.,12.,.2,50.,3.};
    vector<int> anchor=base;
    int phase=-1,bestOpt=0;
    for(unsigned it=0;;it++){
        if((it&127)==0){
            double frac=(elapsed()-started)/max(1e-9,duration);
            if(frac>=1)break;
            int t=min(5,int(frac*6));
            if(t!=phase){
                phase=t;lambda=schedule[(t+round)%6];
                bestOpt=0;peak=0;
                for(int j=0;j<int(menu.options.size());j++){
                    auto &x=menu.options[j];double v=x.merit-rate*lambda*x.cost;
                    if(v>peak){peak=v;bestOpt=j;}
                }
                copy(menu.variants[bestOpt].begin(),menu.variants[bestOpt].end(),anchor.begin()+l);
                cur=route_search::Route(anchor);merit=menu.options[bestOpt].merit;
            }
            heat=16.*exp(-4.*(frac*6-t))+.3;
        }
        int i=l+pick(span),j=l+pick(span);
        if(i==j)continue;
        if(i>j)swap(i,j);
        int h=i+1,p=j,end=j+1;
        if(pick(3)){
            if(pick(2)){h=i+1+pick(min(j-i,5));p=h;}
            else {h=j;p=j;end=j+1+pick(min(r-j,5));}
        }else{
            int v=pick(3);if(v){h=i+1+pick(min(3,j-i));end=j+1+pick(min(3,r-j));}
        }
        if(i+(end-h)>hi[cur.a[i]] || i<lo[cur.a[p]])continue;
        Cost dc=cur.invert(i,h,p,end);
        if(h<p)dc+=cur.invert(i,h,h,p)+cur.invert(h,p,p,end);
        double dg=0,dr=0;
        auto add=[&](int x,int y,int sign){if(x>=0&&y<n){
            int a=cur.a[x],b=cur.a[y];dg+=sign*S[a][b];dr+=sign*R[a][b];
        }};
        add(i-1,i,-1);add(i-1,p,1);add(end-1,end,-1);add(h-1,end,1);
        if(h==p){add(h-1,p,-1);add(end-1,i,1);}
        else{add(h-1,h,-1);add(p-1,p,-1);add(end-1,h,1);add(p-1,i,1);}
        double dw=dg-.002*center*dr,delta=dw-rate*lambda*dc;
        if(delta<0 && (delta < -12*heat || double(bits())/4294967296.>=exp(delta/heat)))continue;
        if(!cur.feasible(i,h,p,end))continue;
        cur.change(i,h,p,end);cur.cost+=dc;merit+=dw;
        Cost extra=cur.cost-origin.cost;
        double value=merit-rate*lambda*extra;
        if(value>peak+1e-6){
            peak=value;
            bool dominated=false;
            for(const auto &o:menu.options)if(o.cost<=extra && o.merit>=merit-1e-7){dominated=true;break;}
            if(dominated)continue;
            uint32_t id=menu.variants.size();
            menu.variants.emplace_back(cur.a.begin()+l,cur.a.begin()+r);
            menu.options.push_back({extra,merit,id});
        }
    }
    sort(menu.options.begin(),menu.options.end(),[](auto const& a,auto const& b){return a.cost==b.cost?a.merit>b.merit:a.cost<b.cost;});
    double maxv=-1e100;size_t sz=0;
    for(auto x:menu.options)if(x.merit>maxv+1e-7){menu.options[sz++]=x;maxv=x.merit;}
    menu.options.resize(sz);return menu;
}
}
void budgetSample(double until){
    using namespace budget_pack;
    static int round=0;
    while(elapsed()+.005<until && !bestRoute.empty() && n>=10){
        auto ref=bestRoute;auto e=evaluate(ref);double center=max(1.,Qsum+e.gain);
        int k=2+int(rng()%3),span=(n+k-1)/k,t=round++;
        vector<Menu> menus;
        double single=min(.075,(until-elapsed()-.002)/k);
        int start=0;
        for(int j=0;j<k && start<n-2 && elapsed()+.0004<until;j++){
            int end=j==k-1?n:min(n,start+span/2+int(rng()%(span+1)));
            menus.push_back(sample(ref,start,end,center,min(until,elapsed()+single),t+j));
            start=end+1;
        }
        compose(ref,menus,budget-e.cost,center/budget,until);
    }
}
#endif
