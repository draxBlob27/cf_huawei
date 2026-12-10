namespace budget_excursion {
struct Move {short l,m,q,r; long long cost; double gain,risk,linear;};
struct Walker {
    const vector<int>& a;
    Evaluation base;
    int N=n+1;
    double total,limit;
    vector<long long> oo,pp;
    vector<int> pos,cross;
    vector<vector<int>> sl,sr;
    vector<int> logs;
    vector<Move> moves;
    Walker(const vector<int>& route,double deadline):a(route),base(evaluate(route)),total(Qsum+base.gain),
        limit(deadline),oo(N),pp(N),pos(n),cross(N*N),logs(N){
        for(int k=0;k<n;k++){oo[k+1]=oo[k]+O[a[k]];pp[k+1]=pp[k]+P[a[k]];pos[a[k]]=k;}
        for(int k=0;k<n;k++)for(int v:succ[a[k]])cross[(k+1)*N+pos[v]+1]++;
        for(int k=1;k<=n;k++)for(int j=1;j<=n;j++)
            cross[k*N+j]+=cross[(k-1)*N+j]+cross[k*N+j-1]-cross[(k-1)*N+j-1];
        for(int i=2;i<=n;i++)logs[i]=1+logs[i/2];
        sl.assign(logs[n]+1,vector<int>(n));sr=sl;
        for(int k=0;k<n;k++){sl[0][k]=k-lo[a[k]];sr[0][k]=hi[a[k]]-k;}
        for(int k=1;k<=logs[n];k++)for(int j=0;j+(1<<k)<=n;j++){
            sl[k][j]=min(sl[k-1][j],sl[k-1][j+(1<<(k-1))]);
            sr[k][j]=min(sr[k-1][j],sr[k-1][j+(1<<(k-1))]);
        }
    }
    bool constrained(int l,int m,int s,int t) const {
        return cross[m*N+t]-cross[l*N+t]-cross[m*N+s]+cross[l*N+s]>0;
    }
    int slack(const vector<vector<int>>& d,int l,int r)const{
        int k=logs[r-l];return min(d[k][l],d[k][r-(1<<k)]);
    }
    long long invert(int l,int m,int q,int r) const {
        return (oo[r]-oo[q])*(pp[m]-pp[l])-(oo[m]-oo[l])*(pp[r]-pp[q]);
    }
    void propose(int l,int m,int q,int r){
        int h=m-l,k=r-q,shift=k-h;
        if(slack(sr,l,m)<r-m || slack(sl,q,r)<q-l || constrained(l,m,q,r))return;
        if(m<q && ((shift>0 && slack(sr,m,q)<shift) || (shift<0 && slack(sl,m,q)<-shift) ||
                   constrained(l,m,m,q) || constrained(m,q,q,r)))return;
        long long cost=invert(l,m,q,r);
        if(m<q)cost+=invert(l,m,m,q)+invert(m,q,q,r);
        double sg=0,er=0;
        auto edge=[&](int x,int y,int side){
            if(x>=0 && y<n){sg+=side*S[a[x]][a[y]];er+=side*R[a[x]][a[y]];}
        };
        edge(l-1,l,-1);edge(l-1,q,1);edge(r-1,r,-1);edge(m-1,r,1);
        if(m==q){edge(m-1,q,-1);edge(r-1,l,1);}
        else{edge(m-1,m,-1);edge(q-1,q,-1);edge(r-1,m,1);edge(q-1,l,1);}
        double lin=sg-total*(double(cost)/budget+.002*er);
        
        moves.push_back({(short)l,(short)m,(short)q,(short)r,cost,sg,er,lin});
    }
    void fill(int trial) {
        static const int lengths[]={1,2,3,4,6,9,12};
        int L=std::size(lengths);
        int wanted=clamp(80*n,5000,32000);
        moves.reserve(wanted);
        for(int i=0;i<wanted;i++){
            int l=rng()%n,r;
            if(rng()%3)r=min(n,l+3+int(rng()%min(n,45)));
            else r=l+1+rng()%(n-l);
            int span=r-l;if(span<2)continue;
            int h=lengths[rng()%L];
            if(i%7==0)h=1+rng()%(span-1);
            h=min(h,span-1);
            if(i%3!=0){
                if(i&1)h=span-h;
                propose(l,l+h,l+h,r);
            }else{
                int k=min(span-h,lengths[rng()%L]);
                if(i&1)h=k=1;
                propose(l,l+h,r-k,r);
            }
        }
    }
    void apply(vector<int>& result,const Move& p) const {
        vector<int> v;v.insert(v.end(),a.begin()+p.q,a.begin()+p.r);
        v.insert(v.end(),a.begin()+p.m,a.begin()+p.q);
        v.insert(v.end(),a.begin()+p.l,a.begin()+p.m);
        copy(v.begin(),v.end(),result.begin()+p.l);
    }
};
}
void budgetExcursion(vector<int> route,double until) {
    if(n<4 || int(route.size())!=n || elapsed()>=until)return;
    auto e=evaluate(route);
    if(!e.structural || e.cost>budget || e.cost<.985*budget || Qsum+e.gain<1)return;
    vector<int> best=route;double score=e.objective;
    for(int round=0;elapsed()<until-.004;round++){
        route=best;
        long long lim=budget+max(1LL,(long long)(budget*(.0004+.00065*(round%13))));
        // Spend a bounded amount of additional cost, then increase its price
        // until the route is feasible. A tabu list prevents a direct reversal.
        vector<pair<int,int>> tabu;
        for(int step=0;step<18 && elapsed()<until-.003;step++){
            budget_excursion::Walker w(route,until);
            w.fill(step%3==0?0:(step%3==1?1:2));
            if(w.moves.empty()||elapsed()>until)break;
            double top=-1e100;int id=-1,bestValid=-1;double validDelta=0;
            bool explore=step<3;
            double scale=explore?0.:pow(2.,min(11,step-3));
            for(int i=0;i<int(w.moves.size());i++){
                const auto& m=w.moves[i];auto nc=w.base.cost+m.cost;
                if(nc>lim)continue;
                double ds=m.gain/max(1.,w.total)-.002*m.risk-double(m.cost)/budget;
                if(nc<=budget && ds>validDelta){bestValid=i;validDelta=ds;}
                bool undo=false;
                if(step<8){
                    // The cut edges mark the precise changes made to the route.
                    int x=route[m.l],y=route[m.q];
                    for(const auto& t:tabu) if((t.first==x && t.second==y)||(t.first==y && t.second==x)){undo=true;break;}
                }
                if(undo)continue;
                double val=ds-(scale-1.)*m.cost/budget;
                if(!explore && w.base.cost>budget){
                    if(m.cost>=0)continue;
                    // Reward savings up to the remaining violation.
                    val=ds+scale*min(-m.cost,w.base.cost-budget)/double(budget);
                }else if(!explore) {
                    if(nc>budget)continue;
                    val=ds;
                }
                double noise=explore && round%3 ? (double(rng())/rng.max())*.0018 : 0.;
                if(val+noise>top){top=val+noise;id=i;}
            }
            if(bestValid>=0 && w.base.objective+validDelta>score-1e-7){
                auto temp=route;w.apply(temp,w.moves[bestValid]);auto v=evaluate(temp);
                if(v.structural && v.cost<=budget && v.objective>score+1e-13){score=v.objective;best=temp;consider(best);}
            }
            if(id<0 || (!explore && w.base.cost<=budget && top<=1e-13))break;
            const auto &m=w.moves[id];tabu.emplace_back(route[m.l],route[m.q]);
            auto temp=route;w.apply(temp,m);route.swap(temp);
            auto v=evaluate(route);
            if(v.structural && v.cost<=budget && v.objective>score+1e-13){score=v.objective;best=route;consider(best);}
        }
    }
}
