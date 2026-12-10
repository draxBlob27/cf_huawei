// Explore a small distance outside the feasible set, retaining every improving
// feasible route. Window and precedence penalties are exact for relocations.
namespace soft_route {
int windowLoss(int u,int p){
    int d=max({lo[u]-p,p-hi[u],0});
    return d?2+d:0;
}
struct Search{
    route_search::Route cur;
    vector<int> plus,minus;
    int windows=0,edges=0;
    explicit Search(const vector<int>& a):cur(a),plus(n+1),minus(n+1){reset();}
    void reset(){
        windows=edges=0;
        for(int i=0;i<n;i++){int u=cur.a[i];windows+=windowLoss(u,i);
            for(int v:pred[u])edges+=cur.pos[v]>i;}
        refresh(0,n);
    }
    void refresh(int l,int r){
        for(int i=l;i<r;i++){
            int u=cur.a[i],w=windowLoss(u,i);
            plus[i+1]=plus[i]+windowLoss(u,i+1)-w;
            minus[i+1]=minus[i]+windowLoss(u,i-1)-w;
        }
        // Shift the unchanged tail by the new prefix difference.
        if(r<n){
            int u=cur.a[r],w=windowLoss(u,r);
            int dp=plus[r]+windowLoss(u,r+1)-w-plus[r+1],dm=minus[r]+windowLoss(u,r-1)-w-minus[r+1];
            if(dp||dm)for(int i=r+1;i<=n;i++){plus[i]+=dp;minus[i]+=dm;}
        }
    }
    int cross(int u,int l,int r) const {
        int v=0;
        for(int a:pred[u])v+=(l<=cur.pos[a] && cur.pos[a]<r);
        for(int a:succ[u])v-=(l<=cur.pos[a] && cur.pos[a]<r);
        return v;
    }
};
}
void softSearch(vector<int> route,double until){
    if(n<3 || route.empty()||elapsed()>=until)return;
    soft_route::Search x(route);
    auto &c=x.cur;
    static route_search::Neighbors nbr;
    double begin=elapsed(),duration=until-begin,scale=max(1.,c.gain);
    auto b=evaluate(route);
    unsigned z=rng()|1U;
    auto rand32=[&](){z^=z<<13;z^=z>>17;z^=z<<5;return z;};
    auto pick=[&](int k){return int((uint64_t(rand32())*k)>>32);};
    int rounds=max(1,min(6,int(duration/(.18+n*.0005))));
    double T=8,pw=3.,pe=14.,budgetWeight=18.;
    int stage=-1,visits=0;
    for(unsigned step=0;;step++){
        if((step&511)==0){
            double f=(elapsed()-begin)/max(1e-6,duration);
            if(f>=1)break;
            int st=min(rounds-1,int(f*rounds));
            if(st!=stage){
                if(stage>=0){c=route_search::Route(route);x.reset();}
                stage=st;pw=4.;pe=12.;budgetWeight=18.;
            }
            if(x.windows || x.edges){pw=min(18.,pw*1.025);pe=min(65.,pe*1.025);}
            else{pw=max(1.2,pw*.97);pe=max(5.,pe*.97);}
            budgetWeight=clamp(budgetWeight*(c.cost>budget?1.07:.98),4.,100.);
            T=(stage%2?13.:8.)*exp(-3.15*(f*rounds-st))+.20;
            if((step&16383)==0 && x.windows+x.edges && x.windows+x.edges<=12 && ++visits%3==0){
                for(bool rev:{false,true}){
                    auto candidate=assignment_search::repair(c.a,rev,0);
                    auto e=evaluate(candidate);
                    if(e.structural && e.cost<=budget && (b.cost>budget || e.objective>b.objective)){
                        route=candidate;b=e;consider(route);
                    }
                }
            }
        }
        int i=pick(n),j;
        bool sw=pick(100)<35;
        int mode=pick(100);
        if(mode<56){
            int k=pick(min(20,n-1));k=min(k,pick(min(20,n-1)));
            int u=c.a[i];
            if(pick(2)){
                int v=nbr.out[u][k];j=c.pos[v]-(i<c.pos[v]);
                if(sw && i+1<n){i++;j=c.pos[v];}
            }else{
                int v=nbr.in[u][k];j=c.pos[v]+(i>c.pos[v]);
                if(sw && i>0){i--;j=c.pos[v];}
            }
        }else if(mode<85)j=clamp(i+pick(45)-22,0,n-1);
        else j=pick(n);
        if(i==j || j<0 || j>=n)continue;
        int l=min(i,j),r=max(i,j)+1,m,q;
        if(sw){m=l+1;q=r-1;}else if(i<j)m=q=l+1;else m=q=r-1;
        int u=c.a[i],v=c.a[j];
        int dw=soft_route::windowLoss(u,j)-soft_route::windowLoss(u,i);
        if(sw)dw+=soft_route::windowLoss(v,i)-soft_route::windowLoss(v,j);
        else if(i<j)dw+=x.minus[r]-x.minus[l+1];
        else dw+=x.plus[r-1]-x.plus[l];
        long long dc=c.invert(l,m,q,r);
        if(m<q)dc+=c.invert(l,m,m,q)+c.invert(m,q,q,r);
        double dg=0,dr=0;
        auto add=[&](int a,int t,int sign){if(a>=0 && t<n){
            dg+=sign*S[c.a[a]][c.a[t]];dr+=sign*R[c.a[a]][c.a[t]];}};
        add(l-1,l,-1);add(l-1,q,1);add(r-1,r,-1);add(m-1,r,1);
        if(m==q){add(m-1,q,-1);add(r-1,l,1);}
        else{add(m-1,m,-1);add(q-1,q,-1);add(r-1,m,1);add(q-1,l,1);}
        int de;
        if(sw){
            de=-x.cross(c.a[l],l+1,r)+x.cross(c.a[r-1],l+1,r-1);
        }else de=i<j?-x.cross(u,l+1,r):x.cross(u,l,r-1);
        double d=dg*scale/max(1.,c.gain)-scale*(.002*dr+dc/double(budget))-pw*dw-pe*de;
        d-=budgetWeight*scale*(max(0LL,c.cost+dc-budget)-max(0LL,c.cost-budget))/budget;
        if(d<0 && (d< -12*T || double(rand32())/4294967296.>=exp(d/T)))continue;
        c.change(l,m,q,r);c.cost+=dc;c.gain+=dg;c.risk+=dr;
        x.edges+=de;x.windows+=dw;x.refresh(l,r);
        if(!x.edges && !x.windows && c.cost<=budget){
            double value=log(max(1e-200,c.gain))-.002*c.risk-double(c.cost)/budget;
            if(b.cost>budget || value>b.objective+1e-11){
                auto e=evaluate(c.a);if(e.structural){route=c.a;b=e;consider(route);}
            }
        }
    }
}
