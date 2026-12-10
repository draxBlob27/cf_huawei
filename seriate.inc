// Estimate a latent rank from similarities between complete interaction
// profiles. A triangular kernel gives all location likelihoods for one agent
// in linear time per iteration, using cumulative weights and first moments.
namespace seriation {
struct Fit {
    vector<double> affinity;
    vector<int> pos,base,prior;
    vector<double> target;
    double sd=1.,signal=0;
    Fit():affinity(n*n),pos(n),base(n),prior(n),target(n){
        const auto& d=construction::instance();
        iota(base.begin(),base.end(),0);
        vector<double> order(n);
        for(int i=0;i<n;i++){
            int pp=0,ss=0;for(int j=0;j<n;j++){pp+=d.reaches[j][i];ss+=d.reaches[i][j];}
            order[i]=.5*(max(d.earliest[i],pp)+min(d.latest[i],n-1-ss))+.001*d.costRank[i];
        }
        sort(base.begin(),base.end(),[&](int a,int b){return order[a]<order[b];});
        for(int i=0;i<n;i++)pos[base[i]]=prior[base[i]]=i;
        double center=Qsum+80.*(n-1);
        vector<double> mean(n),square(n);
        for(int u=0;u<n;u++)for(int v=0;v<n;v++){
            double z=(S[u][v]+S[v][u])*.5-.001*center*(R[u][v]+R[v][u]);
            affinity[u*n+v]=z;mean[u]+=z/n;
        }
        double avg=accumulate(mean.begin(),mean.end(),0.)/n;
        int near=0;double sum=0,variance=0;
        for(int u=0;u<n;u++)for(int v=0;v<n;v++){
            double& z=affinity[u*n+v];z-=mean[u]+mean[v]-avg;
            if(u==v){z=0;continue;}
            variance+=z*z;
            if(abs(pos[u]-pos[v])<max(3,n/15)){sum+=z;++near;}
        }
        sd=max(1.,sqrt(variance/(n*n)));signal=sum/(near*sd+1.);
    }
    void refit(int radius,double until){
        vector<double> sum(n+1),moment(n+1);vector<pair<double,int>> locations;
        vector<double> confidence(n);
        for(int u=0;u<n;u++){
            sum[0]=moment[0]=0;
            for(int t=0;t<n;t++){
                double w=affinity[u*n+base[t]]/sd;
                sum[t+1]=sum[t]+w;moment[t+1]=moment[t]+t*w;
            }
            double total=0,mass=0;
            locations.clear();
            for(int p=lo[u];p<=hi[u];p++){
                int l=max(0,p-radius),r=min(n,p+radius+1);
                double w=((radius-p)*(sum[p]-sum[l])+moment[p]-moment[l]
                        +(radius+p)*(sum[r]-sum[p])-(moment[r]-moment[p]))/radius;
                w-=.012*(p-prior[u])*(p-prior[u])/max(3,hi[u]-lo[u]);
                locations.emplace_back(w,p);
            }
            double best=max_element(locations.begin(),locations.end())->first;
            double temp=max(.18,radius*signal*.09);
            for(auto [w,p]:locations){
                double prob=exp(max(-30.,(w-best)/temp));mass+=prob;total+=p*prob;
            }
            target[u]=.70*(total/mass)+.21*pos[u]+.09*prior[u];
        }
        sort(base.begin(),base.end(),[&](int a,int b){return target[a]<target[b];});
        for(int j=0;j<n;j++)pos[base[j]]=j;
    }
    vector<int> construct(bool rev,double slack,double price,double arcBias){
        const auto& d=construction::instance();
        vector<int> low(n),high(n),deg(n),due(n),order;
        const auto& before=rev?succ:pred;const auto& after=rev?pred:succ;
        auto pri=rev?d.regretBackward:d.regretForward;
        for(int u=0;u<n;u++){
            low[u]=rev?n-1-d.latest[u]:d.earliest[u];
            high[u]=rev?n-1-d.earliest[u]:d.latest[u];deg[u]=before[u].size();++due[high[u]];
        }
        double alpha=(Qsum+80.*(n-1))/budget,beta=.002*(Qsum+80.*(n-1));
        for(int t=0;t<n;t++){
            int lim=t,num=due[t];while(lim<n-1 && num<lim-t+1)num+=due[++lim];
            int best=-1;double score=-1e100;
            for(int u=0;u<n;u++)if(!deg[u] && low[u]<=t && high[u]<=lim){
                int desire=rev?n-1-pos[u]:pos[u];
                double z=-abs(t-desire)*slack/n-price*alpha*pri[u];
                if(t){
                    int x=rev?u:order.back(),y=rev?order.back():u;
                    z+=(S[x][y]-beta*R[x][y])*arcBias;
                }
                if(z>score){best=u;score=z;}
            }
            if(best<0)return {};
            order.push_back(best);deg[best]=-1;--due[high[best]];
            for(int u:after[best])--deg[u];
            for(int u=0;u<n;u++)pri[u]-=rev?d.regret[best][u]:d.regret[u][best];
        }
        if(rev)reverse(order.begin(),order.end());return order;
    }
};
}
void latentSeeds(double until){
    if(n<20 || elapsed()>until-.005)return;
    seriation::Fit fit;
    if(fit.signal<.12)return;
    for(int pass=0;pass<5 && elapsed()<until-.003;pass++){
        int width=max(4,n/(5+pass*2));fit.refit(width,until);
        consider(fit.base);
        for(int t=0;t<6 && elapsed()<until-.002;t++){
            double mult=t<2?1.:t<4?.5:.15;
            consider(fit.construct(t&1,150.+60.*pass,mult,1.));
        }
    }
}
