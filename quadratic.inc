// Optimize a fractional assignment of selected jobs to slots. The quadratic
// objective has an exact line search between any two assignment matrices.
// Decompose integral assignments into cycles to recover feasible routes.
namespace quadratic {
struct Solver {
    vector<int> path,pos,slots,jobs;
    vector<double> weight;
    int h,s=n+1;
    double rate,scale,penalty;
    Solver(const vector<int>& route,int round):path(route),pos(n),weight((n+1)*(n+1)){
        auto e=evaluate(path);scale=max(1.,Qsum+e.gain);
        rate=scale/budget*(e.cost>.99*budget && round%4==1?2.5:1.);
        penalty=round%3?85.:160.;
        for(int i=0;i<n;i++){pos[path[i]]=i;for(int j=0;j<n;j++)weight[i*s+j]=S[i][j]-.002*scale*R[i][j];}
        int l=0,r=n;
        if(round%4==1){int len=min(n,28+int(rng()%90));l=rng()%(n-len+1);r=l+len;}
        vector<int> sites(r-l);iota(sites.begin(),sites.end(),l);shuffle(sites.begin(),sites.end(),rng);
        h=min(r-l,min(120,30+int(rng()%90)));sites.resize(h);sort(sites.begin(),sites.end());
        slots=sites;for(int x:slots)jobs.push_back(path[x]);
    }
    double value(const vector<int>& a)const{
        vector<int> at(n);double z=0;long long output=0;
        for(int i=0;i<n;i++){
            int u=a[i];at[u]=i;if(i)z+=weight[a[i-1]*s+u];z-=output*P[u]*rate;output+=O[u];
        }
        for(int u=0;u<n;u++)for(int v:succ[u])if(at[u]>at[v])z-=penalty;
        return z;
    }
    void gradient(const vector<int>& a,vector<double>& grad)const{
        vector<int> position(n);vector<long long> prefix(n+1),suffix(n+1);
        for(int i=0;i<n;i++){position[a[i]]=i;prefix[i+1]=prefix[i]+O[a[i]];}
        for(int i=n;i-->0;)suffix[i]=suffix[i+1]+P[a[i]];
        for(int j=0;j<h;j++){
            int u=jobs[j];
            vector<int> diff(n+1);int violations=pred[u].size();
            for(int v:pred[u])diff[position[v]+1]--;
            for(int v:succ[u])diff[position[v]]++;
            for(int k=0,index=0;k<n&&index<h;k++){
                violations+=diff[k];if(k!=slots[index])continue;
                int left=k?a[k-1]:n,right=k+1<n?a[k+1]:n;
                grad[j*h+index++]=weight[left*s+u]+weight[u*s+right]-penalty*violations
                   -rate*(prefix[k]*P[u]+suffix[k+1]*O[u]);
            }
        }
    }
    void run(double until){
        vector<double> grad(h*h),other(h*h),mass(h*h);
        gradient(path,grad);for(int j=0;j<h;j++)mass[j*h+j]=1.;
        double objective=value(path);
        vector<int> reference=path;
        for(int iter=0;iter<7 && elapsed()<until-.003;iter++){
            vector<vector<double>> cost(h,vector<double>(h,1e12));
            for(int j=0;j<h;j++)for(int k=0;k<h;k++){
                int u=jobs[j],p=slots[k];if(p<lo[u] || p>hi[u])continue;
                cost[j][k]=-grad[j*h+k];
                if(iter==0)cost[j][k]+=abs(p-pos[u])*(n>120?35.:14.)/n;
            }
            auto move=assignment_search::cycleCover(cost,until);if(move.empty())return;
            vector<int> trial=path,seen(h);
            for(int i=0;i<h;i++)trial[slots[move[i]]]=jobs[i];
            consider(trial);
            // Explore complementary subsets of cycles. A single cycle always
            // leaves both route length and assignment constraints intact.
            vector<vector<int>> cycles;
            for(int i=0;i<h;i++)if(!seen[i] && move[i]!=i){
                vector<int> cycle;int j=i;
                do{seen[j]=1;cycle.push_back(j);j=move[j];}while(j!=i);
                cycles.push_back(std::move(cycle));
            }
            shuffle(cycles.begin(),cycles.end(),rng);
            vector<int> cand=path;double record=value(cand);
            for(auto &cy:cycles){
                for(int j:cy)cand[slots[move[j]]]=jobs[j];
                double z=value(cand);auto ev=evaluate(cand);
                if(z>record && ev.structural && ev.cost<=budget){record=z;consider(cand);}
                else for(int j:cy)cand[slots[j]]=jobs[j];
            }
            double deriv=0;
            for(int j=0;j<h;j++){
                deriv+=grad[j*h+move[j]];
                for(int k=0;k<h;k++)deriv-=grad[j*h+k]*mass[j*h+k];
            }
            double vp=value(trial),quad=vp-objective-deriv;
            double step=quad<0?clamp(-deriv/(2*quad),0.,1.):(vp>objective?1.:0.);
            if(step<.005)break;
            objective+=step*(deriv+step*quad);gradient(trial,other);
            for(int i=0;i<h*h;i++){grad[i]+=step*(other[i]-grad[i]);mass[i]*=1-step;}
            for(int j=0;j<h;j++)mass[j*h+move[j]]+=step;
        }
    }
};
}
void quadraticSearch(vector<int> path,double until){
    if(path.empty() || n<8 || evaluate(path).cost>budget)return;
    for(int r=0;elapsed()<until-.006;r++){
        quadratic::Solver s(bestRoute,r);s.run(until);
    }
}
