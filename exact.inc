namespace route_dp {
using i64 = long long;
constexpr double impossible = -1e100;
struct Value {
    i64 cost = 0;
    double gain = 0, risk = 0;
    double rank() const {
        if (cost > budget) return -1e10 - double(cost-budget)/budget;
        return log(max(1e-100,Qsum+gain)) - double(cost)/budget - .002*risk;
    }
};
Value evaluate(const vector<int>& a) {
    Value v;
    i64 tokens=L0;
    for (int i=0;i<n;++i) {
        int j=a[i];
        v.cost += tokens*P[j] + i64(O[j])*D[j];
        tokens += O[j];
        if(i) { v.gain += S[a[i-1]][j]; v.risk += R[a[i-1]][j]; }
    }
    return v;
}

// A subset state schedules exactly the agents occupying the selected positions.
// All fixed-to-variable token charges belong to the corresponding position.
struct Slots {
    int m, full;
    vector<int> a, slots, id, needs, eligible, prefixOutput, count;
    vector<vector<i64>> charge;
    vector<vector<double>> g, r, edge, fixed;
    vector<double> dp;
    vector<int> adjacent;
    vector<vector<int>> possible;
    double wg=0,wc=0,wr=0,root=impossible;
    Slots(const vector<int>& order,const vector<int>& positions)
        :m(int(positions.size())),full((1<<m)-1),a(order),slots(positions),
         id(m),needs(m),eligible(m),prefixOutput(full+1),count(full+1),
         charge(m,vector<i64>(m)),g(m,vector<double>(m)),r(g),edge(g),fixed(g),adjacent(m),
         possible(m) {
        vector<int> idx(n,-1), pos(n);
        for(int i=0;i<n;i++) pos[a[i]]=i;
        for(int i=0;i<m;i++) { id[i]=a[slots[i]]; idx[id[i]]=i; }
        vector<i64> before(n+1),after(n+1);
        for(int i=0;i<n;i++) before[i+1]=before[i]+(idx[a[i]]<0?O[a[i]]:0);
        for(int i=n-1;i>=0;i--) after[i]=after[i+1]+(idx[a[i]]<0?P[a[i]]:0);
        for(int j=0;j<m;j++) {
            int u=id[j], l=lo[u], h=hi[u];
            for(int v:pred[u]) {
                if(idx[v]>=0) needs[j] |= 1<<idx[v];
                else l=max(l,pos[v]+1);
            }
            for(int v:succ[u]) if(idx[v]<0) h=min(h,pos[v]-1);
            for(int k=0;k<m;k++){
                int s=slots[k];
                if(s>=l && s<=h) {
                    eligible[k] |= 1<<j;
                    possible[k].push_back(j);
                }
                charge[k][j]=P[u]*before[s]+i64(O[u])*after[s+1];
                if(s>0 && idx[a[s-1]]<0) {g[k][j]+=S[a[s-1]][u];r[k][j]+=R[a[s-1]][u];}
                if(s+1<n && idx[a[s+1]]<0) {g[k][j]+=S[u][a[s+1]];r[k][j]+=R[u][a[s+1]];}
            }
        }
        for(int k=1;k<m;k++) adjacent[k]=slots[k-1]+1==slots[k];
        for(int mask=1;mask<=full;mask++) {
            int prior=mask&(mask-1);
            count[mask]=count[prior]+1;
            prefixOutput[mask]=prefixOutput[prior]+O[id[__builtin_ctz((unsigned)mask)]];
        }
    }
    double add(int mask,int k,int j) const {
        return fixed[k][j] - wc*(i64(prefixOutput[mask])*P[id[j]]);
    }
    double tail(int mask,int last) const {return dp[size_t(mask)*m+last];}

    bool solve(double gainWeight,double costWeight,double riskWeight,double until,vector<int>& result) {
        wg=gainWeight; wc=costWeight; wr=riskWeight;
        for(int k=0;k<m;k++)for(int j=0;j<m;j++){
            fixed[k][j]=wg*g[k][j]-wr*r[k][j]-wc*charge[k][j];
            edge[k][j]=wg*S[id[k]][id[j]]-wr*R[id[k]][id[j]];
        }
        dp.assign(size_t(full+1)*m,impossible);
        for(int i=0;i<m;i++)dp[size_t(full)*m+i]=0;
        root=impossible;
        for(int mask=full-1;mask>=0;--mask){
            if((mask&255)==0 && elapsed()>=until) return false;
            int k=count[mask], options=eligible[k]&~mask;
            auto* row=dp.data()+size_t(mask)*m;
            double best=impossible;
            while(options){
                int b=options&-options, j=__builtin_ctz((unsigned)b);
                options-=b;
                if((needs[j]&~mask)!=0)continue;
                double future=tail(mask|b,j);
                if(future<=impossible*.5)continue;
                double val=add(mask,k,j)+future;
                if(!adjacent[k]) best=max(best,val);
                else{
                    for(int left=mask;left;left&=left-1){
                        int last=__builtin_ctz((unsigned)left);
                        row[last]=max(row[last],val+edge[last][j]);
                    }
                }
            }
            if(!adjacent[k]){
                if(!mask) root=best;
                else for(int left=mask;left;left&=left-1) row[__builtin_ctz((unsigned)left)]=best;
            }
        }
        if(root<=impossible*.5)return false;
        result=a;
        int mask=0,last=-1;
        for(int k=0;k<m;k++){
            double highest=impossible;
            int at=-1;
            for(int j:possible[k]){
                if((mask&(1<<j)) || (needs[j]&~mask))continue;
                double v=tail(mask|(1<<j),j)+add(mask,k,j)+(adjacent[k]?edge[last][j]:0.);
                if(v>highest){highest=v;at=j;}
            }
            if(at<0)return false;
            result[slots[k]]=id[at];
            mask|=1<<at;last=at;
        }
        return true;
    }
};
}
bool exactSmall(double until) {
    using namespace route_dp;
    if(n>18 || elapsed()>=until)return false;
    vector<int> ident(n);
    iota(ident.begin(),ident.end(),0);
    if(n==1) { consider(ident); return true; }
    Slots w(ident,ident);
    vector<int> x,best;
    Value bv;
    double bestRank=impossible;
    auto accept=[&](const vector<int>& a){
        Value v=route_dp::evaluate(a);
        if(v.cost<=budget && (best.empty() || v.rank()>bestRank)) {
            best=a;bv=v;bestRank=v.rank();consider(best);
        }
        return v;
    };
    double center=max(1.,Qsum+80*(n-1));
    if(!w.solve(1/center,1./budget,.002,until,x))return false;
    Value candidate=accept(x);
    if(candidate.cost>budget){
        if(!w.solve(0,1,0,until,x))return false;
        accept(x);
        double low=1,high=64;
        for(int k=0;k<4;k++){
            double penalty=sqrt(low*high);
            if(!w.solve(1/center,penalty/budget,.002,until,x))return false;
            if(accept(x).cost>budget)low=penalty;
            else high=penalty;
        }
    }
    if(best.empty())return false;
    center=max(1e-10,Qsum+bv.gain);
    if(!w.solve(1/center,1./budget,.002,until,x))return false;
    candidate=accept(x);
    if(candidate.cost<=budget && abs(Qsum+candidate.gain-center)<1e-8 && center>1e-9)return true;
    // The tangent to log(x) is a global upper bound. The same subset table
    // bounds every completion of each DFS prefix, including under the budget.
    i64 base=0;
    for(int j=0;j<n;j++)base+=L0*P[j]+i64(O[j])*D[j];
    double off=log(center)+(Qsum-center)/center-double(base)/budget;
    int visits=0;
    bool expired=false;
    auto dfs=[&](auto&& self,int mask,int last,i64 cost,double accumulated)->void{
        if(expired || cost>budget)return;
        if((++visits&255)==0 && elapsed()>=until){expired=true;return;}
        int k=w.count[mask];
        if(mask==w.full){accept(x);return;}
        double remaining=mask?w.tail(mask,last):w.root;
        if(off+accumulated+remaining<bestRank-1e-11)return;
        for(int j:w.possible[k]){
            int bit=1<<j;
            if((mask&bit) || (w.needs[j]&~mask))continue;
            double val=w.add(mask,k,j)+(k?w.edge[last][j]:0.);
            if(off+accumulated+val+w.tail(mask|bit,j)<bestRank-1e-11)continue;
            x[k]=j;
            self(self,mask|bit,j,cost+i64(w.prefixOutput[mask])*P[j],accumulated+val);
        }
    };
    dfs(dfs,0,-1,base,0);
    return !expired;
}

void windowSearch(vector<int> order,double until) {
    using namespace route_dp;
    if(n<3 || elapsed()>=until)return;
    Value current=route_dp::evaluate(order);
    for(int it=0;elapsed()<until;it++){
        int width=min(n,9+int(rng()%4));
        int mode=it%5;
        vector<int> slots;
        if(mode<=1 || n<=width) {
            int base=rng()%(n-width+1);
            for(int k=0;k<width;k++)slots.push_back(base+k);
        }else{
            // Vary scattered and contiguous fragments. Intervening fixed
            // agents still contribute all their directed edges and token costs.
            vector<char> used(n);
            while(int(slots.size())<width) {
                int base=rng()%n;
                int len=mode==2?1:2+int(rng()%4);
                for(int s=base;s<n && s<base+len && int(slots.size())<width;s++)
                    if(!used[s]) {used[s]=true;slots.push_back(s);}
            }
            sort(slots.begin(),slots.end());
        }
        Slots w(order,slots);
        vector<int> proposal;
        double penalty=current.cost>budget && it%3!=0 ? 100 : 1;
        if(!w.solve(1/max(1e-10,Qsum+current.gain),penalty/budget,.002,until,proposal))break;
        Value v=route_dp::evaluate(proposal);
        if(v.rank()>current.rank()+1e-13){
            order.swap(proposal);current=v;
            if(v.cost<=budget)consider(order);
        }
    }
}
