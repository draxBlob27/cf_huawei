// Move job B to A's slot, then insert displaced A into any legal gap. After
// the intermediate swap only A can be out of order. Scanning A's insertion
// interval prices both moves together, including their exact token-cost change.
namespace ejection {
struct Move {int i,j,p;double value=0;};
struct Search {
    route_guided::Search g;
    vector<int> prevTight,nextTight;
    vector<vector<double>> insert;
    vector<vector<int>> promising;
    int s=n+1;
    explicit Search(const vector<int>& path):g(path),prevTight(n+1),nextTight(n+1),
        insert(n,vector<double>(n+1)),promising(n){}
    void prepare(double rate,int pass){
        int a=-1;
        for(int k=0;k<n;k++){prevTight[k]=a;if(hi[g.a[k]]==k)a=k;}prevTight[n]=a;
        a=n;
        for(int k=n-1;k>=0;k--){nextTight[k]=a;if(lo[g.a[k]]==k)a=k;}
        for(int i=0;i<n;i++){
            int u=g.a[i];
            for(int k=0;k<=n;k++){
                double e=g.weight(g.a[k-1],u)+g.weight(u,g.a[k])-g.prevEdge[k];
                insert[i][k]=e-rate*(g.cur.op[k]*P[u]-g.cur.pp[k]*O[u]);
            }
            vector<pair<double,int>> ranks;
            for(int j=max(0,lo[u]-1);j<=min(n-1,hi[u]+1);j++)if(i!=j){
                int left=g.a[j-1],right=g.a[j+1];
                double substitution=g.weight(left,u)+g.weight(u,right)-g.prevEdge[j]-g.prevEdge[j+1];
                long long dc=(g.cur.op[j]-g.cur.op[i])*P[u]-(g.cur.pp[j]-g.cur.pp[i])*O[u];
                double value=substitution-rate*dc-abs(j-i)*(pass%3==0?65.:20.)/n;
                ranks.emplace_back(-value+g.pick(1000)*.013,j);
            }
            int k=min((int)ranks.size(),n>250?25:45);
            partial_sort(ranks.begin(),ranks.begin()+k,ranks.end());promising[i].clear();
            for(int h=0;h<k;h++)promising[i].push_back(ranks[h].second);
        }
    }
    void inspect(int i,int j,double rate,Move& best){
        const auto* a=g.a;auto& c=g.cur;int A=a[i],B=a[j];
        if(abs(i-j)<=1)return;
        int low=lo[A],high=hi[A];
        for(int u:pred[B])if(u!=A && c.pos[u]>=i)return;
        for(int u:succ[B])if(u!=A && c.pos[u]<=i)return;
        for(int u:pred[A]){int q=u==B?i:c.pos[u];low=max(low,q+(q<j));}
        for(int u:succ[A]){int q=u==B?i:c.pos[u];high=min(high,q-(q>j));}
        if(low>high)return;
        int tight=prevTight[j];
        if(tight==i)tight=prevTight[i];
        low=max(low,tight+1);tight=nextTight[j];
        if(tight==i)tight=nextTight[i];
        high=min(high,tight-1);
        if(low>high)return;
        int l=min(i,j),r=max(i,j),x=a[l],y=a[r];
        long long o=c.op[r]-c.op[l+1],pin=c.pp[r]-c.pp[l+1];
        long long swapCost=1LL*O[y]*P[x]-1LL*O[x]*P[y]+(O[y]-O[x])*pin+(P[x]-P[y])*o;
        auto job=[&](int k){return k==i?B:k==j?A:a[k];};
        double swapEdge=g.weight(a[i-1],B)+g.weight(B,a[i+1])+g.weight(a[j-1],A)+g.weight(A,a[j+1])
            -g.prevEdge[i]-g.prevEdge[i+1]-g.prevEdge[j]-g.prevEdge[j+1];
        double remove=g.weight(a[j-1],a[j+1])-g.weight(a[j-1],A)-g.weight(A,a[j+1]);
        long long headroom=budget-c.cost;
        // Ordinary gaps keep both original endpoints. Swapping A and B
        // changes the prefix term by a constant between their original slots.
        for(int p=low;p<=high;p++){
            int shift=p<=i && i<j?1:(j<i && i<=p?-1:0);
            int at=i+shift;
            if(at<lo[B] || at>hi[B])continue;
            long long dc=swapCost;double d=swapEdge;
            if(p!=j){
                int k=p+(p>j);
                int side=(p<j?1:-1);
                int zl=p<j?k:j+1,zh=p<j?j:k;
                long long oo=c.op[zh]-c.op[zl]+(shift?(O[B]-O[A]):0);
                long long pp=c.pp[zh]-c.pp[zl]+(shift?(P[B]-P[A]):0);
                dc+=side*(O[A]*pp-P[A]*oo);
                if(dc>headroom)continue;
                if(k==i || k==i+1){
                    d+=remove+g.weight(job(k-1),A)+g.weight(A,job(k))-g.weight(job(k-1),job(k));
                }else{
                    // Undo the prefix price included in the cached insertion score.
                    d+=remove+insert[i][k]+rate*(c.op[k]*P[A]-c.pp[k]*O[A]);
                }
            }else if(dc>headroom)continue;
            double v=d-rate*dc;
            if(v>best.value+1e-8)best={i,j,p,v};
        }
    }
    int pass(int round,double until){
        double rate=g.costRate*(g.cur.cost>.99*budget && round%5==3?1.75:1.);
        prepare(rate,round);
        shuffle(g.permutation.begin(),g.permutation.end(),rng);
        Move best{};
        for(int j:g.permutation){
            for(int i:promising[j])inspect(i,j,rate,best);
            if(elapsed()>=until || best.value>8.+(round%3)*6)break;
        }
        if(best.value<=1e-7)return 0;
        auto order=g.cur.a;
        swap(order[best.i],order[best.j]);
        int j=best.j,p=best.p;
        if(p<j)rotate(order.begin()+p,order.begin()+j,order.begin()+j+1);
        if(p>j)rotate(order.begin()+j,order.begin()+j+1,order.begin()+p+1);
        auto e=evaluate(order);
        if(!e.structural || e.cost>budget)return 0;
        consider(order);g.cur=route_search::Route(order);g.rebuild();return 1;
    }
};
}
void ejectSearch(vector<int> order,double until){
    if(n<5 || order.empty() || elapsed()>=until-.01 || evaluate(order).cost>budget)return;
    ejection::Search search(order);int idle=0;
    for(int r=0;elapsed()<until-.008;r++){
        if(!search.pass(r,until)){
            search.g.penalize(max(2,n/28));
            if(++idle%12==0){search.g.cur=route_search::Route(bestRoute);search.g.rebuild();}
        }
    }
}
