// Lower bound on the pairwise token-cost regret implied by one directed arc.
namespace priced {
using Cost = long long;
using Word = unsigned long long;
using Bits = array<Word,8>;
constexpr double impossible = 1e15;

struct Cache {
    int stride;
    vector<double> table;
    Cost minimumPairs=0;
    Cache() : stride(n+1), table((n+1)*(n+1),impossible) {
        const auto &data=construction::instance();
        vector<int> id(n),rank(n);
        iota(id.begin(),id.end(),0);
        stable_sort(id.begin(),id.end(),[&](int a,int b) {
            return Cost(O[a])*P[b] < Cost(O[b])*P[a];
        });
        for(int i=0;i<n;i++)rank[id[i]]=i;
        vector<Bits> after(n),before(n);
        int words=(n+63)/64;
        auto set=[&](Bits& bits,int v){bits[rank[v]/64]|=Word(1)<<(rank[v]%64);};
        auto test=[&](const Bits& bits,int v) {return (bits[rank[v]/64]>>(rank[v]%64))&1;};
        for(int i=0;i<n;++i)for(int j=0;j<n;++j)
            if(i!=j && (data.reaches[i][j] || data.latest[i]<=data.earliest[j])) set(after[i],j);
        for(int k=0;k<n;k++)
            for(int i=0;i<n;i++)if(test(after[i],k))
                for(int w=0;w<words;w++)after[i][w]|=after[k][w];
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(test(after[i],j)) set(before[j],i);

        vector<Cost> baseFor(n),sumO(n+1),sumP(n+1);
        vector<Cost> pairBase(n*n);
        const double factor=(Qsum+80.*(n-1))/budget;
        for(int i=0;i<n;i++){
            sumO[i+1]=sumO[i]+O[id[i]];
            sumP[i+1]=sumP[i]+P[id[i]];
            for(int j=0;j<i;j++){
                Cost ij=Cost(O[i])*P[j],ji=Cost(O[j])*P[i];
                Cost best=test(after[i],j)?ij:test(after[j],i)?ji:min(ij,ji);
                pairBase[i*n+j]=pairBase[j*n+i]=best;
                baseFor[i]+=best; baseFor[j]+=best;minimumPairs+=best;
            }
        }
        for(int i=0;i<n;i++){
            if(none_of(before[i].begin(),before[i].end(),[](Word x){return x!=0;}) && data.earliest[i]==0)
                table[n*stride+i]=factor*(Cost(O[i])*(sumP[n]-P[i])-baseFor[i]);
            if(none_of(after[i].begin(),after[i].end(),[](Word x){return x!=0;}) && data.latest[i]==n-1)
                table[i*stride+n]=factor*((sumO[n]-O[i])*P[i]-baseFor[i]);
        }
        // For a free third vertex w, its cheaper orientation is the Smith
        // comparison of w with a single combined job having O[u]+O[v] and
        // P[u]+P[v]. Prefix sums compute all free orientations at once.
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){
            if(i==j || test(after[j],i) ||
               max(data.earliest[i],data.earliest[j]-1)>min(data.latest[i],data.latest[j]-1))continue;
            Bits pre{},post{};
            bool incompatible=false;
            for(int w=0;w<words;w++){
                pre[w]=before[i][w]|before[j][w];
                post[w]=after[i][w]|after[j][w];
                if(pre[w]&post[w]){incompatible=true;break;}
            }
            if(incompatible)continue;
            pre[rank[i]/64]&=~(Word(1)<<(rank[i]%64));
            post[rank[j]/64]&=~(Word(1)<<(rank[j]%64));
            Cost out=O[i]+O[j],price=P[i]+P[j];
            int l=0,h=n;
            while(l<h){
                int k=(l+h)/2,v=id[k];
                if(Cost(O[v])*price <= out*P[v])l=k+1;
                else h=k;
            }
            Cost pair=pairBase[i*n+j];
            Cost regret=Cost(O[i])*P[j]-pair
                       +sumO[l]*price+(sumP[n]-sumP[l])*out
                       -min(Cost(O[i])*price,out*P[i])-min(Cost(O[j])*price,out*P[j])
                       -(baseFor[i]+baseFor[j]-2*pair);
            for(int w=0;w<words;w++){
                int count=l-64*w;
                Word cheapBefore=count<=0 ? 0 : count>=64 ? ~Word(0) : (Word(1)<<count)-1;
                // Flip the cheaply estimated orientation when precedence or
                // disjoint windows force this vertex to the other side.
                for(Word x=pre[w]&~cheapBefore;x;x&=x-1){
                    int v=id[64*w+__builtin_ctzll(x)];
                    regret+=Cost(O[v])*price-out*P[v];
                }
                for(Word x=post[w]&cheapBefore;x;x&=x-1){
                    int v=id[64*w+__builtin_ctzll(x)];
                    regret+=out*P[v]-Cost(O[v])*price;
                }
            }
            table[i*stride+j]=factor*regret;
        }
    }
};

const Cache& cache(){static Cache c;return c;}
double edge(int u,int v){const auto& c=cache();return c.table[u*c.stride+v];}
}
