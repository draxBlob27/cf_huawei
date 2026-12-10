// Optimize precedence-preserving crossover between two feasible parent routes.
// Shared directed edges form indivisible blocks. A child may take the first
// remaining block of either parent at every position.
namespace parent_dp {
struct Block {
    int start=0,size=0,head=0,tail=0,low=0,high=0;
    int accumulated=0,price=0;
};
struct Crossover {
    bool reverseOrder;
    vector<int> first,second,inSecond,seqB;
    vector<Block> blocks;
    int count,stride;
    vector<unsigned short> firstUnseen,secondUnseen;
    struct State {
        double value[2]={-1e90,-1e90};
        int previous[2]={-1,-1};
        int length=0,quantity=0;
    };
    vector<State> dp;
    Crossover(vector<int> a,vector<int> b,bool backwards)
        :reverseOrder(backwards),first(move(a)),second(move(b)) {
        if(reverseOrder) {reverse(first.begin(),first.end());reverse(second.begin(),second.end());}
        vector<int> secondPos(n),blockOf(n);
        for(int i=0;i<n;++i) secondPos[second[i]]=i;
        for(int l=0;l<n;) {
            int r=l+1;
            while(r<n && secondPos[first[r]]==secondPos[first[r-1]]+1) ++r;
            Block b;b.start=l;b.size=r-l;b.head=first[l];b.tail=first[r-1];
            b.low=0;b.high=n-b.size;
            for(int t=l;t<r;++t) {
                int u=first[t],off=t-l;blockOf[u]=blocks.size();
                b.low=max(b.low,(reverseOrder?n-1-hi[u]:lo[u])-off);
                b.high=min(b.high,(reverseOrder?n-1-lo[u]:hi[u])-off);
                b.accumulated+=reverseOrder?P[u]:O[u];b.price+=reverseOrder?O[u]:P[u];
            }
            blocks.push_back(b);l=r;
        }
        count=blocks.size();stride=count+1;inSecond.resize(count);
        for(int u:second) if(u==blocks[blockOf[u]].head) {
            inSecond[blockOf[u]]=seqB.size();seqB.push_back(blockOf[u]);
        }
        int total=stride*stride;
        firstUnseen.resize(total);secondUnseen.resize(total);dp.resize(total);
        // U(x,y) contains prefix x of parent A and prefix y of parent B.
        // These tables skip runs already present in the other prefix.
        for(int x=count;x>=0;--x)for(int y=count;y>=0;--y) {
            int z=x*stride+y;
            firstUnseen[z]=x<count && inSecond[x]<y ? firstUnseen[z+stride] : x;
            secondUnseen[z]=y<count && seqB[y]<x ? secondUnseen[z+1] : y;
        }
    }

    vector<int> solve(double gainScale,double costMultiplier,double until) {
        if(count<=1 || elapsed()>=until) return {};
        for(auto& cell:dp) {cell.value[0]=cell.value[1]=-1e90;}
        dp[0].value[0]=dp[0].value[1]=0.;dp[0].length=dp[0].quantity=0;
        double rate=gainScale*costMultiplier/double(budget),top=-1e90;
        int last=-1;
        for(int x=0;x<count;++x) {
            if((x&7)==0 && elapsed()>=until) return {};
            for(int y=0;y<count;++y) {
                int z=x*stride+y;
                State& st=dp[z];
                if(max(st.value[0],st.value[1])<-1e89) continue;
                for(int choice=0;choice<2;++choice) {
                    if(st.value[choice]<-1e89)continue;
                    int id=choice?seqB[y]:x;
                    if(choice && id==x)continue;
                    const auto& b=blocks[id];
                    if(st.length<b.low || st.length>b.high)continue;
                    double score=st.value[choice]-(1LL*st.quantity*b.price)*rate;
                    int nx=x+(choice==0),ny=y+(choice==1),raw=nx*stride+ny;
                    nx=firstUnseen[raw];ny=secondUnseen[raw];
                    int src=2*z+choice;
                    if(nx==count) {if(score>top){top=score;last=src;}continue;}
                    auto& dest=dp[nx*stride+ny];
                    dest.length=st.length+b.size;dest.quantity=st.quantity+b.accumulated;
                    for(int d=0;d<2;++d) {
                        int nextId=d?seqB[ny]:nx;
                        if(d && nextId==nx)continue;
                        int u=b.tail,v=blocks[nextId].head;
                        if(reverseOrder)swap(u,v);
                        double alt=score+S[u][v]-.002*gainScale*R[u][v];
                        if(alt>dest.value[d]) {dest.value[d]=alt;dest.previous[d]=src;}
                    }
                }
            }
        }
        if(last<0)return {};
        vector<int> path;
        while(last>=0) {
            int choice=last%2,z=last/2;
            path.push_back(choice?seqB[z%stride]:z/stride);
            last=dp[z].previous[choice];
        }
        vector<int> result;result.reserve(n);
        for(auto it=path.rbegin();it!=path.rend();++it) {
            const auto& b=blocks[*it];
            result.insert(result.end(),first.begin()+b.start,first.begin()+b.start+b.size);
        }
        if(reverseOrder)reverse(result.begin(),result.end());
        return result;
    }
};

vector<int> cross(const vector<int>& a,const vector<int>& b,double until,bool backwards,int left=-1,int right=0) {
    if(int(a.size())!=n || int(b.size())!=n || a==b || elapsed()>=until) return a;
    auto aEval=evaluate(a),bEval=evaluate(b);
    if(!aEval.structural || !bEval.structural) return a;
    bool bWins=left<0 && bEval.cost<=budget &&
        (aEval.cost>budget || bEval.objective>aEval.objective);
    vector<int> best=bWins?b:a;
    auto ev=bWins?bEval:aEval;
    vector<int> guide;
    if(left>=0) {
        // Restrict the mate to the incumbent's interval. All selected agents can
        // retain the incumbent's order, so this neighborhood always contains it.
        vector<unsigned char> inside(n,0);
        for(int j=left;j<right;++j) inside[a[j]]=1;
        guide=a;
        for(int u:b) if(inside[u])guide[left++]=u;
        if(a==guide)return a;
    }
    Crossover mix(a,guide.empty()?b:guide,backwards);
    const double gainScale=max(1.,Qsum+ev.gain);
    double lower=0.,upper=0.,multiplier=1.;
    for(int it=0;it<6 && elapsed()<until;++it) {
        auto child=mix.solve(gainScale,multiplier,until);
        if(child.empty())break;
        auto v=evaluate(child);
        if(!v.structural) break;
        if(v.cost<=budget) {
            if(ev.cost>budget || v.objective>ev.objective+1e-13) {ev=v;best=move(child);}
            if(lower==0.)break;
            upper=multiplier;
        } else {
            if(ev.cost>budget && v.cost<ev.cost){ev=v;best=move(child);}
            lower=multiplier;
        }
        multiplier=upper?(upper+lower)*.5:multiplier*3.;
    }
    return best;
}
}


// After the parent-wide pass, optimize stretches of varying length. When
// parent routes diverge across the whole instance, a local splice can retain
// high-quality edges before and after the changed stretch.
vector<int> recombinePair(vector<int> base,vector<int> mate,double until) {
    if(base==mate || n<3 || elapsed()>=until) return base;
    auto first=evaluate(base),second=evaluate(mate);
    if(second.structural && second.cost<=budget &&
        (!first.structural || first.cost>budget || second.objective>first.objective)) swap(base,mate);
    for(int t=0;t<2 && elapsed()<until;++t)
        base=parent_dp::cross(base,mate,until,t!=0);
    for(int t=0;t<100 && elapsed()<until-.0002;++t) {
        int cap=max(1,min(n-3,t%3==0?n/2:(t%3==1?n/5:22)));
        int len=min(n,4+int(rng()%cap)),l=rng()%(n-len+1);
        base=parent_dp::cross(base,mate,until,t%2,l,l+len);
    }
    return base;
}

// Cycle through the existing elite pool in a randomized order.
void recombineElite(vector<int> seed,double until) {
    if(seed.empty() || n<3 || elite::pool.size()<2 || elapsed()>=until) return;
    auto best=seed;
    vector<int> idx(elite::pool.size());iota(idx.begin(),idx.end(),0);
    shuffle(idx.begin(),idx.end(),rng);
    const int used=idx.size();
    for(int i=0;i<2*used && elapsed()<until-.001;++i) {
        const auto mate=elite::pool[idx[i%used]].route;
        if(mate==best)continue;
        auto child=recombinePair(best,mate,min(until,elapsed()+.012));
        if(child!=best && !child.empty()) {best=move(child);consider(best);elite::save(best);}
    }
}
