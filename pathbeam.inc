// Beam nodes fix a prefix and keep the other blocks in their incumbent order.
// Moving a block to the front of that suffix gives an exact complete-route score.
namespace sequence_beam {
struct B {
    int head,tail,length,low,high;
    long long o=0,p=0;
    vector<int> after;
};
struct Node {
    vector<int> route;
    vector<short> degree;
    double gain,risk;
    long long cost;
    uint64_t hash=0;
};
struct Transition {
    int parent,j;
    long long cost;
    double gain,risk,rank;
    uint64_t hash,key;
};
void pass(const vector<int>& incumbent,int span,int width,bool rev,double until) {
    int kpos=0;
    vector<int> ids=incumbent,blockOf(n);
    if(rev)reverse(ids.begin(),ids.end());
    auto weight=[&](int u,int v){return u<0 || v<0?0.:rev?S[v][u]:S[u][v];};
    auto risk=[&](int u,int v){return u<0 || v<0?0.:rev?R[v][u]:R[u][v];};
    auto ev=evaluate(incumbent);
    vector<pair<double,int>> breaks;
    double scale=max(1.,ev.gain+Qsum);
    for(int j=1;j<n;j++)breaks.emplace_back(weight(ids[j-1],ids[j])-.002*scale*risk(ids[j-1],ids[j])+double(rng()%12000)/100,j);
    int m=max(2,n/span);
    vector<int> cuts{0,n};
    if(m<n)nth_element(breaks.begin(),breaks.begin()+m-1,breaks.end());
    for(int j=0;j<m-1;j++)cuts.push_back(breaks[j].second);
    sort(cuts.begin(),cuts.end());
    vector<B> b;
    for(int j=0;j<m;j++){
        int l=cuts[j],r=cuts[j+1];
        B g{ids[l],ids[r-1],r-l,0,n};
        for(int t=l;t<r;t++){
            int u=ids[t];blockOf[u]=j;
            g.low=max(g.low,(rev?n-1-hi[u]:lo[u])-(t-l));
            g.high=min(g.high,(rev?n-1-lo[u]:hi[u])-(t-l));
            g.o+=O[u];g.p+=P[u];
        }
        b.push_back(g);
    }
    vector<short> deg(m);
    for(int j=0;j<m;j++){
        for(int k=cuts[j];k<cuts[j+1];k++){
            auto &next=rev?pred[ids[k]]:succ[ids[k]];
            for(int v:next)if(blockOf[v]!=j)b[j].after.push_back(blockOf[v]);
        }
        auto &edges=b[j].after;sort(edges.begin(),edges.end());edges.erase(unique(edges.begin(),edges.end()),edges.end());
        for(int v:edges)++deg[v];
    }
    vector<uint64_t> salts(m),tails(m);
    for(int j=0;j<m;j++){salts[j]=(uint64_t(rng())<<32)|rng();tails[j]=(uint64_t(rng())<<32)|rng();}
    auto score=[&](double gain,double rr,long long cost){
        return log(max(1e-30,Qsum+gain))-.002*rr-cost/double(budget)-max(0LL,cost-budget)*(18./budget);
    };
    int bestLevel=-1;
    double record=ev.cost<=budget?ev.objective:-1e90;
    Node initial{{},deg,ev.gain,ev.risk,ev.cost};
    initial.route.resize(m);iota(initial.route.begin(),initial.route.end(),0);
    vector<Node> states{initial};
    vector<Transition> moves;
    auto materialize=[&](const Node& src,int level,int j){
        auto seq=src.route;
        rotate(seq.begin()+level,seq.begin()+j,seq.begin()+j+1);
        vector<int> result;result.reserve(n);
        for(int id:seq) result.insert(result.end(),ids.begin()+cuts[id],ids.begin()+cuts[id+1]);
        if(rev)reverse(result.begin(),result.end());
        return result;
    };
    for(int level=0;level<m-1 && elapsed()<until;level++){
        moves.clear();
        int bestP=-1,bestJ=-1;
        for(int pi=0;pi<(int)states.size();pi++){
            const Node& s=states[pi];
            auto &order=s.route;
            int offset=0;
            for(int j=0;j<level;j++)offset+=b[order[j]].length;
            int pos=offset, slack=n,last=level?b[order[level-1]].tail:-1,first=b[order[level]].head;
            long long out=0,price=0;
            for(int j=level;j<m;j++){
                int v=order[j];auto& a=b[v];
                if(!s.degree[v] && offset>=a.low && a.length<=slack){
                    long long nc=s.cost;
                    double ng=s.gain,nr=s.risk;
                    if(j>level){
                        int left=b[order[j-1]].tail,right=j+1<m?b[order[j+1]].head:-1;
                        nc+=(rev?-1LL:1LL)*(a.o*price-out*a.p);
                        ng+=weight(last,a.head)+weight(a.tail,first)+weight(left,right)-weight(last,first)-weight(left,a.head)-weight(a.tail,right);
                        nr+=risk(last,a.head)+risk(a.tail,first)+risk(left,right)-risk(last,first)-risk(left,a.head)-risk(a.tail,right);
                    }
                    double val=score(ng,nr,nc);
                    if(nc<=budget && val>record+1e-12){record=val;bestP=pi;bestJ=j;bestLevel=level;}
                    auto hash=s.hash^salts[v];
                    moves.push_back({pi,j,nc,ng,nr,val,hash,hash^tails[v]});
                }
                slack=min(slack,a.high-pos);
                if(slack==0)break;
                pos+=a.length;out+=a.o;price+=a.p;
            }
        }
        if(bestP>=0)consider(materialize(states[bestP],level,bestJ));
        if(moves.empty())break;
        auto cmp=[](const Transition& a,const Transition& b){return a.rank>b.rank;};
        int cap=min((int)moves.size(),width*6);
        if(cap<(int)moves.size())nth_element(moves.begin(),moves.begin()+cap,moves.end(),cmp);
        sort(moves.begin(),moves.begin()+cap,cmp);
        unordered_set<uint64_t> used;
        vector<Node> fresh;fresh.reserve(width);
        for(int t=0;t<cap && (int)fresh.size()<width;t++){
            auto &a=moves[t];if(!used.insert(a.key).second)continue;
            fresh.push_back(states[a.parent]);Node& s=fresh.back();int v=s.route[a.j];
            rotate(s.route.begin()+level,s.route.begin()+a.j,s.route.begin()+a.j+1);
            for(int z:b[v].after)--s.degree[z];
            s.cost=a.cost;s.gain=a.gain;s.risk=a.risk;s.hash=a.hash;
        }
        states.swap(fresh);
    }
}
}
void pathBeam(double until) {
    static int iter=0;
    while(elapsed()<until-.002){
        int k=iter++;
        int lengths[]={1,1,2,2,4,4,1,1,3,3};
        int h=lengths[k%10];
        int width=clamp(4500*h/max(1,n),8,100);
        auto start=bestRoute.empty()?cheapRoute:bestRoute;
        if(start.empty())break;
        sequence_beam::pass(start,h,width,(k&1)!=0,until);
    }
}
