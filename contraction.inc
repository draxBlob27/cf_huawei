// Build a path cover inside a feasible schedule. Joining two paths removes both
// from the schedule and tries every legal gap for their concatenation. Locked
// arcs persist while subsequent joins can relocate the whole path.
namespace contraction {
struct Block {
    vector<int> jobs;
    int low,high;
    long long out,pin;
};
struct Arc {int x,y;double rank;};
struct Build {
    const vector<int>& original;
    vector<Block> blocks;
    vector<int> order,owner,where,remainder;
    vector<long long> prefixO,prefixP;
    vector<double> weights;
    double scale,rate;
    long long cost;
    int s=n+1;
    Build(const vector<int>& route,double center,double multiplier):original(route),blocks(n),order(route),owner(n),where(n),
        weights((n+1)*(n+1)),scale(center),rate(center*multiplier/budget),cost(evaluate(route).cost) {
        for(int i=0;i<n;i++) {
            owner[i]=i;where[route[i]]=i;blocks[i]={{i},lo[i],hi[i],O[i],P[i]};
            for(int j=0;j<n;j++)weights[i*s+j]=S[i][j]-.002*scale*R[i][j];
        }
    }
    double edge(int a,int b)const{return weights[a*s+b];}
    int head(int id)const{return id<0?n:blocks[id].jobs.front();}
    int tail(int id)const{return id<0?n:blocks[id].jobs.back();}
    vector<int> expand()const{
        vector<int> path;path.reserve(n);
        for(int id:order)path.insert(path.end(),blocks[id].jobs.begin(),blocks[id].jobs.end());
        return path;
    }
    bool join(int x,int y,int maxSize,double tolerance){
        int a=owner[x],b=owner[y];
        if(a==b || tail(a)!=x || head(b)!=y)return false;
        auto& A=blocks[a];auto& B=blocks[b];
        int ha=A.jobs.size(),hb=B.jobs.size(),H=ha+hb;
        if(H>maxSize)return false;
        int low=max(A.low,B.low-ha),high=min(A.high,B.high-ha);
        if(low>high)return false;
        int ia=where[a],ib=where[b];
        int left=0,right=(int)order.size()-2;
        auto remaining=[&](int id){int i=where[id];return i-(ia<i)-(ib<i);};
        for(int h=0;h<2;h++){
            auto& part=h?B:A;
            for(int job:part.jobs){
                for(int v:pred[job]){
                    int t=owner[v];if(t==b && !h)return false;
                    if(t!=a && t!=b)left=max(left,remaining(t)+1);
                }
                for(int v:succ[job]){
                    int t=owner[v];if(t!=a && t!=b)right=min(right,remaining(t));
                }
            }
        }
        if(left>right)return false;
        remainder.clear();prefixO.clear();prefixP.clear();
        long long oo=0,pp=0,oldPair=0,removedCost=0;
        int pos=0;
        for(int id:order){
            const auto& block=blocks[id];
            if(id==a || id==b){
                // Old pair contributions are recomputed below using the costs
                // of placing each removed block at its original cut.
                continue;
            }
            int ix=remainder.size();
            if(pos<block.low)right=min(right,ix);
            if(pos+H>block.high)left=max(left,ix+1);
            prefixO.push_back(oo);prefixP.push_back(pp);
            oo+=block.out;pp+=block.pin;pos+=block.jobs.size();remainder.push_back(id);
        }
        if(left>right)return false;
        prefixO.push_back(oo);prefixP.push_back(pp);
        for(int id:{a,b}){
            const auto& v=blocks[id];
            int j=remaining(id);
            removedCost+=prefixO[j]*v.pin+v.out*(pp-prefixP[j]);
        }
        oldPair=ia<ib?A.out*B.pin:B.out*A.pin;
        long long fixed=A.out*B.pin-oldPair-removedCost;
        long long out=A.out+B.out,pin=A.pin+B.pin;
        int m=order.size();
        auto at=[&](int i){return i<0||i==m?-1:order[i];};
        auto oldEdge=[&](int j){return edge(tail(at(j-1)),head(at(j)));};
        int first=min(ia,ib),second=max(ia,ib);
        double dg=edge(x,y);
        dg-=oldEdge(first)+oldEdge(first+1)+oldEdge(second+1);
        if(second==first+1)dg+=edge(tail(at(first-1)),head(at(second+1)));
        else dg+=edge(tail(at(first-1)),head(at(first+1)))+edge(tail(at(second-1)),head(at(second+1)))-oldEdge(second);
        double best=-1e100;int cut=-1;long long bestCost=cost;pos=0;
        for(int j=0;j<=right;j++){
            if(pos>high)break;
            if(j>=left && pos>=low){
                long long dc=fixed+prefixO[j]*pin+out*(pp-prefixP[j]);
                long long nc=cost+dc;
                if(nc<=budget || (cost>budget && nc<=cost)){
                    int p=j?tail(remainder[j-1]):n,q=j<(int)remainder.size()?head(remainder[j]):n;
                    double delta=dg+edge(p,head(a))+edge(tail(b),q)-edge(p,q)-dc*rate;
                    if(delta>best){best=delta;cut=j;bestCost=nc;}
                }
            }
            if(j<(int)remainder.size())pos+=blocks[remainder[j]].jobs.size();
        }
        if(cut<0 || best< -tolerance)return false;
        for(int v:B.jobs)owner[v]=a;
        A.jobs.insert(A.jobs.end(),B.jobs.begin(),B.jobs.end());A.out=out;A.pin=pin;A.low=low;A.high=high;
        remainder.insert(remainder.begin()+cut,a);order.swap(remainder);
        for(int i=0;i<(int)order.size();i++)where[order[i]]=i;
        cost=bestCost;
        return true;
    }
    void run(double until,int round){
        const auto& d=construction::instance();
        vector<Arc> arcs;
        vector<double> row(n,-1e50),col(n,-1e50);
        for(int u=0;u<n;u++)for(int v=0;v<n;v++){
            double price=priced::edge(u,v);
            if(price>=priced::impossible)continue;
            double value=edge(u,v)-price*(round%3==0?.6:1.2)
                         -(round%2?95.:35.)*abs(where[u]-where[v])/n;
            arcs.push_back({u,v,value});row[u]=max(row[u],value);col[v]=max(col[v],value);
        }
        double noise=round%3==0?3.:round%3==1?12.:27.;
        for(auto& a:arcs)a.rank-=.45*(row[a.x]+col[a.y])-noise*double(rng())/rng.max();
        sort(arcs.begin(),arcs.end(),[](const Arc& a,const Arc& b){return a.rank>b.rank;});
        int kept=0,checked=0;int limit=clamp((int)sqrt(n)*2,6,32);
        for(auto& a:arcs){
            if((++checked&127)==0 && elapsed()>=until)break;
            double allow=(round%4==3?85.:round%4==2?35.:round%4==1?8.:.02);
            if(join(a.x,a.y,limit,allow)){
                ++kept;
                if(kept%5==0 || (int)order.size()<8)consider(expand());
            }
        }
        consider(expand());
    }
};
}
void contractSeeds(double until){
    if(cheapRoute.empty() || n<5 || elapsed()>=until-.006)return;
    vector<int> start=cheapRoute;
    for(int r=0;elapsed()<until-.012;r++){
        auto e=evaluate(start);
        double center=max(1.,Qsum+e.gain);
        contraction::Build b(start,center,r%4==2?1.9:1.);
        b.run(until,r);
        start=(r%3==1 || bestRoute.empty())?cheapRoute:bestRoute;
    }
}
