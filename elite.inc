// Maintain distinct local optima to mix paths from different starting routes.
namespace elite {
struct Entry { vector<int> route, next; double quality; };
vector<Entry> pool;
void save(const vector<int>& path) {
    auto e=evaluate(path);
    if(!e.structural || e.cost>budget)return;
    vector<int> next(n,n);
    for(int k=1;k<n;k++)next[path[k-1]]=path[k];
    int near=-1,match=-1;
    for(int k=0;k<(int)pool.size();k++){
        int same=0;for(int i=0;i<n;i++)same+=next[i]==pool[k].next[i];
        if(same>match){match=same;near=k;}
    }
    if(match*100>=n*83){
        if(e.objective<=pool[near].quality)return;
    }else if(pool.size()<8){
        pool.push_back({path,move(next),e.objective});return;
    }else {
        near=min_element(pool.begin(),pool.end(),[](const Entry& a,const Entry& b){return a.quality<b.quality;})-pool.begin();
        if(e.objective<=pool[near].quality)return;
    }
    pool[near]={path,move(next),e.objective};
}
vector<int> child(const vector<int>& first){
    if(pool.size()<2)return first;
    const Entry& other=pool[rng()%pool.size()];
    auto route=first;
    vector<int> pos(n),target(n);
    for(int i=0;i<n;i++){pos[route[i]]=i;target[other.route[i]]=i;}
    // Place one contiguous stretch in the second parent's relative order.
    // Inserting an available job forward never inverts a precedence shared by both.
    int left=rng()%n, size=2+rng()%max(2,n/2);
    vector<int> order(n);iota(order.begin(),order.end(),0);
    if(rng()%2) reverse(order.begin(),order.end());
    for(int i:order){
        int j=(left+i)%n;
        if(i>=size)continue;
        int u=other.route[j], at=pos[u];
        int after=j?pos[other.route[j-1]]+1:0;
        if(after>=at)continue;
        after=max(after,lo[u]);
        for(int v:pred[u])after=max(after,pos[v]+1);
        for(int k=at-1;k>=after;k--)if(hi[route[k]]==k){after=k+1;break;}
        if(after>=at)continue;
        rotate(route.begin()+after,route.begin()+at,route.begin()+at+1);
        for(int k=after;k<=at;k++)pos[route[k]]=k;
    }
    return route;
}
}
