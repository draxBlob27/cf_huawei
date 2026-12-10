// Simultaneously reassign independent nonadjacent, equally sized path segments.
void assignSlots(vector<int> route,double until){
    auto cur=evaluate(route);if(!cur.structural)return;
    vector<int> pos(n),prefO(n+1),sufP(n+1),order(n),chosen,blocked(n);
    iota(order.begin(),order.end(),0);
    auto quality=[&](int a,int b){return a<0||b>=n?0.:S[a][b]-.002*(Qsum+cur.gain)*R[a][b];};
    int stamp=0;
    for(int it=0;elapsed()<until-.001;it++){
        int h=it%4==2?2:(it%4==3?3:1);if(h>=n)return;
        for(int i=0;i<n;i++){pos[route[i]]=i;prefO[i+1]=prefO[i]+O[route[i]];}
        for(int i=n-1;i>=0;i--)sufP[i]=sufP[i+1]+P[route[i]];
        shuffle(order.begin(),order.end(),rng);chosen.clear();++stamp;
        for(int i:order){
            if(i+h>n)continue;
            bool ok=true;
            for(int p=i;p<i+h;p++)if(blocked[p]==stamp){ok=false;break;}
            if(!ok)continue;
            chosen.push_back(i);
            for(int p=max(0,i-1);p<min(n,i+h+1);p++)blocked[p]=stamp;
            for(int p=i;p<i+h;p++){
                for(int u:pred[route[p]])blocked[pos[u]]=stamp;
                for(int u:succ[route[p]])blocked[pos[u]]=stamp;
            }
            if(chosen.size()==85)break;
        }
        int k=chosen.size();if(k<2)continue;
        vector<vector<double>> weights(k,vector<double>(k,1e20));
        double price=(cur.cost>budget?30.:1.)*max(1.,Qsum+cur.gain)/budget;
        for(int a=0;a<k;a++){
            int s=chosen[a],lower=0,upper=n-h;
            int out=prefO[s+h]-prefO[s],pin=sufP[s]-sufP[s+h];
            for(int j=0;j<h;j++){
                int v=route[s+j];lower=max(lower,lo[v]-j);upper=min(upper,hi[v]-j);
                for(int t:pred[v])if(pos[t]<s)lower=max(lower,pos[t]+1-j);
                for(int t:succ[v])if(pos[t]>=s+h)upper=min(upper,pos[t]-1-j);
            }
            for(int b=0;b<k;b++){
                int d=chosen[b];if(d<lower || d>upper)continue;
                double c=price*(1LL*pin*prefO[d]+1LL*out*sufP[d+h]);
                weights[a][b]=c-quality(d?route[d-1]:-1,route[s])-quality(route[s+h-1],d+h<n?route[d+h]:n);
            }
        }
        auto moves=assignment_search::cycleCover(weights,until);
        if(moves.empty())break;
        auto next=route;
        for(int j=0;j<k;j++)copy_n(route.begin()+chosen[j],h,next.begin()+chosen[moves[j]]);
        auto e=evaluate(next);
        auto improves=[&](const Evaluation& v){return v.structural && (cur.cost>budget?v.cost<cur.cost:v.cost<=budget && v.objective>cur.objective+1e-12);};
        if(improves(e)){route=move(next);cur=e;consider(route);continue;}
        // The bipartite matching decomposes into independent permutations of slots.
        // Even when their joint cost exceeds budget, individual cycles may improve.
        vector<bool> seen(k);
        for(int j=0;j<k;j++)if(!seen[j] && moves[j]!=j){
            next=route;
            int p=j;
            do{seen[p]=true;copy_n(route.begin()+chosen[p],h,next.begin()+chosen[moves[p]]);p=moves[p];}while(p!=j);
            e=evaluate(next);if(improves(e)){route=move(next);cur=e;consider(route);}
        }
    }
}
