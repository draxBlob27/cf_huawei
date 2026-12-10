#include <bits/stdc++.h>
#ifdef WITH_CPU
#ifdef _WIN32
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>
#undef near
#undef far
#endif
#endif
using namespace std;
int n;
long long budget,L0;
vector<int> O,P,D,lo,hi;
vector<vector<int>> pred,succ;
vector<vector<double>> S,R;
double Qsum;
mt19937 rng(227341021);
const auto started = chrono::steady_clock::now();
#ifdef WITH_CPU
#include "runtime.inc"
#else
double elapsed() {
    return chrono::duration<double>(chrono::steady_clock::now()-started).count();
}
#endif
#ifndef SEARCH_SECONDS
#define SEARCH_SECONDS 4.65
#endif
const double deadline = SEARCH_SECONDS;
struct Evaluation {
    long long cost=0;
    double gain=0, risk=0, objective=-1e100;
    bool structural=false;
};
Evaluation evaluate(const vector<int>& route) {
    Evaluation e;
    if ((int)route.size()!=n) return e;
    vector<int> pos(n,-1);
    long long tokens=L0;
    for(int i=0;i<n;i++){
        int v=route[i];
        if(v<0 || v>=n || i<lo[v] || i>hi[v] || pos[v]!=-1) return e;
        pos[v]=i;
        for(int u:pred[v]) if(pos[u]<0) return e;
        e.cost+=tokens*P[v]+1LL*O[v]*D[v];
        tokens+=O[v];
        if(i){ e.gain+=S[route[i-1]][v]; e.risk+=R[route[i-1]][v]; }
    }
    e.structural=true;
    e.objective=log(max(1e-200,Qsum+e.gain)) - e.cost/double(budget) - 0.002*e.risk;
    return e;
}
vector<int> bestRoute,cheapRoute;
double bestValue=-1e100;
long long cheapCost=LLONG_MAX;
vector<int> runBest; double runValue=-1e100; bool recordRun=false;
void consider(const vector<int>& order) {
    auto e=evaluate(order);
    if(!e.structural) return;
    if(recordRun && e.cost<=budget && e.objective>runValue){runValue=e.objective;runBest=order;}
    if(e.cost<cheapCost){cheapCost=e.cost;cheapRoute=order;}
    if(e.cost<=budget && e.objective>bestValue){bestValue=e.objective;bestRoute=order;}
}
#include "construct.inc"
#ifdef WITH_PRICED
#include "priced.inc"
#endif
#ifdef WITH_SEARCH
#include "search.inc"
#endif
#ifdef WITH_EXACT
#include "exact.inc"
#endif
#ifdef WITH_MERGE
#include "merge.inc"
#endif
#ifdef WITH_ASSIGN
#include "assignment.inc"
#endif
#ifdef WITH_BEAM
#include "beam.inc"
#endif
#ifdef WITH_BAND
#include "band.inc"
#endif
#ifdef WITH_FRAG
#include "fragments.inc"
#endif
#ifdef WITH_REPAIR
#include "repair.inc"
#endif
#ifdef WITH_ELITE
#include "elite.inc"
#endif
#ifdef WITH_SLOTS
#include "slots.inc"
#endif
#ifdef WITH_PATHBEAM
#include "pathbeam.inc"
#endif
#ifdef WITH_ARCPATCH
#include "arcpatch.inc"
#endif
#ifdef WITH_MULTICUT
#include "multicut.inc"
#endif
#ifdef WITH_GUIDED
#include "guided.inc"
#endif
#ifdef WITH_PAIR
#include "pair.inc"
#endif
#ifdef WITH_SOP
#include "sop.inc"
#endif
#ifdef WITH_CONTINUATION
#include "continuation.inc"
#endif
#ifdef WITH_DENSITY
#include "density.inc"
#endif
#ifdef WITH_FRONTIER
#include "frontier.inc"
#endif
#ifdef WITH_STRUCTURE
#include "structure.inc"
#endif
#include "input.inc"
#ifdef WITH_SOFT
#include "oscillate.inc"
#endif
#ifdef WITH_HYBRID
#include "hybrid.inc"
#endif
#ifdef WITH_EVOLVE
#include "evolve.inc"
#endif
int main(){
    Input input;n=int(input.integer());if(n<=0)return 0;L0=input.integer();budget=input.integer();
    O.resize(n);P.resize(n);D.resize(n);lo.resize(n);hi.resize(n);
    S.assign(n,vector<double>(n));R=S;pred.resize(n);succ.resize(n);
    for(int i=0;i<n;i++){Qsum+=input.decimal();O[i]=input.integer();P[i]=input.integer();D[i]=input.integer();}
    for(auto& row:S)for(double &x:row)x=input.decimal();
    for(auto& row:R)for(double &x:row)x=input.decimal();
    int m=input.integer();for(int i=0;i<m;i++){
        int a=int(input.integer())-1,b=int(input.integer())-1;succ[a].push_back(b);pred[b].push_back(a);
    }
    for(int i=0;i<n;i++){lo[i]=int(input.integer())-1;hi[i]=int(input.integer())-1;}
    vector<int> id(n);iota(id.begin(),id.end(),0);consider(id);
    reverse(id.begin(),id.end());consider(id);
    consider(construct(0));
    consider(construct(1));
    for(int k=2;k<14 && elapsed()<deadline*.12;k++)consider(construct(k));
    for(int k=14;cheapRoute.empty() && elapsed()<deadline-.15;k++)consider(construct(k));
    if(n<=9){
        sort(id.begin(),id.end());
        do{consider(id);}while(next_permutation(id.begin(),id.end()));
    }else{
#ifdef WITH_EXACT
        if(n<=18 && exactSmall(min(deadline*.32,elapsed()+deadline*.27))) goto output;
#endif
#ifdef WITH_FRONTIER
        if(frontierImprove(min(deadline*.22,elapsed()+.14)))goto output;
#endif
#ifdef WITH_ASSIGN
        assignmentSeeds(min(deadline*.25,elapsed()+deadline*.10));
#endif
#ifdef WITH_DENSITY
        densitySeeds(min(deadline*.24,elapsed()+.055));
#endif
#ifdef WITH_STRUCTURE
        structureSeeds(min(deadline*.25,elapsed()+.14));
#endif
#ifdef WITH_BEAM
        beamSeeds(min(deadline*.25,elapsed()+.12));
#endif
        for(int k=14;k<48 && elapsed()<deadline*.15;k++) {
            auto seed=construct(k);consider(seed);
#ifdef WITH_ELITE
            elite::save(seed);
#endif
        }
        for(int epoch=0;elapsed()<deadline-.012;epoch++){
            auto route=bestRoute.empty()?cheapRoute:bestRoute;
            if(route.empty()){consider(construct(epoch));continue;}
#ifdef WITH_ELITE
            if(epoch%4==2) route=elite::child(route);
            if(epoch%6==4 && elite::pool.size()>1) route=elite::pool[rng()%elite::pool.size()].route;
            recordRun=true;runBest.clear();runValue=-1e100;
            consider(route);
#endif
#ifdef WITH_SEARCH
            improve(route,min(deadline,elapsed()+deadline*(epoch==0?.23:.084)));
#endif
#ifdef WITH_ELITE
            if(!runBest.empty()){elite::save(runBest);route=runBest;}
#else
            route=bestRoute.empty()?cheapRoute:bestRoute;
#endif
#ifdef WITH_GUIDED
#ifdef WITH_SOP
            if(epoch%3==0)guidedSearch(route,min(deadline,elapsed()+deadline*.065));
            if(!runBest.empty())route=runBest;
            systematicSearch(route,min(deadline,elapsed()+deadline*(epoch==0?.14:.11)));
#else
            guidedSearch(route,min(deadline,elapsed()+deadline*.12));
#endif
#endif
#ifdef WITH_PATHBEAM
            pathBeam(min(deadline,elapsed()+deadline*.075));
#endif
#ifdef WITH_SLOTS
            if(epoch%2==0)assignSlots(bestRoute.empty()?cheapRoute:bestRoute,min(deadline,elapsed()+deadline*.025));
#endif
#ifdef WITH_ARCPATCH
            if(epoch%4==0 && !bestRoute.empty())arcPatches(bestRoute,min(deadline,elapsed()+deadline*.028));
#endif
#ifdef WITH_BAND
            if(epoch%3==0)bandSearch(bestRoute.empty()?cheapRoute:bestRoute,min(deadline,elapsed()+deadline*.020));
#endif
#ifdef WITH_REPAIR
            if(epoch%3==1)repairSearch(bestRoute.empty()?cheapRoute:bestRoute,min(deadline,elapsed()+deadline*.032));
#endif
#ifdef WITH_FRAG
            if(epoch%3==2)fragmentImprove(bestRoute.empty()?cheapRoute:bestRoute,min(deadline,elapsed()+deadline*.025));
#endif
#ifdef WITH_MERGE
            if(epoch%3==1)interleave(route,min(deadline,elapsed()+deadline*.014));
#endif
#ifdef WITH_EXACT
            if(epoch%4==0 && n<=100 && !bestRoute.empty())windowSearch(bestRoute,min(deadline,elapsed()+deadline*.020));
#endif
#ifdef WITH_ELITE
            recordRun=false;if(!runBest.empty())elite::save(runBest);
#endif
        }
    }
    output:
    auto &result=bestRoute.empty()?cheapRoute:bestRoute;
    if(result.empty())result=id;
    for(int i=0;i<n;i++) cout<<result[i]+1<<(i+1==n?'\n':' ');
}
