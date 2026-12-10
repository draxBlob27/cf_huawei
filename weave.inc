// Reinsert many fragments at once. The backbone keeps its order while the
// displaced fragments may skip over the next few fragments in their own chain.
namespace weave_search {
using Bits=uint64_t;
struct Block{int l,r,low,high,back=0;Bits deps=0;long long out,pin;};
struct Mix {
    route_guided::Search& g;
    vector<Block> base,free;
    int w,masks,tip,H,N,L,R;
    vector<int> part,idx,preLen;
    vector<long long> preOut;
    explicit Mix(route_guided::Search& search,int pass):g(search),part(n),idx(n){
        w=2+g.pick(2);masks=1<<(w-1);tip=2*w+1;
        int len=pass%3==0?n:min(n,22+g.pick(min(n,155)));
        int mid=g.pick(n);
        for(int z=0;z<3;z++){int i=g.pick(n);if(i && (!mid||g.regret(i)>g.regret(mid)))mid=i;}
        L=clamp(mid-g.pick(len),0,n-len);R=L+len;
        int h=min(40,4+int(sqrt(len))*2);
        vector<int> marked(n);
        for(int t=0;t<h;t++){
            int s=L+g.pick(len),b=pass%4==0?1:1+g.pick(4);
            for(int z=0;z<2;z++){
                int a=L+g.pick(len);
                if(!marked[a] && (marked[s] || (a && (!s || g.regret(a)>g.regret(s)))))s=a;
            }
            for(int z=s;z<min(R,s+b);z++)marked[z]=1;
        }
        for(int i=L;i<R;){
            bool floating=marked[i];int r=i+1;
            int limit=floating?1+g.pick(5):1;
            while(r<R && marked[r]==floating && r-i<limit)++r;
            auto& seq=floating?free:base;
            Block b{i,r,0,n,0,0,g.cur.op[r]-g.cur.op[i],g.cur.pp[r]-g.cur.pp[i]};
            int id=seq.size();
            for(int a=i;a<r;a++){
                int u=g.a[a];part[u]=floating?2:1;idx[u]=id;
                b.low=max(b.low,lo[u]-a+i);b.high=min(b.high,hi[u]-a+i);
            }
            seq.push_back(b);i=r;
        }
        N=base.size();H=free.size();if(H>60)return;
        preLen.assign(H+1,0);preOut.assign(H+1,0);
        for(int i=0;i<H;i++){
            preLen[i+1]=preLen[i]+free[i].r-free[i].l;
            preOut[i+1]=preOut[i]+free[i].out;
        }
        for(int c=1;c<=2;c++)for(auto &b:(c==1?base:free))for(int a=b.l;a<b.r;a++){
            int u=g.a[a];
            for(int x:pred[u])if(part[x] && !(part[x]==c && idx[x]==idx[u])){
                if(part[x]==1)b.back=max(b.back,idx[x]+1);
                else b.deps|=Bits(1)<<idx[x];
            }
        }
    }
    vector<int> solve(double rate,double until){
        if(H>60 || H<2 || N<1)return {};
        int row=(H+1)*masks*tip;
        vector<unsigned char> trace((N+1)*row,255);
        vector<float> dp(row,-1e30f),next(row,-1e30f);
        auto cell=[&](int p,int m,int last){return (p*masks+m)*tip+last;};
        dp[cell(0,0,2*w)]=0;
        long long backOut=0;int backLen=0;
        for(int i=0;i<=N;i++){
            if(elapsed()>=until)return {};
            for(int p=0;p<=H;p++){
                int avail=min(w,H-p),count=1<<max(0,avail-1);
                for(int mask=0;mask<count;mask++){
                    int at=L+backLen+preLen[p];
                    long long output=g.cur.op[L]+backOut+preOut[p];
                    int bits=mask<<1;
                    for(int a=bits;a;a&=a-1){
                        int q=p+__builtin_ctz(unsigned(a));at+=free[q].r-free[q].l;output+=free[q].out;
                    }
                    Bits emitted=(Bits(1)<<p)-1|(Bits(bits)<<p);
                    const auto* old=dp.data()+cell(p,mask,0);
                    int endings[10],jobs[10],used=0;
                    for(int d=0;d<tip;d++)if(old[d]>-1e25f){
                        int v=d==2*w ? (i?g.a[base[i-1].r-1]:g.a[L-1]) : g.a[free[p-w+d].r-1];
                        endings[used]=d;jobs[used++]=v;
                    }
                    if(!used)continue;
                    auto add=[&](const Block& b,bool fixed,int shift,int dest){
                        if(at<b.low || at>b.high || b.back>i || (b.deps&~emitted))return;
                        int from=0,head=g.a[b.l];
                        double top=old[endings[0]]+g.weight(jobs[0],head);
                        for(int e=1;e<used;e++){
                            double val=old[endings[e]]+g.weight(jobs[e],head);
                            if(val>top){top=val;from=e;}
                        }
                        float value=top-rate*((output-g.cur.op[b.l])*b.pin);
                        float &slot=(fixed?next:dp)[dest];
                        if(value>slot){
                            slot=value;trace[(i+fixed)*row+dest]=endings[from]*4+shift;
                        }
                    };
                    if(i<N)add(base[i],true,0,cell(p,mask,2*w));
                    for(int opts=((1<<avail)-1)^bits;opts;opts&=opts-1){
                        int h=__builtin_ctz(unsigned(opts)),b=p+h;
                        int taken=bits|(1<<h),shift=__builtin_ctz(unsigned(~taken));
                        add(free[b],false,shift,cell(p+shift,taken>>(1+shift),w+h-shift));
                    }
                }
            }
            if(i<N){
                backOut+=base[i].out;backLen+=base[i].r-base[i].l;
                dp.swap(next);fill(next.begin(),next.end(),-1e30f);
            }
        }
        int d=-1;double high=-1e25;
        for(int h=0;h<tip;h++){
            int index=cell(H,0,h);if(dp[index]<-1e25f)continue;
            int v=h==2*w?g.a[base.back().r-1]:g.a[free[H-w+h].r-1];
            double z=dp[index]+g.weight(v,g.a[R]);if(z>high){high=z;d=h;}
        }
        if(d<0)return {};
        vector<int> out=g.cur.a;int i=N,p=H,mask=0,write=R;
        while(i||p||mask){
            int encoded=trace[i*row+cell(p,mask,d)];
            if(encoded==255)return {};
            const Block *block;
            if(d==2*w)block=&base[--i];
            else{
                int id=p-w+d,shift=encoded%4;block=&free[id];
                p-=shift;int before=(mask<<(shift+1))|((1<<shift)-1);
                mask=(before^(1<<(id-p)))>>1;
            }
            write-=block->r-block->l;copy(g.a+block->l,g.a+block->r,out.begin()+write);d=encoded/4;
        }
        return out;
    }
};
}
void weaveSearch(vector<int> path,double until){
    if(n<6||path.empty()||elapsed()>=until-.01||evaluate(path).cost>budget)return;
    route_guided::Search g(path);
    int stale=0;
    for(int pass=0;elapsed()<until-.006;pass++){
        weave_search::Mix mix(g,pass);double rate=g.costRate;
        for(int j=0;j<3 && elapsed()<until-.003;j++){
            auto alt=mix.solve(rate,until);if(alt.empty())break;
            auto e=evaluate(alt);if(!e.structural)break;
            if(e.cost<=budget){
                consider(alt);
                if(alt!=g.cur.a){g.cur=route_search::Route(alt);g.rebuild();stale=0;}
                else ++stale;
                break;
            }
            rate*=j?2.5:1.35;
        }
        if(stale>=9){g.penalize(max(2,n/30));stale=0;}
        if(pass%120==119){g.cur=route_search::Route(bestRoute);g.rebuild();}
    }
}
