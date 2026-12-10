// Reorder route fragments within a sliding window. The first unscheduled
// fragment anchors the window. A state consists of the later fragments already
// scheduled and the last emitted fragment, which determines its incoming arc.
namespace ribbon_search {
struct Block {
    int l,r,head,tail,low,high,size,need=0;
    long long out,pin;
};
struct Neighborhood {
    int k,width,states,span,L,H,B;
    route_guided::Search& g;
    vector<Block> blocks;
    vector<int> which;
    vector<double> links;
    vector<int> preLen;
    vector<long long> preOut;
    Neighborhood(route_guided::Search &search,int start,int end,int grain,int reach,int iter):
        k(reach),width(k+1),states(1<<(k-1)),span(end-start),L(start),H(end),g(search),which(n,-1){
        vector<int> cuts{L};
        while(cuts.back()<H){
            int l=cuts.back(),r=min(H,l+grain*2-1);
            int h=l+1+g.pick(r-l);
            if(grain>1 && iter%4!=2){
                for(int z=0;z<3;z++){
                    int m=l+1+g.pick(r-l);
                    if(m==H || (h!=H && g.regret(m)>g.regret(h)))h=m;
                }
            }
            cuts.push_back(h);
        }
        B=cuts.size()-1;preLen.assign(B+1,0);preOut.assign(B+1,0);
        for(int b=0;b<B;b++){
            int l=cuts[b],r=cuts[b+1];
            Block block{l,r,g.a[l],g.a[r-1],0,n,r-l,0,g.cur.op[r]-g.cur.op[l],g.cur.pp[r]-g.cur.pp[l]};
            for(int i=l;i<r;i++){
                int u=g.a[i];which[u]=b;
                block.low=max(block.low,lo[u]-i+l);
                block.high=min(block.high,hi[u]-i+l);
            }
            blocks.push_back(block);
            preLen[b+1]=preLen[b]+block.size;preOut[b+1]=preOut[b]+block.out;
        }
        for(int b=0;b<B;b++)for(int i=blocks[b].l;i<blocks[b].r;i++)for(int v:pred[g.a[i]]){
            int q=which[v];if(q>=0 && q<b && b-q<k)blocks[b].need|=1<<(k-1-b+q);
        }
        links.assign((B+2)*(B+2),0);
        for(int i=-1;i<B;i++)for(int j=0;j<=B;j++){
            int a=i<0?g.a[L-1]:blocks[i].tail,b=j==B?g.a[H]:blocks[j].head;
            links[(i+1)*(B+2)+j]=g.weight(a,b);
        }
    }
    double link(int i,int j)const{return links[(i+1)*(B+2)+j];}
    vector<int> solve(double rate,double until) const {
        int masks=states,full=states-1;
        // The last fragment may lie just before the frontier after several
        // already-taken fragments are skipped. Store it relative to the frontier.
        const int lastCount=2*k;
        int stride=masks*lastCount;
        vector<float> dp(size_t(B+1)*stride,-1e30f);
        vector<unsigned char> parent(dp.size(),255);
        auto index=[&](int p,int mask,int last){return p*stride+mask*lastCount+last-p+k;};
        dp[index(0,0,-1)]=0;
        vector<int> lengths(masks);
        vector<long long> outputs(masks);
        double ref=0; for(int b=0;b<B;b++)ref+=link(b-1,b);
        (void)ref;
        for(int p=0;p<B;p++){
            if(elapsed()>=until)return {};
            int available=min(k,B-p),cap=1<<(available-1);
            for(int m=1;m<cap;m++){
                int i=__builtin_ctz(unsigned(m))+1;
                lengths[m]=lengths[m&(m-1)]+blocks[p+i].size;
                outputs[m]=outputs[m&(m-1)]+blocks[p+i].out;
            }
            for(int m=0;m<cap;m++){
                int mask=m<<1;
                int at=L+preLen[p]+lengths[m];
                long long tokens=preOut[p]+outputs[m];
                const float* cell=&dp[(p*masks+m)*lastCount];
                int viable[24],used=0;
                for(int i=0;i<lastCount;i++)if(cell[i]>-1e25f)viable[used++]=i;
                if(!used)continue;
                for(int todo=((1<<available)-1)^mask;todo;todo&=todo-1){
                    int h=__builtin_ctz(unsigned(todo)),b=p+h;
                    const auto& block=blocks[b];
                    if(at<block.low || at>block.high || ((block.need>>(k-1-h))&~mask))continue;
                    int after=mask|(1<<h),moved=__builtin_ctz(unsigned(~after));
                    int dest=index(p+moved,after>>(moved+1),b);
                    int prev=viable[0];double top=cell[prev]+link(p-k+prev,b);
                    for(int i=1;i<used;i++){
                        int a=viable[i];double score=cell[a]+link(p-k+a,b);
                        if(score>top){top=score;prev=a;}
                    }
                    float v=top-(tokens-g.cur.op[block.l]+g.cur.op[L])*block.pin*rate;
                    if(v>dp[dest]){
                        dp[dest]=v;
                        // Invert the mask transition using the old frontier advance.
                        parent[dest]=prev*8+moved;
                    }
                }
            }
        }
        int last=-1;double high=-1e25;
        for(int b=max(0,B-k);b<B;b++){
            double z=dp[index(B,0,b)]+link(b,B);
            if(z>high){last=b;high=z;}
        }
        if(last<0)return {};
        vector<int> result=g.cur.a;int p=B,m=0,write=H;
        for(int t=0;t<B;t++){
            int encoded=parent[index(p,m,last)];if(encoded==255)return {};
            auto& b=blocks[last];write-=b.size;copy(g.a+b.l,g.a+b.r,result.begin()+write);
            int advance=encoded%8;
            int old=p-advance;
            int bits=(m<<(advance+1))|((1<<advance)-1);
            bits^=1<<(last-old);m=bits>>1;p=old;last=old-k+(encoded/8);
        }
        return result;
    }
};
}
void ribbonSearch(vector<int> path,double until){
    if(n<6||path.empty()||elapsed()>=until-.015)return;
    auto initial=evaluate(path);if(initial.cost>budget)return;
    route_guided::Search g(path);
    int idle=0;
    for(int pass=0;elapsed()<until-.006;pass++){
        int len=min(n,14+g.pick(min(n,90)));if(pass%8==0)len=n;
        int grain=pass%5==0?1:1+g.pick(6);
        int center=g.pick(n);
        for(int j=0;j<5;j++){int c=g.pick(n);if(c && (!center || g.regret(c)>g.regret(center)))center=c;}
        int l=clamp(center-g.pick(len),0,n-len);
        int reach=6+g.pick(2);
        ribbon_search::Neighborhood hood(g,l,l+len,grain,reach,pass);
        if(hood.B<2)continue;
        double rate=g.costRate*(g.cur.cost>.985*budget && pass%3==0?1.8:1.);
        auto alt=hood.solve(rate,until);if(alt.empty())continue;
        auto e=evaluate(alt);
        if(e.structural && e.cost<=budget){
            consider(alt);
            if(alt!=g.cur.a){g.cur=route_search::Route(alt);g.rebuild();idle=0;}
            else ++idle;
        }
        if(idle>=6){g.penalize(max(2,n/35));idle=0;}
        if(pass%120==119 && !bestRoute.empty()){g.cur=route_search::Route(bestRoute);g.rebuild();}
    }
}
