// Start from the cheapest valid schedule and gradually reduce the token-cost
// multiplier. Record intermediate solutions at their actual contest score.
void costContinuation(double until){
    if(cheapRoute.empty()||n<3||elapsed()>=until)return;
    route_guided::Search g(cheapRoute);
    systematic::Scan scanner;
    double base=g.costRate;
    for(double factor:{6.,2.6,1.45,1.,.80}){
        g.costRate=base*factor;
        for(int step=0;step<7 && elapsed()<until-.010;step++){
            if(!scanner.pass(g,until))break;
            consider(g.cur.a);
        }
        if(elapsed()>=until-.010)break;
    }
}
