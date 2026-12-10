import random,sys
from pathlib import Path
def gen(n,kind,seed):
    r=random.Random(seed);perm=list(range(n));r.shuffle(perm)
    O=[r.randint(1,300) for i in perm];P=[r.randint(1,100) for i in perm];D=[r.randint(1,100) for i in perm];Q=[r.randint(10,80) for i in perm];L=800
    if kind=='cost':perm.sort(key=lambda x: O[x]/P[x]+r.uniform(-0.4,0.4))
    groups=[r.randrange(8) for _ in perm]
    constraints=set()
    radius={'tight':4,'structured':n//4,'cost':n,'open':n,'mixed':n//3}[kind]
    windows=[None]*n
    for i,x in enumerate(perm):
        windows[x]=(max(0,i-r.randint(0,radius)),min(n-1,i+r.randint(0,radius)))
        if kind=='open':windows[x]=(0,n-1)
        if kind in ('tight','structured','mixed'):
            for k in range(r.randint(0,5)):
                if i: constraints.add((perm[r.randrange(i)],x))
    ctx=L;cost=0
    for x in perm:cost+=ctx*P[x]+D[x]*O[x];ctx+=O[x]
    edges=set(zip(perm,perm[1:]))
    B=int(cost*({'cost':1.002,'tight':1.015,'mixed':1.05,'structured':1.08,'open':1.8}[kind]))+1
    name=Path(sys.argv[1])/f'{kind}-{n}-{seed}.in'
    with name.open('w') as f:
        def line(*xs):print(*xs,file=f)
        line(n,L,B)
        for x in range(n):line(Q[x],O[x],P[x],D[x])
        for risk in (False,True):
            for a in range(n):
                vals=[]
                for b in range(n):
                    v=r.random()
                    if kind=='structured':v=0.97+0.03*v if (a,b) in edges else 0.45*(a!=b and groups[a]==groups[b])+v*.4
                    if risk:v=1-v if kind=='structured' else v
                    vals.append(0 if a==b else round(v*(1 if risk else 100),3))
                line(*vals)
        line(len(constraints))
        for a,b in constraints:line(a+1,b+1)
        for l,h in windows:line(l+1,h+1)
if __name__=='__main__':
    Path(sys.argv[1]).mkdir(parents=True,exist_ok=True)
    for kind,n in [('tight',72),('mixed',140),('open',240),('cost',110),('structured',180),('mixed',500),('open',16)]:
        gen(n,kind,181)
