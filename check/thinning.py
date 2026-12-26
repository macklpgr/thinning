"""Exact test of Lemma 6 and Theorem 1, from the definitions. Standard library only.

The vertices are 0..n-1 and every triple has colour 1 (positive) or 0 (negative). For each interval between two
labels the program builds the sets P and Q path by path and checks that they meet all longest paths, that they are
disjoint, and that each vertex has at most the claimed probability, also in the sharper form of the remark after the lemma. Then it runs the recursion in the proof of
Theorem 1 with random targets a, b and exact fractions, and compares the result with the formula.
Control: with a damaged label rule the same test has to fail.
"""
import itertools,random,sys
from fractions import Fraction as Q
from math import comb
from functools import lru_cache
B=lambda c,d: comb(c+d,c)
def analyse(V,col):
    """edge ranks inside V: before/after for each colour, local maxima"""
    n=len(V); E={}
    bef=[{},{}]; aft=[{},{}]
    for c in (0,1):
        for j in range(n):
            for i in range(j): bef[c][i,j]=max([bef[c][h,i]+1 for h in range(i) if col[V[h],V[i],V[j]]==c] or [0])
        for i in range(n-1,-1,-1):
            for j in range(n-1,i,-1): aft[c][i,j]=max([aft[c][j,k]+1 for k in range(j+1,n) if col[V[i],V[j],V[k]]==c] or [0])
    loc=[[0]*n,[0]*n]
    for c in (0,1):
        for (i,j),x in bef[c].items():
            l=x+aft[c][i,j]+1
            for v in (i,j): loc[c][v]=max(loc[c][v],l)
    return bef,aft,loc
def full_paths(n,V,col,c,L):
    out=[]
    def rec(p):
        if len(p)==L+1: out.append(tuple(p)); return
        for k in range(p[-1]+1,n):
            if len(p)<2 or col[V[p[-2]],V[p[-1]],V[k]]==c: rec(p+[k])
    for i in range(n): rec([i])
    return out
def step(V,col,mutate=False):
    """list of (probability, P, Q) from one threshold; checks hitting, disjointness, probability bounds"""
    n=len(V); bef,aft,loc=analyse(V,col); U,A=max(loc[1]),max(loc[0]); S=U+A
    t={e:Q(S*((bef[1][e]+1)+(aft[0][e] if not mutate else bef[0][e])),(bef[1][e]+1)+aft[1][e]+aft[0][e]+bef[0][e]+1) for e in bef[1]}
    pos,neg=full_paths(n,V,col,1,U),full_paths(n,V,col,0,A)
    cuts=sorted({Q(0),Q(S)}|{x for x in t.values() if 0<x<S}); res=[]; ok=True
    for lo,hi in zip(cuts,cuts[1:]):
        s=(lo+hi)/2; P=set();N=set()
        for p in pos:
            lab=[Q(0)]+[t[p[i],p[i+1]] for i in range(U)]+[Q(S)]; m={p[i] for i in range(U+1) if lab[i]<s<lab[i+1]}; ok&=bool(m); P|=m
        for p in neg:
            lab=[Q(S)]+[t[p[i],p[i+1]] for i in range(A)]+[Q(0)]; m={p[i] for i in range(A+1) if lab[i]>s>lab[i+1]}; ok&=bool(m); N|=m
        ok&=not(P&N); res.append(((hi-lo)/S,P,N))
    star=[[0]*n,[0]*n]                      # the remark after Lemma 6: only edges on longest paths of the other colour count
    for c,full in ((0,pos),(1,neg)):
        for p in full:
            for e in zip(p,p[1:]):
                for v in e: star[c][v]=max(star[c][v],bef[c][e]+aft[c][e]+1)
    for v in range(n):
        pp=sum(w for w,P,N in res if v in P); qq=sum(w for w,P,N in res if v in N)
        ok&= star[0][v]<=loc[0][v] and star[1][v]<=loc[1][v] and pp*(U+star[0][v])<=star[0][v] and qq*(A+star[1][v])<=star[1][v]
        if not mutate: sharper[0]+=(loc[1][v]==U and star[0][v]<loc[0][v])+(loc[0][v]==A and star[1][v]<loc[1][v])
        ok&= pp<=(Q(loc[0][v],U+loc[0][v]) if loc[1][v]==U else 0) and qq<=(Q(loc[1][v],A+loc[1][v]) if loc[0][v]==A else 0)
    return ok,res,U,A,loc
def thin(col,n,a,b):
    """full theorem: inclusion probability of every vertex by exact recursion (delete P until U<=a, then N until A<=b)"""
    @lru_cache(None)
    def go(V):
        if len(V)<=1: return {V:Q(1)}
        ok,res,U,A,loc=step(V,col); assert ok
        if U<=a and A<=b: return {V:Q(1)}
        out={}
        for w,P,N in res:
            D=P if U>a else N; W=tuple(v for i,v in enumerate(V) if i not in D)
            for k,x in go(W).items(): out[k]=out.get(k,0)+w*x
        return out
    return go(tuple(range(n)))
random.seed(1226); tests=bad=mut=deep_sets=0; sharper=[0]
def by_listing(col,n):
    """the longest paths through each vertex, found by listing all increasing sequences"""
    L=[[0]*n,[0]*n]
    for k in range(2,n+1):
        for p in itertools.combinations(range(n),k):
            for c in (0,1):
                if all(col[p[i:i+3]]==c for i in range(k-2)):
                    for v in p: L[c][v]=k-1
    return L
def run(col,n,deep):
    global tests,bad,mut,deep_sets
    bad+=by_listing(col,n)!=analyse(tuple(range(n)),col)[2]
    ok,_,U,A,loc=step(tuple(range(n)),col); tests+=1; bad+=not ok
    mut+=not step(tuple(range(n)),col,True)[0]
    if deep:
        a,b=random.randint(0,U),random.randint(0,A); d=thin(col,n,a,b)
        for v in range(n):
            pr=sum(x for k,x in d.items() if v in k); need=Q(B(min(a,loc[1][v]),min(b,loc[0][v])),B(loc[1][v],loc[0][v]))
            if pr<need: bad+=1
        for k in d:
            if len(k)>1:
                l=analyse(k,col)[2]
                if max(l[1])>a or max(l[0])>b: bad+=1
            deep_sets+=1
for n in (2,3,4,5):
    T=list(itertools.combinations(range(n),3))
    for m in range(1<<len(T)): run({t:m>>i&1 for i,t in enumerate(T)},n,True)
print('all colourings on 2-5 vertices:',tests,'violations',bad,'| damaged label rule caught in',mut); sys.stdout.flush()
t0,b0=tests,bad
for n,k in ((6,500),(7,200),(8,70),(9,20)):
    T=list(itertools.combinations(range(n),3))
    for r in range(k):
        if r%2: p=random.random(); col={t:int(random.random()<p) for t in T}
        else:
            P=sorted({random.randrange(10**6):random.randrange(10**6) for _ in range(n)}.items())
            if len(P)<n: continue
            col={(i,j,l):int((P[j][0]-P[i][0])*(P[l][1]-P[i][1])>(P[j][1]-P[i][1])*(P[l][0]-P[i][0])) for i,j,l in T}
        run(col,n,n<=7)
print('random colourings and point sets on 6-9:',tests-t0,'violations',bad-b0,'| random subsets checked:',deep_sets)
print('the bound in the remark after Lemma 6 is part of this test; it was smaller in',sharper[0],'cases, counting the smaller sets in the recursion')
sys.exit(bad>0)
