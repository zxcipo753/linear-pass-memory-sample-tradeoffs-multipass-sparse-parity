#!/usr/bin/env python3
"""Finite exact checks for the repeated-scan bounds. Standard library only."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product, combinations, permutations
from math import comb, prod
from random import Random

if not __debug__:
    raise SystemExit("Assertions must be enabled")
# Use the native operation on supported Python versions. The fallback also
# lets readers replay the integer counts on older interpreters.
popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))
cnt = Counter()


def vectors(n, q):
    return list(product(range(q), repeat=n))


def weight(s):
    return sum(x != 0 for x in s)


def dot(a, b, q):
    return sum(x * y for x, y in zip(a, b)) % q


def rank(rows, q):
    if not rows:
        return 0
    a = [list(row) for row in rows]
    d = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(d, len(a)) if a[i][j] % q), None)
        if pivot is None:
            continue
        a[pivot], a[d] = a[d], a[pivot]
        inv = pow(a[d][j], -1, q)
        a[d] = [t * inv % q for t in a[d]]
        for i in range(len(a)):
            if i != d and a[i][j]:
                m = a[i][j]
                a[i] = [(x - m*y) % q for x, y in zip(a[i], a[d])]
        d += 1
    return d


def k_count(n, k, r, q):
    u = min(n, r-1)
    return min(comb(n, k)*(q-1)**k, q**u,
               sum(comb(u, j)*(q-1)**j for j in range(min(k, u)+1)))


def planes(S, n, q, r):
    # One representative subspace per distinct intersection with the slice.
    # For each subspace its intersection is spanned by at most r-1 slice points.
    sets = {(): ()}
    for d in range(1, r):
        for basis in combinations(S, d):
            if rank(basis, q) == d:
                member = tuple(j for j, s in enumerate(S) if rank(basis+(s,), q) == d)
                sets[member] = basis
    return sorted(sets)


def geometry(q, n):
    V = vectors(n, q)
    U = {frozenset([V[0]])}
    for d in range(0, n):
        for space in list(U):
            if len(space) != q**d:
                continue
            key = next(I for I in combinations(range(n), d)
                       if len({tuple(x[j] for j in I) for x in space}) == q**d)
            for k in range(1, n//2+1):
                layer = {x for x in space if weight(x) == k}
                assert len(layer) <= k_count(n, k, d+1, q)
                for h in range(1, k+1):
                    low = [s for s in layer if sum(s[j] != 0 for j in key) < h]
                    assert len(low) <= sum(comb(d,j)*(q-1)**j for j in range(h))
                    for s in layer - set(low):
                        assert any(all(j in key for j in R) for R in
                                   combinations([j for j in range(n) if s[j]], h))
                cnt['pivot slice checks'] += 1
            if d+1 < n:
                outside = set(V) - set(space)
                while outside:
                    x = outside.pop()
                    subspace = frozenset(tuple((a+b*z)%q for a,b in zip(y,x))
                                         for y in space for z in range(q))
                    U.add(subspace)
                    outside.difference_update(subspace)
    cnt['proper subspaces'] += len(U)


def local_moments(q, n, k, r, rng):
    V = vectors(n, q)
    S = [s for s in V if weight(s)==k]
    P = planes(S, n, q, r)
    assert max(map(len,P)) <= k_count(n,k,r,q)
    good = [I for I in permutations(range(len(S)),r) if rank([S[i] for i in I],q)==r]
    mask = [[int(dot(x,s,q)==y) for s in S] for x in V for y in range(q)]
    for I in good:
        assert q**r * sum(all(a[i] for i in I) for a in mask) == len(mask)
    active=[[I for I in good if all(m[i] for i in I)] for m in mask]
    for _ in range(8):
        w = [rng.randrange(10) for s in S]
        uncut = sum(w)**r
        total = 0
        for m,usable in zip(mask,active):
            z = [a*b*q for a,b in zip(m,w)]
            left = (sum(z)-max(sum(z[i] for i in U) for U in P))**r
            right = sum(prod(z[i] for i in I) for I in usable)
            assert left <= right
            total += left
            cnt['weighted tuple inequalities'] += 1
        assert total <= len(mask)*uncut


class Check:
    """Counts words and transitions, keeping all probabilities as integer numerators."""
    def __init__(self,q,n,k,p,T,M,seed,H,r):
        self.q,self.n,self.k,self.p,self.T,self.W,self.H,self.r = q,n,k,p,T,2**M,H,r
        V = vectors(n,q)
        S = self.S = [s for s in V if weight(s)==k]
        self.N = len(S)
        self.P = planes(S,n,q,r)
        self.K = k_count(n,k,r,q)
        self.row = [(x,y) for x in V for y in range(q)]
        self.D = [[q*int(dot(x,s,q)==y) for s in S] for x,y in self.row]
        self.A = range(len(self.row))
        W = self.W
        rng = Random(seed)
        def nxt(h,j,u,a):
            x,y = self.row[a]
            if seed%2:
                return rng.randrange(W)
            eq = int(dot(x,S[(j+h+u)%len(S)],q)==y)
            if h==0 and j==0:
                return self.D[a][0]//q
            if h==0 and seed==10:
                return u
            return (u*3+eq+h*x[(h+j)%n]+j*y)%W
        self.F = [[[[nxt(h,j,u,a) for a in self.A] for u in range(W)]
                   for j in range(T)] for h in range(p)]
        self.mass = len(self.row)**T
        self.words = []
        for word in product(self.A,repeat=T):
            states, start = [], 0
            for h in range(p):
                v = [start]
                for j,a in enumerate(word):
                    v.append(self.F[h][j][v[-1]][a])
                start = v[-1]
                states.append(v)
            trace = tuple(zip(*states))
            alive = tuple(i for i in range(self.N) if all(self.D[a][i] for a in word))
            self.words.append((word,trace,alive))
        self.L = {}
        self.tests = [(d,i,t) for d in range(1,p+1)
                      for t in range(1,T+1) for i in reversed(range(t))]
        self.first = {}

    def advance(self,u,j,a):
        return tuple(self.F[h][j][v][a] for h,v in enumerate(u))

    def lists(self):
        for d,i,t in self.tests:
            for u in product(range(self.W),repeat=d):
                Q,pre,post = Counter(),Counter(),Counter()
                for word in product(self.A,repeat=t-i):
                    V = [u]
                    for j,a in enumerate(word,i):
                        V.append(self.advance(V[-1],j,a))
                    w = V[-1]
                    Q[w]+=1
                    for s in range(self.N):
                        if not all(self.D[a][s] for a in word):
                            continue
                        ok = all(s not in self.L[d,i+l,i+b,V[l],V[b]]
                                 for b in range(1,t-i) for l in range(b))
                        if ok:
                            pre[w,s]+=self.q**(t-i)
                            if all(s not in self.L[d,i+l,t,V[l],w] for l in range(1,t-i)):
                                post[w,s]+=self.q**(t-i)
                for w in product(range(self.W), repeat=d):
                    ban = tuple(s for s in range(self.N) if pre[w,s]>self.H*Q[w])
                    self.L[d,i,t,u,w] = ban
                    for s in range(self.N):
                        assert (0 if s in ban else post[w,s])<=self.H*Q[w]
                        cnt['restarted endpoint inequalities']+=1
        for idx,(word,V,alive) in enumerate(self.words):
            for s in alive:
                self.first[idx,s] = min(((d,t) for d,i,t in self.tests
                                       if s in self.L[d,i,t,V[i][:d],V[t][:d]]),
                                       default=(self.p+1,0))
        cnt['actual words']+=len(self.words)

    def transcript(self):
        q,T,p,W = self.q,self.T,self.p,self.W
        histories = defaultdict(list)
        for word,V,alive in self.words:
            histories[V].append(word)
        sums = [0]*self.N
        dif = [0]*self.N
        for V,words in histories.items():
            cells = [tuple(a for a in self.A if self.advance(V[j],j,a)==V[j+1])
                     for j in range(T)]
            assert prod(map(len,cells))==len(words)
            assert all(all(c in cell for c,cell in zip(word,cells)) for word in words)
            for s in range(self.N):
                plus = prod(sum(self.D[a][s] for a in cell) for cell in cells)
                assert plus == sum(q**T for word in words if all(self.D[a][s] for a in word))
                if q==2:
                    minus = prod(sum(2-self.D[a][s] for a in cell) for cell in cells)
                    assert min(plus,minus)<=len(words)
                    diff = [F(sum(self.D[a][s]-1 for a in cell),len(cell)) for cell in cells]
                    assert plus*minus==len(words)**2*prod(1-z*z for z in diff)
                    sums[s]+=len(words)*sum(z*z for z in diff)
                    dif[s]+=max(plus-len(words),0)
            cnt['transcript rectangles']+=1
        if q==2:
            assert all(a*a<=2*self.mass*b for a,b in zip(dif,sums))
            for j in range(T):
                by_other = defaultdict(set)
                for word,V,_ in self.words:
                    by_other[word[:j]+word[j+1:]].add(V)
                assert max(map(len,by_other.values()))<=W**p
            for v in range(1,5):
                assert sum(sums)**v <= self.mass**v*T**v*(2*v-1)**(self.k*v)*W**p

    def aux(self,d,i,t,target,ban,Qend):
        a,u,w = target
        # A record stores the moving vector and whichever hit vectors have appeared.
        # All paths, including those missing a target, contribute to Q.
        def move(z,j,c):
            v,ui,wt = z
            V = self.advance(v,j-1,c)
            return (V if j<t else V[:d-1],V if j==i else ui,V if j==t else wt)
        initial = (a,a if i==0 else (),())
        init = [int(s in ban) for s in range(self.N)]
        process = {initial:(1,init)}
        prior = F(len(ban)**self.r)
        rules = {}
        for j in range(1,self.T+1):
            nextp = defaultdict(lambda:[0,[0]*self.N])
            for z,(total,f) in process.items():
                for c in self.A:
                    b = [x*y for x,y in zip(f,self.D[c])]
                    sub = max(self.P,key=lambda U:sum(b[s] for s in U))
                    rules[j,z[0],c,z[1],z[2]] = sub
                    dest = nextp[move(z,j,c)]
                    dest[0]+=total
                    for s,v in enumerate(b):
                        if s not in sub:
                            dest[1][s]+=v
            process = nextp
            power = sum(F(sum(v)**self.r,u**(self.r-1)) for u,v in process.values())
            power /= len(self.A)**j
            assert power<=prior
            prior = power
            cnt['auxiliary moment steps']+=1
        end = (a[1:],u,w)
        total,f=process[end]
        assert Qend==total
        assert sum(f)**self.r<=self.mass*total**(self.r-1)*len(ban)**self.r
        return rules,f

    def check(self):
        self.lists()
        self.transcript()
        W,T,N,H,r,q=self.W,self.T,self.N,self.H,self.r,self.q
        terminal = sum(q**T for z,(_,V,alive) in enumerate(self.words)
                       for s in alive if self.first[z,s][0]>self.p and V[-1][-1]%N==s)
        assert terminal<=H*self.mass
        for d,i,t in self.tests:
            groups = defaultdict(list)
            for idx,(word,V,alive) in enumerate(self.words):
                groups[V[0][:d],V[i][:d],V[t][:d]].append(idx)
            assert len(groups)<=W**(3*d-1)
            hybrid = [0]*N
            listed_mass = [0]*N
            records = [defaultdict(Counter) for _ in range(T)]
            survived=failed=erased=0
            rule_variation = defaultdict(set)
            for target,indices in groups.items():
                a,u,w=target
                ban=self.L[d,i,t,u,w]
                for s in ban:
                    listed_mass[s]+=len(indices)
                rules,aux_total=self.aux(d,i,t,target,ban,len(indices))
                exact_survive=[0]*N
                for idx in indices:
                    word,V,alive=self.words[idx]
                    for s in range(N):
                        if all(self.D[c][s] for c in word[i:t]):
                            hybrid[s]+=q**(t-i)
                    remaining=set(alive).intersection(ban)
                    real={s for s in remaining if self.first[idx,s]>=(d,t)}
                    failed+=len(real)*q**T
                    for j,c in enumerate(word,1):
                        pre=V[j-1][:d if j<=t else d-1]
                        selected=rules[j,pre,c,u if i<j else (),w if t<j else ()]
                        rule_variation[j,pre,c].add(selected)
                        record=(target,pre,c)
                        cell=records[j-1][record]
                        cell['ref']+=1
                        for s in alive:
                            if self.first[idx,s]>=(d,t):
                                cell[s]+=q**T
                                if s in selected:
                                    cell['hit']+=q**T
                        erased+=len(real.intersection(selected))*q**T
                        real.difference_update(selected)
                        remaining.difference_update(selected)
                    for s in remaining:
                        exact_survive[s]+=q**T
                    survived+=len(real)*q**T
                assert aux_total==exact_survive
                cnt['consistent targets']+=1
            assert hybrid==[self.mass]*N
            assert all(H*x<=self.mass for x in listed_mass)
            cnt['hybrid identities']+=N
            assert failed==survived+erased
            assert survived**r*H**(r-1)<=(N*self.mass)**r*W**(3*d-1)
            cnt['first failure terms with erasures']+=int(erased>0)
            cnt['first failure terms with survivors']+=int(survived>0)
            cnt['rules varying with target']+=sum(len(x)>1 for x in rule_variation.values())
            for j,table in enumerate(records,1):
                charge=0
                excess=F(0)
                for cell in table.values():
                    bound=q*q*H**4*cell['ref']
                    for s in range(N):
                        assert cell[s]<=bound
                    assert cell['hit']<=bound*self.K
                    charge+=cell['hit']
                    if q==2:
                        # On these small slices use h=1 in the positive-excess definition.
                        for l in range(self.n):
                            planted=F(sum(cell[s] for s,v in enumerate(self.S) if v[l]),N*self.k)
                            excess+=max(0,planted-F(cell['ref'],self.n))
                    cnt['records'+(' j<t' if j<t else ' j=t' if j==t else ' j>t')]+=1
                assert charge<=q*q*H**4*self.mass*self.K
                if q==2:
                    rhs=F(4*H**4*self.mass,N)+self.k*(F((r-1)*self.mass,self.n)+excess)
                    assert F(charge,N)<=rhs
                    cnt['projection inequalities']+=1
        cnt['programs']+=1



def program_suite():
    cases = [(2,3,1,2,3,1,10,F(1),2),(2,3,1,3,3,1,7,F(5,4),2),
             (2,4,2,2,2,2,2,F(1),3),(2,4,2,3,2,1,1,F(1),2),
             (3,2,1,2,2,1,4,F(1),2),(5,2,1,3,2,1,6,F(3,2),2)]
    for args in cases:
        Check(*args).check()


def ceildiv(a,b):
    return (a+b-1)//b


def clog(x,q=2):
    if q==2:
        return (x-1).bit_length()
    v,j = 1,0
    while v<x:
        v*=q
        j+=1
    return j


def schedules(q,n,k,p,rng):
    # Greedy covers, with an integer upper envelope replacing ln N by ceil(log2 N).
    supports = list(combinations(range(n),k))
    S = [s for s in vectors(n,q) if weight(s)==k]
    N = len(S)
    for b in range(k,n+1):
        blocks=list(combinations(range(n),b))
        cap=comb(b,k)*(q-1)**k
        incidence = {B:{i for i,s in enumerate(S)
                        if all(s[j]==0 or j in B for j in range(n))} for B in blocks}
        assert all(len(ids)==cap for ids in incidence.values())
        for i in range(N):
            assert sum(i in ids for ids in incidence.values())*N==len(blocks)*cap
        missing=set(range(N))
        cover=[]
        while missing:
            B=max(blocks,key=lambda a:len(incidence[a]&missing))
            cover.append(B)
            missing-=incidence[B]
        a=ceildiv(N*(1+clog(N)),cap)
        assert len(cover)<=a
        rb=clog(8*N*(clog(N)+2),q)
        assert 8*len(cover)*cap<=q**rb
        # Fixed list of actual tests includes repeated blocks to exercise reuse.
        while len(cover)<p:
            cover.append(cover[0])
        assert len(cover)*cap*8<=q**rb
        load=ceildiv(len(cover),p)
        for _ in range(2):
            X=[tuple(rng.randrange(q) for j in range(n)) for row in range(load*rb)]
            signatures=[tuple(tuple(dot(x,s,q) for x in X[i*rb:(i+1)*rb])
                              for s in S) for i in range(load)]
            for i in range(N):
                answer=None
                wrong=False
                for trial,B in enumerate(cover):
                    pos=trial%load
                    sig=signatures[pos]
                    matches=[j for j in sorted(incidence[B]) if sig[j]==sig[i]]
                    if i in incidence[B]:
                        assert i in matches
                    if matches and answer is None:
                        answer=matches[0]
                    wrong |= any(j!=i for j in matches)
                assert answer is not None and (answer==i or wrong)
                cnt['cover replays']+=1
        cnt['covers']+=1
    # Independently count collisions of wrong vectors on one fresh row.
    V=vectors(n,q)
    for s in S:
        assert q*sum(dot(x,s,q)==0 for x in V)==len(V)
    assert len(supports)*(q-1)**k==N
    assert max(j+1 for j in range(1,N))==N


def mul(A,B,q):
    cols=list(zip(*B))
    return [[dot(row,col,q) for col in cols] for row in A]


def plus(A,B,q):
    return [[(a+b)%q for a,b in zip(x,y)] for x,y in zip(A,B)]


def stack(blocks):
    return [row for block in blocks for row in block]


def beside(blocks):
    return [sum((list(chunk) for chunk in row),[]) for row in zip(*blocks)]


def solve(A,y,q):
    # One possible compressed-system transition. Free variables are set to zero.
    aug=[list(row)+[b[0]] for row,b in zip(A,y)]
    t=0
    ans=[[0] for _ in A[0]]
    pivots=[]
    for j in range(len(ans)):
        i=next((i for i in range(t,len(aug)) if aug[i][j]),None)
        if i is None:
            continue
        aug[t],aug[i]=aug[i],aug[t]
        inv=pow(aug[t][j],-1,q)
        aug[t]=[x*inv%q for x in aug[t]]
        for i in range(len(aug)):
            if i!=t:
                z=aug[i][j]
                aug[i]=[(x-z*v)%q for x,v in zip(aug[i],aug[t])]
        pivots.append(j)
        t+=1
    if any(row[-1] for row in aug[t:]):
        return None
    for i,j in enumerate(pivots):
        ans[j]=[aug[i][-1]]
    assert mul(A,ans,q)==y
    return ans


def dense(q,rng):
    for n in (2,4,7,11):
        for m in sorted({1,2,n//2,n}):
            b=ceildiv(n,m)+6
            loss=2*sum(F(1,q**((b-1)*h)) for h in range(1,m))+F(1,q**(b*m-n))
            assert loss<F(1,16)
            def mat(h,w):
                return [[rng.randrange(q) for _ in range(w)] for _ in range(h)]
            for _ in range(4):
                X,P=mat(n+4,n),mat(n,n+4)
                L,R=mat(b,n),mat(n,b)
                s=mat(n,1)
                y=mul(X,s,q)
                count=0
                def scan(U):
                    nonlocal count
                    count+=1
                    out=[[0]*len(U[0]) for _ in range(n)]
                    for i,x in enumerate(X):
                        row=mul([x],U,q)
                        out=plus(out,mul([[v[i]] for v in P],row,q),q)
                    return out
                A=mul(P,X,q)
                z=mul(P,y,q)
                count+=1
                blocks=[R]
                zs=[z]
                for j in range(1,2*m):
                    new=scan(beside([blocks[-1],zs[-1]]))
                    blocks.append([a[:b] for a in new])
                    zs.append([a[b:] for a in new])
                small=[mul(L,X0,q) for X0 in blocks]
                Orows=[L]
                for i in range(1,m):
                    Orows.append(mul(Orows[-1],A,q))
                K,O=beside(blocks[:m]),stack(Orows)
                C=stack([beside(small[i+1:i+m+1]) for i in range(m)])
                rhs=stack([mul(L,v,q) for v in zs[:m]])
                assert C==mul(O,mul(A,K,q),q) and rhs==mul(O,z,q)
                c=solve(C,rhs,q)
                assert c is not None or rank(C,q)<n
                if c is not None:
                    ans=mul(R,c[-b:],q)
                    for j in reversed(range(m-1)):
                        ans=plus(scan(ans),mul(R,c[j*b:(j+1)*b],q),q)
                    assert ans==mul(K,c,q)
                    if rank(C,q)==n:
                        assert ans==s
                        cnt['full-rank recoveries']+=1
                    if rank(X,q)==n and mul(X,ans,q)==y:
                        assert ans==s
                    count+=1
                    assert count==3*m
                cnt['block trials']+=1
    # Exhaustive short orbit law for GL(2,q).
    V=vectors(2,q)
    orbit=Counter()
    for A in product(V,repeat=2):
        if rank(A,q)==2:
            orbit[rank([(1,0),A[0]],q)]+=1
    assert sum(orbit.values())==(q*q-1)*(q*q-q)
    assert orbit[1]*(q*q-1)==sum(orbit.values())*(q-1)
    assert F(1,q**4)+F(25,32)**12<F(1,3)


def exponent_tests():
    # In (11) the numbers are rational exponents.  Compare at the worst A.
    assert F(3,192)-F(1,16)+F(1,128)==-F(5,128)
    assert F(1,128)+F(4,8)-1==-F(63,128)
    assert F(1,2**56)+F(1,2)+F(1,2**31)<F(2,3)
    # Small cases: entropy, output counts, cover probabilities and projected powers.
    for n in range(2,33):
        for k in range(1,n//2+1):
            N=comb(n,k)
            ell=clog(N)
            assert n**k<=N*k**k<=(3*n)**k
            for M in sorted({ell,ell+1,n,n*k,n*ell,max(ell,n*ell//2)}):
                for p in (1,2,3,7,n):
                    if M<ell:
                        continue
                    r0=clog(8*N)
                    tests=r0*ceildiv(N-1,p)
                    assert tests>=ell
                    v=ceildiv(p*M,k)
                    if v>0:
                        assert (2*v-1)*k<=4*p*M
                        lhs=(6*N)**2*2*tests*(2*v-1)**k
                        rhs=(4*N-6)**2*N
                        assert (lhs**v<< (p*M))>=rhs**v
                    if M>=12*k*ell:
                        rb=clog(8*N*(ell+2))
                        b=min(n,(M-1)//rb-1)
                        assert b>=k and N+2**((b+1)*rb)<=2**M
                    cnt['integer small regimes']+=1
    # Large n: compute rational dimension ratios, no construction of exponential objects.
    # D is represented via its exponentiated value d=min(n/k,nk/(pM)).
    for j in (20,24,32,48,64,128,256,1024,4096):
        n=1<<j
        for k in {1,2,3,15,16,j,j*j,1<<(j//2),n//64,n//64+1,n//2}:
            if k>n//2:
                continue
            # ceil(log N) lies between the lower and upper formulae below.
            lo=k*(j-clog(k))
            hi=k*(j+2-(k.bit_length()-1))
            assert k<=lo<=hi
            for p in {1,2,3,7,j,1<<(j//3),n}:
                for M in {lo,hi,n,n*k//(1<<20)//p,n*k//(1<<28)//p,n*k//(p*j),n*k//p,n*hi,n*lo//(1<<28)}:
                    if M<1:
                        continue
                    mass=p*M
                    if mass*2**20<=n*k:
                        r=max(2,ceildiv(512*mass,k))
                        d=min(F(n,k),F(n*k,mass))
                        v=max(k,r)
                        assert r*1024<=n and 512*mass<=k*r
                        assert d>=2 and F(n,3*v)*2048>=d
                        if k<=n//64:
                            assert n>=16*3*v
                            if d<2**22:
                                assert d<=2**(4*16)
                            else:
                                assert F(n,3*v)**2>=d
                        else:
                            assert 16*(r-1)<=k and d<=64
                        assert 256*mass<=r*k//2
                        cnt['sparse lower regimes']+=1
                    else:
                        cnt['outside sparse lower hypotheses']+=1
                    if M>=12*k*hi and M<=n*lo:
                        assert (M-1)//(2*hi)-1>=2*k
                        assert 6*hi*((M-1)//(2*hi)-1)>=M
                        cnt['large block floors']+=1
                    if M*2**28<=n*lo:
                        # Uniform one-pass strip arithmetic for the lower estimate of ell.
                        moment=4+ceildiv(128*M,lo)
                        if M>=lo:
                            assert 96*moment*lo<=2**14*M and 96*moment<=n//2**14
                        cnt['small strip checks']+=1
    # Exact, nonvacuous numerical instances of the finite bound with G=1.
    # For each, use A0 integer <= A, H=2^h, T=2^t.
    for q in (2,3,5):
        for n,k in [(2**18,2**17),(2**30,2**15),(2**120,2048),(2**512,512)]:
            for p in (2,3,16,1024):
                M=(n*k)//(2**23*p)
                r=max(2,ceildiv(512*p*M,k))
                # A >= k log(n/(3 max(k,r))) or k-u for q>=2 and k<=n/2.
                A0=max(k-r+1,k*(n.bit_length()-1-clog(3*max(k,r))))
                h=A0//8
                t=(A0//128-clog(p*q*q))//3
                if t<1 or A0<64:
                    continue
                assert 192*p*M<=r*A0
                assert 128*(clog(p*q*q)+3*t)<=A0
                e1=h-A0
                e2=clog(p)+2*t+ceildiv((3*p-1)*M-h*(r-1),r)
                e3=clog(p*q*q)+3*t+4*h-A0
                assert max(e1,e2,e3)<=-3
                cnt['nonvacuous finite bounds']+=1
    # Coding distribution for k=1. With a coarse e^4 < 2^6, check the overflow estimate.
    for m in (64,128,256,512,1024,4096):
        b=m//64
        L=m+6
        assert 2*b<=m-4
        assert 64*L*(L+1)*2**(6*b)<2**((m-4)//2)
        assert (7*2**m//8)+2**(m-4)<=2**m
    for a in range(1,100):
        z=F(1,(a+1)**2)
        assert (1+z)**2*(1-z)>=1
    for n in (2,):
        for b in (1,2,3):
            L=clog(64*n)
            # Every legal alive vector for the first few ages, including reset.
            slots=[i for i in range(1,min(L,5)) for j in range(b)]
            scores=[prod(F(1 if bit else (a+1)**2-1,(a+1)**2)
                         for a,bit in zip(slots,bits)) for bits in product((0,1),repeat=len(slots))]
            assert sum(scores)==1
            for m in range(5,18):
                assert sum(w>=F(1,2**(m-4)) for w in scores)<=2**(m-4)
                cnt['coding thresholds']+=1


def polynomial_checks():
    for n,d in [(3,1),(4,2),(4,3)]:
        mon=[i for i in range(1<<n) if popcount(i)<=d]
        basis=[sum(1<<x for x in range(1<<n) if x&i==i) for i in mon]
        words=[0]
        for v in basis:
            words.extend([x^v for x in words])
        assert len(set(words))==2**len(mon)
        for f in words[1:]:
            assert popcount(f)>=2**(n-d)
            cnt['polynomial differences']+=1
        X=1<<n
        for f in words[::max(1,len(words)//128)]:
            b=X-2*popcount(f)
            assert b*b==sum(1-2*(((f>>x)^(f>>(x^u)))&1) for x in range(X) for u in range(X))
            cnt['derivative identities']+=1


def rectangular_prefixes():
    # Exact rectangle maximum for the 8 by 8 Walsh matrix, 4 columns / 4 rows.
    n = 8
    A = [[1-2*(popcount((x&s))%2) for s in range(n)] for x in range(n)]
    sets = [U for t in range(4,n+1) for U in combinations(range(n),t)]
    delta = max(F(abs(sum(A[i][j] for i in U for j in V)),len(U)*len(V))
                for U in sets for V in sets)
    assert delta==F(5,8)
    # Check the averaging step directly for all prefix lengths 1,2,3.
    for j in (1,2,3):
        for I in product(range(n),repeat=j):
            plus = [i for i in range(n) if all(A[i][s]==1 for s in I)]
            minus = [i for i in range(n) if all(A[i][s]==-1 for s in I)]
            factor = F(2**(j-1),n)
            old = factor*(len(plus)+len(minus))
            gains = []
            for s in range(n):
                new = 2*factor*(sum(A[i][s]==1 for i in plus)+sum(A[i][s]==-1 for i in minus))
                diff = factor*(sum(A[i][s] for i in plus)-sum(A[i][s] for i in minus))
                assert new-old==diff
                gains.append(diff)
            for U in sets:
                actual = sum(gains[s] for s in U)/len(U)
                assert actual<=old*delta+2**(j-1)
                cnt['rectangle averages']+=1
    # Exact sufficient rectangle condition for larger Walsh matrices by Cauchy-Schwarz.
    # A rectangle with fractions 2^-a and 2^-b has bias <=2^((a+b-n)/2).
    for n in (2**16,2**20,2**24):
        a=b=c=n//4
        assert n>=a+b+2*c
        for p in (1,2,3,32):
            r=a//2
            M=r*b//(192*p)
            t=(b//128-clog(4*p))//3
            assert t>=0 and 192*p*M<=r*b
            assert 128*(clog(4*p)+3*t)<=b
            assert max(t-c,t-a//2)<=-2
            cnt['large extractor parameters']+=1


def exact_two_coordinate():
    # Width two: rejecting the first hypothesis switches permanently to the second.
    for p in (2,3):
        for T in (1,2,3,4):
            ok=0
            for s in range(2):
                for rows in product(vectors(2,2),repeat=T):
                    state=0
                    for h in range(p):
                        for x in rows:
                            if x[0]!=x[s]:
                                state=1
                    ok+=int(s==state)
            assert F(ok,2*4**T)==1-F(1,2**(T+1))
            cnt['two-coordinate exact optima']+=1


def restricted_gap():
    # Conditioning example: store the first sign of support {0} throughout scan one.
    words=list(product(range(8),repeat=2))
    def sign(c):
        return 1-2*(((c>>2)^c)&1)
    starts=[w for w in words if sign(w[0])==1]
    assert len(starts)*2==len(words) and sum(sign(w[0]) for w in starts)==len(starts)
    # Projection constants without assuming (21).
    for n in (2**28,2**45,2**100):
        for k in range(2,161):
            h=max(1,k//16)
            N=comb(n,k)
            B,L=comb(n,h),comb(k,h)
            assert 32*h>=k and (B*L)**4<=N**3
            for r in (2,7,n//2**18):
                assert comb(r-1,h)*n**h<=B*r**h
                assert sum(comb(r-1,j) for j in range(h))<=h*B
                assert L<=96**h
                cnt['conditional projection arithmetic']+=1



def batch_schedule(N, M):
    """Return the candidate batches in (18a), with the last target as default."""
    if 2**M < N:
        raise ValueError("The batch schedule requires 2**M >= N.")
    h = 0
    batches = []
    while h < N - 1:
        b = min(N - 1 - h, (2**M - h).bit_length() - 1)
        assert b >= 1 and h + 2**b <= 2**M
        batches.append(range(h, h + b))
        h += b
    return batches


def batch_domain():
    # The binary weight-two slice in four coordinates has six targets.
    # At width four the output bound is below the full-data guarantee.
    N = comb(4, 2)
    assert F(4, N) < 1 - F(N - 1, 2**5)
    try:
        batch_schedule(N, 2)
    except ValueError:
        pass
    else:
        raise AssertionError("insufficient output width was accepted")
    for q in (2, 3, 5):
        for n in range(2, 9):
            for k in range(1, n//2 + 1):
                N = comb(n, k) * (q - 1)**k
                for M in range(clog(N), clog(N) + 3):
                    batches = batch_schedule(N, M)
                    assert [i for batch in batches for i in batch] == list(range(N - 1))
                    cnt["admissible batch schedules"] += 1


def occupancy_threshold():
    for n in range(2,6):
        for M in range(clog(n),clog(n)+3):
            batches = batch_schedule(n, M)
            for T in (1,2,3):
                Q=2**T
                recovered=0
                for cols in product(range(Q),repeat=n):
                    # For each observed word keep the earliest matching coordinate.
                    wins=0
                    for s in range(n):
                        ans=n-1
                        for batch in batches:
                            live=list(batch)
                            for i in range(T):
                                live=[j for j in live if ((cols[j]^cols[s])>>i)&1==0]
                            if live:
                                ans=live[0]
                                break
                        assert cols[ans]==cols[s]
                        wins+=int(ans==s)
                    assert wins==len(set(cols))
                    recovered+=wins
                    cnt['full-data batch executions']+=1
                assert recovered==Q*(Q**n-(Q-1)**n)


def main():
    rng=Random(719271)
    program_suite()
    for q,n in ((2,6),(3,4),(5,3)):
        geometry(q,n)
        local_moments(q,3,1,2,rng)
        local_moments(q,4 if q==2 else 3,2 if q==2 else 1,3,rng)
        for p in (2,3):
            for k in (1,2):
                schedules(q,5 if q==2 else 4,k,p,rng)
        dense(q,rng)
    exponent_tests()
    polynomial_checks()
    rectangular_prefixes()
    exact_two_coordinate()
    batch_domain()
    occupancy_threshold()
    restricted_gap()
    for key in ('first failure terms with erasures','first failure terms with survivors',
                'rules varying with target','nonvacuous finite bounds','full-rank recoveries'):
        assert cnt[key]>0
    for key,value in sorted(cnt.items()):
        print(f'{key}: {value:,}')
    print("All exact finite checks passed.")


if __name__=='__main__':
    main()

