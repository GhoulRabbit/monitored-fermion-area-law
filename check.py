"""Integer tests of the component resummation on recorded two-layer chains."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict

L = 3
d = 1 << L
states = range(d)
full = (1 << (L-1))-1
edges = range(1 << (L-1))

def layer_edge(A, e, axis):
    # Real Givens rotation on |01>, |10>, multiplied by 5.
    z = (1 << e) | (1 << (e+1))
    out = {}
    for ab, val in A.items():
        x = ab[axis]
        u = (x >> e) & 3
        out[ab] = out.get(ab, 0) + (3 if u in (1,2) else 5)*val
        if u in (1,2):
            pair = list(ab)
            pair[axis] = x ^ z
            key = tuple(pair)
            out[key] = out.get(key, 0) + (4 if u == 1 else -4)*val
    return out

def add(A,B,s=1):
    for k,v in B.items():
        A[k] = A.get(k,0) + s*v

def layer(A, G, row):
    for e in range(L-1):
        if (G >> e) & 1:
            A = layer_edge(layer_edge(A,e,0),e,1)
        else:
            A = {k:25*x for k,x in A.items()}
    def f(x):
        y = 1
        for j in range(L):
            y *= 2 if (x >> j ^ row >> j) & 1 else 3
        return y
    return {(x,y):f(x)*f(y)*v for (x,y),v in A.items() if v}

def mixed(A, chosen, free, row):
    ans = {}
    for g in edges:
        if g & ~chosen: continue
        add(ans,layer(A,g|free,row),(-1)**((chosen^g).bit_count()))
    return ans

def project(A,mask,bits):
    return {(x,y):v for (x,y),v in A.items() if ((x^y^bits)&mask)==0 and v}

def connected(Fs, labels):
    # The distinguished final odd leg is at site 0.
    cells = {(1,0)}
    while True:
        prev = cells.copy()
        for t,x in prev:
            if labels[1] & (1<<x):
                cells.add((1-t,x))
            for y in (x-1,x+1):
                if 0<=y<L and Fs[t] & (1<<min(x,y)):
                    cells.add((t,y))
        if cells == prev: break
    masks = tuple(sum(1<<x for t,x in cells if t==s) for s in range(2))
    touching = tuple((a|(a>>1))&full for a in masks)
    chosen = tuple(f&t for f,t in zip(Fs,touching))
    cuts = (masks[0],masks[0]|masks[1],d-1)
    bits = tuple(a&b for a,b in zip(cuts,labels))
    return masks,chosen,bits

def test(top,rows):
    psi = [2*x-5 for x in states]
    ini = {(x,y):psi[x]*psi[y] for x in states for y in states}
    def read(A):
        return sum(v*(-1)**((x>>1)&1) for (x,y),v in A.items() if x^y==top)
    exact = read(layer(layer(ini,full,rows[0]),full,rows[1]))
    groups = defaultdict(int)
    for f0,f1,b0,b1 in product(edges, edges, states, states):
        c = connected((f0,f1),(b0,b1,top))
        A = project(ini,d-1,b0)
        A = project(mixed(A,f0,0,rows[0]),d-1,b1)
        groups[c] += read(mixed(A,f1,0,rows[1]))
    assert exact == sum(groups.values())
    for (masks,chosen,bits), val in groups.items():
        A = project(ini,masks[0],bits[0])
        for t in range(2):
            free = full & ~(masks[t]|(masks[t]>>1))
            A = mixed(A,chosen[t],free,rows[t])
            A = project(A,(masks[0]|masks[1]) if not t else d-1,bits[t+1])
        assert read(A) == val
        if val and not bits[0]:
            assert top==5 and masks[1]&4
            assert sum(x.bit_count() for x in chosen)>=2
    assert exact
    return len(groups),sum(bool(v) for v in groups.values())

if __name__=='__main__':
    total=nonzero=0
    for top,rows in product((1,5),[(0,0),(3,2),(5,6),(7,3)]):
        g,h=test(top,rows)
        total+=g
        nonzero+=h
    print('labeled patterns',8*4**2*8**2)
    print('rooted groups',total,'nonzero groups',nonzero)
    for r in range(1,11):
        assert sum(1 for x in range(1 << (2*r-1)) if x.bit_count()%2)==4**(r-1)
    # e^2 > 7 and e^(1/2) < 5/3 by Taylor bounds.
    from math import factorial
    assert sum(F(2**n,factorial(n)) for n in range(6))>7
    assert sum(F(1,2**n*factorial(n)) for n in range(4))+F(1,384)*F(10,9)<F(5,3)
    m=F(21,20)
    r=4*m*F(5,93)
    bound=m*(F(1,7)+(1-r)**-2-1)
    assert r==F(7,31) and bound<1
    print('weighted count upper bound',bound)
    print('All exact checks passed.')
