"""Exact tests on two layers of a triangle in fermionic order.

Run without -O. All rotations, projections, sums, and two-copy tests
below are evaluated with integers. Multipliers common to all edge
choices in a layer have been left in the maps.
"""
from functools import lru_cache
from itertools import product, combinations
from collections import defaultdict
from check import project, add

E = ((0, 1), (1, 2), (0, 2))
U = range(8)
ALL = 7
BM = tuple((1 << a) | (1 << b) for a, b in E)


def clean(x):
    return {k: v for k, v in x.items() if v}


@lru_cache(None)
def rot(x, e, pair):
    a, b = E[e]
    i, j = (x >> a) & 1, (x >> b) & 1
    if (i == j) != pair:
        return ((x, 5),)
    # When a=0, b=2 the intervening fermion reverses the sign.
    middle = (x >> (a+1)) & ((1 << (b-a-1))-1)
    sign = (-1)**(middle.bit_count() + (i if pair else j))
    return ((x, 3), (x ^ BM[e], 4 * sign))


@lru_cache(None)
def kernel(x, g, layer):
    col = {x: 1}
    for e in (range(3) if not layer else reversed(range(3))):
        nxt = defaultdict(int)
        for a, v in col.items():
            moves = rot(a, e, layer == 1 and e == 2) if g >> e & 1 else ((a, 5),)
            for b, w in moves:
                nxt[b] += v * w
        col = nxt
    row = (3, 5)[layer]
    return tuple((a, v * 2**(a ^ row).bit_count() * 3**(3-(a ^ row).bit_count()))
                 for a, v in col.items() if v)


@lru_cache(None)
def unit(x, y, f, free, layer):
    out = defaultdict(int)
    for g in U:
        if g & ~f:
            continue
        sign = (-1)**(f ^ g).bit_count()
        for a, u in kernel(x, g | free, layer):
            for b, v in kernel(y, g | free, layer):
                out[a, b] += sign * u * v
    return clean(out)


def diff(C, f, free, layer):
    assert not (f & free)
    out = {}
    for (x, y), v in C.items():
        add(out, unit(x, y, f, free, layer), v)
    return clean(out)


def touching(mask):
    return sum(1 << e for e, p in enumerate(BM) if p & mask)


@lru_cache(None)
def root(fs, mid, i):
    cells = [0, 1 << i]
    while True:
        before = tuple(cells)
        for t in (0, 1):
            cells[t] |= cells[1-t] & mid
            for e, p in enumerate(BM):
                if (fs[t] >> e & 1) and (p & cells[t]):
                    cells[t] |= p
        if before == tuple(cells):
            return before


def component(fs, labels, i):
    m = root(fs, labels[1], i)
    chosen = tuple(f & touching(v) for v, f in zip(m, fs))
    bits = tuple(x & y for x, y in zip(labels, (m[0], m[0] | m[1], m[1])))
    return m, chosen, bits


def twist(C, mask, mode):
    # C represents a vector in two copies. Values are integer pairs
    # (real part, imaginary part), encoded as a dictionary of two matrices.
    re, im = C.copy(), {}
    for j in range(3):
        m = 1 << j
        if not (mask & m):
            continue
        u, v = defaultdict(int), defaultdict(int)
        for mat, same, other, k in [(re, u, v, 1), (im, v, u, -1)]:
            for (x, y), w in mat.items():
                if mode == "real":
                    # cosh(2s)=5/3, sinh(2s)=4/3. Multiply by 3 per site.
                    same[x, y] += w * (5 if (x ^ y) & m else 3)
                elif not (x ^ y) & m:
                    same[x, y] += w
                if (x ^ y) & m:
                    phase = (-1)**((x ^ y) & (m - 1)).bit_count()
                    if mode == "real":
                        same[x ^ m, y ^ m] += 4 * w * phase
                    else:
                        other[x ^ m, y ^ m] += k * w * phase
        re, im = clean(u), clean(v)
    return re, im


def expanded(ini):
    for b0, f0 in product(U, U):
        mid = diff(project(ini, ALL, b0), f0, 0, 0)
        for b1, f1 in product(U, U):
            out = diff(project(mid, ALL, b1), f1, 0, 1)
            for b2 in U:
                yield (f0, f1), (b0, b1, b2), project(out, ALL, b2)


def recover(ini, m, chosen, bits):
    out = project(ini, m[0], bits[0])
    for t, mask in enumerate((m[0] | m[1], m[1])):
        out = diff(out, chosen[t], ALL ^ touching(m[t]), t)
        out = project(out, mask, bits[t+1])
    return out


def families(fs, labels, A):
    active = labels[2] & A
    roots = []
    while active:
        c = component(fs, labels, (active & -active).bit_length()-1)
        roots.append(c)
        active &= ~c[2][2]
    return (tuple(roots[j] for j in range(len(roots)) if mask >> j & 1)
            for mask in range(1 << len(roots)))


def merged(fam):
    # Disjoint visited sites in each layer, and disjoint odd labels.
    return tuple(tuple(sum(c[col][i] for c in fam)
                       for i in range(2+(col == 2))) for col in range(3))


def check_twist(fam, mat, A, mode):
    re, im = mat, {}
    scale = 1
    for _, _, bits in fam:
        mask = A & bits[2]
        d = 3**mask.bit_count() if mode == "real" else 1
        a, b = twist(re, mask, mode)
        u, v = twist(im, mask, mode)
        add(a, v, -1)
        add(b, u)
        add(a, re, -d)
        add(b, im, -d)
        re, im = clean(a), clean(b)
        if not bits[0] and not bits[2] & ~A:
            assert not re and not im
        scale *= d
    return re, im, scale


def slide(ini, fam, original):
    # Move the real exponential on every marked component to its
    # least populated interface, with a fixed tie-breaking rule.
    m, chosen, bits = merged(fam)
    top, _ = twist(original, bits[2], "real")
    where = [0, 0, 0]
    for _, _, labels in fam:
        i = min(range(3), key=lambda j: labels[j].bit_count())
        where[i] |= labels[i]
    shifted, _ = twist(project(ini, m[0], bits[0]), where[0], "real")
    for t, mask in enumerate((m[0] | m[1], m[1])):
        shifted = diff(shifted, chosen[t], ALL ^ touching(m[t]), t)
        shifted, _ = twist(project(shifted, mask, bits[t+1]), where[t+1], "real")
    d = bits[2].bit_count() - sum(v.bit_count() for v in where)
    assert d >= 0 and top == {k: 3**d * w for k, w in shifted.items()}


def test():
    assert __debug__
    assert dict(rot(1, 2, False))[4] == -dict(rot(3, 2, False))[6]
    ini = {(x, y): (x*x + 5*x + 11)*(3*y-8) + 7*y*y-x for x, y in product(U, U)}
    direct = diff(diff(ini, 0, ALL, 0), 0, ALL, 1)
    root_groups = defaultdict(dict)
    groups = defaultdict(dict)
    total = {}
    patterns = 0
    for fs, bits, term in expanded(ini):
        patterns += 1
        add(total, term)
        if bits[2] & 1:
            add(root_groups[component(fs, bits, 0)], term)
        if term:
            for family in families(fs, bits, ALL):
                add(groups[family], term)
    assert clean(total) == direct
    chords = 0
    for c, mat in root_groups.items():
        assert clean(mat) == recover(ini, *c)
        chords += bool(clean(mat)) and any(m == ALL and f.bit_count() == 2
                                           for m, f in zip(c[0], c[1]))
    assert chords
    several = 0
    out = {(a, s): ({}, {}) for a in (1, 3, 5, 7) for s in ("swap", "real")}
    for fam, mat in groups.items():
        mat = clean(mat)
        assert mat == recover(ini, *merged(fam))
        slide(ini, fam, mat)
        several += bool(mat) and len(fam) >= 2
        for (A, mode), (x, y) in out.items():
            re, im, factor = check_twist(fam, mat, A, mode)
            scale = 3**A.bit_count() if mode == "real" else 1
            assert scale % factor == 0
            add(x, re, scale//factor)
            add(y, im, scale//factor)
    assert several
    for (A, mode), (x, y) in out.items():
        assert (clean(x), clean(y)) == twist(direct, A, mode), (A, mode)
    print("triangle patterns", patterns, "rooted groups", len(root_groups),
          "nonzero groups omitting a chord", chords)
    print("marked families", len(groups), "nonzero with multiple marks", several,
          "twist identities", len(out))


def code(graph, selected, root):
    # An ordered tree contour with a neighbor number at each down-step.
    visited = {root}
    used = set()
    moves = []
    def dfs(a):
        for j, b in enumerate(graph[a]):
            edge = tuple(sorted((a, b)))
            if edge not in selected or edge in used:
                continue
            moves.append(j)
            used.add(edge)
            if b not in visited:
                visited.add(b)
                dfs(b)
            moves.append(-1)
    dfs(root)
    return tuple(moves) if used == selected else None


def trees(n=5):
    graph = [sorted(set(range(n))-{i}) for i in range(n)]
    edge = list(combinations(range(n), 2))
    count = 0
    for root in range(n):
        seen = set()
        for mask in range(1 << len(edge)):
            selected = {e for j, e in enumerate(edge) if mask >> j & 1}
            c = code(graph, selected, root)
            if c is None:
                continue
            assert len(c) == 2*len(selected) and c not in seen
            seen.add(c)
            count += 1
    print("rooted connected sets on K"+str(n), count)


if __name__ == "__main__":
    test()
    trees()
