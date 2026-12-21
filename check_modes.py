"""Exact four-mode filters and two-copy inequalities, using only integers."""
from itertools import product
from math import prod, comb

L = 4
N = 2**L
states = range(N)
modes = range(L)
one = [[int(i == j) for j in states] for i in states]


def bits(x):
    return [i for i in modes if (x >> i) & 1]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def tr(A):
    return list(map(list, zip(*A)))


def mat(A, B):
    cols = tr(B)
    return [[dot(x, y) for y in cols] for x in A]


def apply(A, x):
    return [dot(row, x) for row in A]


def columns(A, d):
    return [[x*y for x, y in zip(b, d)] for b in A]


def scale(A, k):
    return [[v*k for v in row] for row in A]


def total(A, B):
    return [[v+w for v, w in zip(x, y)] for x, y in zip(A, B)]


def sign(x, j):
    return (-1)**((x & ((1 << j)-1)).bit_count())


def flip(j, imag=False):
    # The actual second Majorana is i times the indicated real matrix.
    return [[int(x ^ y == 1 << j)*sign(y, j)*(-1 if imag and y >> j & 1 else 1)
             for y in states] for x in states]


def rot(pairs):
    A = one
    for a, b, imag in pairs:
        T = mat(flip(a, imag), flip(b, imag))
        A = mat(total(scale(one, 3), scale(T, -4 if imag else 4)), A)
    assert mat(tr(A), A) == scale(one, 25**len(pairs))
    return A, 25**len(pairs)


def annihilate(v, J):
    for j in reversed(bits(J)):
        v = [0 if x >> j & 1 else sign(x, j)*v[x ^ (1 << j)] for x in states]
    return v


def boost(a, b, phase):
    # Squared norm after multiplying each exponential by 3.
    v = [x*y for x in a for y in b]
    for j in modes:
        m = 1 << j
        out = []
        for x, y in product(states, repeat=2):
            z = v[x*N+y]
            if (x ^ y) & m:
                z = 5*z + phase*4*sign(x ^ y, j)*v[(x ^ m)*N+(y ^ m)]
            else:
                z *= 3
            out.append(z)
        v = out
    return dot(v, v)


def check_family(pairs, inputs):
    U, u = rot(((1, 2, 0), (0, 2, 1), (1, 3, 1)))
    V, v = rot(((0, 3, 1), (1, 2, 0), (0, 1, 0)))
    norm = u*v*prod(a*a+b*b for a, b in pairs)
    d = [prod(a if x >> j & 1 else b for j, (a, b) in enumerate(pairs))
         for x in states]
    completeness = scale(one, 0)
    deg = [[0]*(L+1) for _ in inputs]
    prob = [0]*len(inputs)
    counters = [0, 0, 0, 0]
    for y in states:
        F = one
        for j in bits(y):
            F = mat(F, flip(j))
        A, B = mat(U, F), mat(V, F)
        K = mat(columns(A, d), tr(B))
        assert K == mat(columns(U, [d[x ^ y] for x in states]), tr(V))
        kt = mat(tr(K), K)
        completeness = total(completeness, kt)
        for j, imag in product(modes, (False, True)):
            W = flip(j, imag)
            C, D = mat(mat(A, W), tr(A)), mat(mat(B, W), tr(B))
            actual = mat(mat(mat(tr(K), C), K), D)
            if imag:
                actual = scale(actual, -1)
            expected = [d[x]*d[x ^ (1 << j)] for x in states]
            # Clear u,v from the transformed Majoranas and from K*K.
            assert actual == scale(mat(columns(B, expected), tr(B)), u*u*v)
            a, b = pairs[j]
            for x in states:
                assert b*expected[x] >= a*d[x]**2
                assert expected[x] >= (x >> j & 1)*d[x]**2
            counters[0] += 1
        for t, vectors in enumerate(inputs):
            # The vectors are columns of an unnormalized purification.
            right = [apply(tr(B), col) for col in vectors]
            P = [[z*w for z, w in zip(d, col)] for col in right]
            p = sum(dot(a, a) for a in P)
            assert u*p == sum(dot(a, a) for a in (apply(K, col) for col in vectors))
            prob[t] += u*p
            counters[1] += p == 0
            for J in states:
                k = J.bit_count()
                if p:
                    deg[t][k] += u*d[0]**2*sum(col[J]**2 for col in right)
                Q = [[z*w for z, w in zip(d, annihilate(col, J))] for col in right]
                mass = sum(col[x]**2 for col in P for x in states if x & J == J)
                assert all(col[x] == 0 for col in Q for x in states if x & J)
                assert sum(dot(a, a) for a in Q) >= mass
                pos, neg = (sum(boost(a, b, sign_) for a, b in product(P, Q))
                            for sign_ in (1, -1))
                # cosh(2 theta)=5/3, so cosh(4 theta)=41/9.
                assert pos*neg >= 9**(2*(L-k))*41**(2*k)*mass**4
                counters[2] += 1
                counters[3] += mass > 0
    assert completeness == scale(one, norm)
    for t, vectors in enumerate(inputs):
        assert prob[t] == norm*sum(dot(col, col) for col in vectors)
        assert all(mass <= prob[t]*comb(2*L, k) for k, mass in enumerate(deg[t]))
    return counters


def main():
    assert __debug__
    tests = [
        [one[0]],
        [[int(i == 0 or i == N-1) for i in states]],
        [[(i-4)*int(i.bit_count() % 2 == 1) for i in states]],
        [[i-3 for i in states], [i*i+2 for i in states]],
    ]
    families = [((0, 2), (1, 2), (2, 3), (3, 3)),
                ((0, 1), (0, 1), (0, 1), (0, 1)),
                ((1, 3), (2, 5), (1, 4), (4, 5))]
    counts = [sum(col) for col in zip(*(check_family(ps, tests) for ps in families))]
    assert counts[1] > 0 and counts[3] > 0
    print("flip identities", counts[0], "records of zero mass", counts[1])
    print("two-copy inequalities", counts[2], "positive lower bounds", counts[3])
    print("completeness and degree bounds passed for", len(families), "instruments")


if __name__ == "__main__":
    main()
