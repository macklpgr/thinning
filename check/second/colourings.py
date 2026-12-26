"""Second test of Theorem 1, Corollaries 2, 4, 5 and the remark after Lemma 6.

Written from the statements in the paper, without the programs in the folder above. It does not use the sets P and Q
or any other part of the proofs. Exact arithmetic, standard library only.

Theorem 1:   for each colouring and all a <= C, b <= D an exact simplex method looks for a distribution on the subsets
             that satisfy the two bounds and contain every vertex with exactly the stated probability.
Corollaries: the smallest set that meets all longest paths is found by trying all sets in order of size.
Controls:    in a colouring with B(C,D) vertices no probability can be raised by 1/1000 (this is the second half of
             Theorem 1), and three false variants of the corollaries have to fail for some colouring.
"""
import random, sys
from fractions import Fraction as Q
from itertools import combinations
from math import comb

def B(a, b): return comb(a + b, a)

class Colouring:
    """col maps each triple to 1 (positive) or 0 (negative). All paths are listed from the definition."""
    def __init__(self, n, col):
        self.n = n
        self.paths = [[p for k in range(1, n + 1) for p in combinations(range(n), k)
                       if all(col[p[i:i + 3]] == s for i in range(k - 2))] for s in (0, 1)]
        self.len = [[max(len(p) - 1 for p in self.paths[s] if v in p) for v in range(n)] for s in (0, 1)]
        self.top = [max(self.len[s]) for s in (0, 1)]
        self.longest = [[p for p in self.paths[s] if len(p) - 1 == self.top[s]] for s in (0, 1)]

def mask(p): return sum(1 << v for v in p)

def solvable(A, b):
    """is there x >= 0 with A x = b, for b >= 0? First phase of the simplex method with Bland's rule"""
    m, n = len(A), len(A[0]); basis = [n + i for i in range(m)]
    T = [[Q(x) for x in A[i]] + [Q(i == j) for j in range(m)] + [Q(b[i])] for i in range(m)]
    z = [sum(T[i][j] for i in range(m)) for j in range(n)] + [Q(0)] * m + [sum(Q(x) for x in b)]
    while True:
        e = next((j for j in range(n) if z[j] > 0), None)
        if e is None: break
        r = min((T[i][-1] / T[i][e], basis[i], i) for i in range(m) if T[i][e] > 0)[2]
        T[r] = [x / T[r][e] for x in T[r]]
        for i in range(m):
            if i != r and T[i][e]: f = T[i][e]; T[i] = [x - f * y for x, y in zip(T[i], T[r])]
        f = z[e]; z = [x - f * y for x, y in zip(z, T[r])]; basis[r] = e
    if z[-1]: return False
    x = [Q(0)] * n
    for i in range(m):
        if basis[i] < n: x[basis[i]] = T[i][-1]
    assert min(x) >= 0 and all(sum(a * y for a, y in zip(A[i], x)) == b[i] for i in range(m))
    return True

def theorem1(K, count):
    n = K.n; (d, c), (D, C) = K.len, K.top; sets = range(1 << n)
    inside = [[0] * (1 << n) for _ in (0, 1)]                  # length of a longest path inside each subset
    for s in (0, 1):
        for p in K.paths[s]: inside[s][mask(p)] = len(p) - 1
        for v in range(n):
            for S in sets:
                if S >> v & 1: inside[s][S] = max(inside[s][S], inside[s][S ^ 1 << v])
    for a in range(C + 1):
        for b in range(D + 1):
            good = [S for S in sets if inside[1][S] <= a and inside[0][S] <= b]
            A = [[S >> v & 1 for S in good] for v in range(n)] + [[1] * len(good)]
            p = [Q(B(min(a, c[v]), min(b, d[v])), B(c[v], d[v])) for v in range(n)]
            count['programs'] += 1; count['bad'] += not solvable(A, p + [1])
            if n == B(C, D) and (a, b) != (C, D):
                for v in range(n):
                    count['raised'] += 1
                    count['bad'] += solvable(A, [p[u] + Q(u == v, 1000) for u in range(n)] + [1])

def corollaries(K, count):
    n = K.n; count['colourings'] += 1
    lym = sum(Q(1, B(K.len[1][v], K.len[0][v])) for v in range(n)); count['bad'] += lym > 1; count['lym1'] += lym == 1
    if K.top[0] > 1 and K.top[1] > 1: count['false2'] += sum(Q(1, B(K.len[1][v], K.len[0][v]) - 1) for v in range(n)) > 1
    for s in (0, 1):                                           # s is the colour whose longest paths are to be met
        c, d, C, D = K.len[s], K.len[1 - s], K.top[s], K.top[1 - s]
        L = [mask(p) for p in K.longest[s]]
        least = next(k for k in range(n + 1) if any(all(S & m for m in L) for S in map(mask, combinations(range(n), k))))
        edges = {e for p in K.longest[s] for e in zip(p, p[1:])}
        star = [0] * n                                         # d*(v) of the remark after Lemma 6
        for p in K.paths[1 - s]:
            for e in zip(p, p[1:]):
                if e in edges:
                    for v in e: star[v] = max(star[v], len(p) - 1)
        on = [v for v in range(n) if c[v] == C]
        bound = sum(Q(d[v], C + d[v]) for v in on); sharper = sum(Q(star[v], C + star[v]) for v in on)
        count['bad'] += not (least <= sharper <= bound <= Q(D * n, C + D) and all(star[v] >= 1 for v in on))
        count['smaller'] += sharper < bound; count['better'] += sharper // 1 < bound // 1; count['equal'] += least == sharper
        count['false4'] += least > Q(D * n, C + D) - 1
        gap = B(C, D) - n
        if min(c) < C:
            count['bad'] += gap <= 1; count['false5'] += gap <= 2
            if D >= 2: count['bad'] += gap < Q(2 * (C + D), C + 1) - 1         # the sentence after Corollary 5

def all_colourings(n):
    T = list(combinations(range(n), 3))
    for m in range(1 << len(T)): yield {t: m >> i & 1 for i, t in enumerate(T)}

def random_colouring(n):
    """random triples, a random point set, or triples coloured by a random order of the pairs"""
    kind, p = random.randrange(3), random.random()
    y = [random.randrange(10 ** 6) for _ in range(n)]; w = {e: random.random() for e in combinations(range(n), 2)}
    f = [lambda i, j, k: random.random() < p, lambda i, j, k: (y[j] - y[i]) * (k - j) < (y[k] - y[j]) * (j - i),
         lambda i, j, k: w[i, j] < w[j, k]][kind]
    return {t: int(f(*t)) for t in combinations(range(n), 3)}

def extremal(c, d):
    """B(c,d) vertices, positive paths with at most c edges, negative ones with at most d: a left and a right part"""
    if not c or not d: return 1, {}
    (m, L), (k, R) = extremal(c - 1, d), extremal(c, d - 1)
    col = {**L, **{tuple(v + m for v in t): x for t, x in R.items()}}
    for t in combinations(range(m + k), 3):
        if t[0] < m <= t[2]: col[t] = int(t[1] < m)
    return m + k, col

def delete(n, col, X):
    keep = [v for v in range(n) if v not in X]
    return len(keep), {t: col[tuple(keep[i] for i in t)] for t in combinations(range(len(keep)), 3)}

if __name__ == '__main__':
    random.seed(20261226); total = 0
    count = dict.fromkeys(('programs', 'raised', 'bad'), 0); N = 0
    for n in range(1, 6):
        for col in all_colourings(n): theorem1(Colouring(n, col), count); N += 1
    for n, k in ((6, 30), (7, 8)):
        for _ in range(k): theorem1(Colouring(n, random_colouring(n)), count); N += 1
    theorem1(Colouring(*extremal(2, 2)), count); N += 1
    print(f"Theorem 1: {N} colourings, {count['programs']} linear programs, {count['raised']} with one probability raised, "
          f"{count['bad']} violations"); sys.stdout.flush()
    total += count['bad'] + (count['raised'] == 0)

    count = dict.fromkeys(('colourings', 'bad', 'lym1', 'false2', 'smaller', 'better', 'equal', 'false4', 'false5'), 0)
    for n in range(2, 6):
        for col in all_colourings(n): corollaries(Colouring(n, col), count)
    for n, k in ((6, 800), (7, 400), (8, 150), (9, 50)):
        for _ in range(k): corollaries(Colouring(n, random_colouring(n)), count)
    for c, d in ((2, 2), (3, 2), (2, 3)):                      # largest colourings with 0, 1 or 2 vertices deleted
        n, col = extremal(c, d)
        for k in (0, 1, 2):
            for X in combinations(range(n), k): corollaries(Colouring(*delete(n, col, X)), count)
    print(f"Corollaries 2, 4, 5: {count['colourings']} colourings, {count['bad']} violations, sum equal to 1 in {count['lym1']}")
    print(f"remark after Lemma 6: bound smaller in {count['smaller']} of {2 * count['colourings']} cases, "
          f"smaller after rounding down in {count['better']}, attained in {count['equal']}")
    print(f"controls, false variants of Corollaries 2, 4, 5 fail in {count['false2']}, {count['false4']}, {count['false5']} cases")
    total += count['bad'] + sum(count[k] == 0 for k in ('false2', 'false4', 'false5'))
    sys.exit(total > 0)
