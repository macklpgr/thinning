"""Exact test of the packing theorem for cups and caps, from the definitions. Standard library only.

Points 0..n-1 are sorted by x. A walker stands on a point; when the sweep reaches the slope of the pair
i<j it may jump from i to j if j is free. F[r] is the largest number of jumps r walkers can make together.
Everything below is computed by looking at all sets of occupied points, with integer arithmetic.

  python3 packing.py            random point sets on 3 to 9 points and extremal sets with 6 and 10 points
  python3 packing.py show 2 2   one best packing of the extremal set with at most 2 edges in a cup and in a cap
"""
import sys, random
from fractions import Fraction as Q
from itertools import combinations
from math import comb

def slope(p, q): return Q(q[1] - p[1], q[0] - p[0])

def generic(P):
    if len(set(p[0] for p in P)) < len(P): return False
    s = [slope(p, q) for p, q in combinations(P, 2)]
    return len(set(s)) == len(s)

def events(P, cups=True):
    """pairs in the order of the sweep: cups jump i->j at rising slopes, caps j->i at rising slopes"""
    E = sorted(combinations(range(len(P)), 2), key=lambda e: slope(P[e[0]], P[e[1]]))
    return E if cups else [(j, i) for i, j in E]

def profile(n, E):
    """F[r] for all r, by dynamic programming over all sets of occupied points"""
    best = [0] * (1 << n)                       # best[S] = most jumps so far with S occupied now
    for i, j in E:
        a, b = 1 << i, 1 << j
        for S in range(1 << n):
            if S & b and not S & a:             # S after a jump i->j
                x = best[S ^ a ^ b] + 1
                if x > best[S]: best[S] = x
    F = [0] * (n + 1)
    for S, x in enumerate(best): r = bin(S).count('1'); F[r] = max(F[r], x)
    return F

def longest(P, sign):
    """edges of a longest cup (sign 1) or cap (sign -1), by its definition with consecutive slopes"""
    n = len(P); m = {}
    for i, j in sorted(combinations(range(n), 2), key=lambda e: e[1]):
        m[i, j] = 1 + max([m[h, i] for h in range(i) if sign * (slope(P[i], P[j]) - slope(P[h], P[i])) > 0] or [0])
    return max(m.values())

def spans(P, c):
    """all cups with c edges, each as the set of gaps (point, number of its events already passed) that it occupies"""
    n = len(P); E = events(P); seen = [0] * n; when = {}
    for i, j in E:
        when[i, j] = (seen[i], seen[j]); seen[i] += 1; seen[j] += 1
    out = []
    def go(path, used, k):
        v = path[-1]
        if len(path) == c + 1: out.append(frozenset(used | {(v, g) for g in range(k, n)})); return
        for w in range(v + 1, n):
            a, b = when[v, w]
            if a >= k: go(path + [w], used | {(v, g) for g in range(k, a + 1)}, b + 1)
    for v in range(n): go([v], frozenset(), 0)
    return out

def min_hit(sets):
    """fewest elements meeting every set, by branching on a set that is not met yet"""
    best = [len(sets) if sets else 0]
    def go(rest, k):
        if not rest: best[0] = min(best[0], k); return
        lower = 0; free = set()                  # disjoint sets give a lower bound
        for s in sorted(rest, key=len):
            if not (s & free): lower += 1; free |= s
        if k + lower >= best[0]: return
        for x in min(rest, key=len): go([s for s in rest if x not in s], k + 1)
    go(sets, 0); return best[0]

def extremal(c, d):
    """the Erdos-Szekeres set with binom(c+d, c) points, at most c edges in a cup and d in a cap"""
    if not c or not d: return [(0, 0)]
    L, R = extremal(c - 1, d), extremal(c, d - 1)
    s = 1 + max([abs(slope(p, q)) for X in (L, R) for p, q in combinations(X, 2)] or [0])
    w = 1 + max(p[0] for p in L) - min(p[0] for p in R)
    h = max(abs(p[1]) for p in L + R); total = max(p[0] for p in R) + w - min(p[0] for p in L)
    return L + [(x + w, y + int(2 * h + (s + 1) * total) + 1) for x, y in R]

def fan(m):
    """2m+1 points whose longest cups have 2 edges and all pass through the middle point, m of them compatible"""
    k = 40 * m
    return ([(-100 * k + i, 2 * i * k * 10 - i * i) for i in range(1, m + 1)] + [(0, 0)]
            + [(100 * k + i, -(2 * i - 1) * k * 10 - i * i) for i in range(1, m + 1)])

def jiggle(P, rng):
    """scale up and move by tiny amounts until all slopes differ; signs of triples must not change"""
    sg = lambda A: [(A[j][0]-A[i][0])*(A[k][1]-A[i][1]) > (A[j][1]-A[i][1])*(A[k][0]-A[i][0]) for i, j, k in combinations(range(len(A)), 3)]
    while True:
        A = [(x * 10**6 + rng.randrange(1000), y * 10**6 + rng.randrange(1000)) for x, y in P]
        if generic(A) and sg(A) == sg(P): return A

def level_pairs(P):
    """L[r] = number of pairs whose line has exactly r-1 points below it"""
    n = len(P); L = [0] * (n + 1)
    for i, j in combinations(range(n), 2):
        s = slope(P[i], P[j])
        L[1 + sum(P[k][1] - P[i][1] < s * (P[k][0] - P[i][0]) for k in range(n) if k not in (i, j))] += 1
    return L

def check(P, gaps=True):
    n = len(P); F = profile(n, events(P)); G = profile(n, events(P, False)); c, d = longest(P, 1), longest(P, -1)
    lam = [F[i + 1] - F[i] for i in range(n)]
    ok = (F[0] == F[n] == 0 and all(G[s] == F[n - s] for s in range(n + 1)) and lam == sorted(lam, reverse=True)
          and lam[0] == c and lam[-1] == -d)
    M = lam.count(c); L = level_pairs(P)
    ok &= all(L[r] <= F[r] <= min(r * c, (n - r) * d) for r in range(n + 1))
    ok &= M * (c + d) <= n * d
    ok &= M >= n - comb(c - 1 + d, d) and lam.count(-d) >= n - comb(c + d - 1, c)     # many points force many compatible cups
    if gaps:
        S = spans(P, c); ok &= min_hit(S) == M                          # packing = gaps needed to meet all longest cups
        ok &= min_hit([frozenset(v for v, _ in s) for s in S]) <= M     # points needed is at most that
    return ok, lam, c, d

if __name__ == '__main__':
    rng = random.Random(1926)
    if sys.argv[1:2] == ['show']:
        P = jiggle(extremal(int(sys.argv[2]), int(sys.argv[3])), rng); print(P, check(P, False)[1]); sys.exit()
    bad = tests = wrong = 0
    for n, k in ((3, 40), (4, 80), (5, 120), (6, 120), (7, 60), (8, 24), (9, 6)):
        for _ in range(k):
            P = sorted((rng.randrange(1000), rng.randrange(1000)) for _ in range(n))
            if not generic(P): continue
            ok, lam, c, d = check(P, n <= 7); tests += 1; bad += not ok
            wrong += lam != [-x for x in reversed(lam)]                  # control: a symmetric list would be a false claim
    print(f'random sets: {tests} tested, {bad} violations; the false claim "the list is symmetric" fails for {wrong}')
    for c, d in ((2, 2), (3, 2), (2, 3), (1, 5)):
        n = comb(c + d, c); P = jiggle(extremal(c, d), rng); ok, lam, a, b = check(P, n <= 6)
        good = ok and (a, b) == (c, d) and lam == [c] * (n * d // (c + d)) + [-d] * (n * c // (c + d))
        print(f'extremal set with {n} points: list {lam}, as predicted: {good}'); bad += not good
    forced = sharp = small = 0
    for c, d in ((2, 2), (3, 2), (2, 3)):
        E = jiggle(extremal(c, d), rng)
        for _ in range(40):
            P = sorted(rng.sample(E, rng.randrange(comb(c - 1 + d, d) + 1, len(E)))); ok, lam, a, b = check(P, False)
            k = len(P) - comb(a - 1 + b, b); forced += k > 0; sharp += k > 0 and lam.count(a) == k; small += lam.count(a) <= k; bad += not ok
    print(f'parts of extremal sets: 120 tested, {forced} with n = B(C-1,D)+k and k > 0, exactly k compatible longest cups in {sharp};',
          f'the false claim "always more than k" fails for {small}')
    for m in (2, 3):
        P = fan(m); ok, lam, c, d = check(P); S = [frozenset(v for v, _ in s) for s in spans(P, c)]
        good = ok and generic(P) and c == 2 and lam.count(2) == m and min_hit(S) == 1
        print(f'fan with {2*m+1} points: list {lam}, one point meets all longest cups, as predicted: {good}'); bad += not good
    sys.exit(bad > 0)
