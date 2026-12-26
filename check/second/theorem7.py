"""Second test of Theorem 7, Corollaries 8 and 9, the remark on levels and the example before Corollary 9.

Written from the statements in the paper, without the programs in the folder above. Exact arithmetic, standard
library only. The numbers F(r) come from a flow, but nothing depends on the flow being right:

- the flow of value r is taken apart into r cups; the program checks that they are cups, that they occupy disjoint
  sets of gaps, and that they have F(r) edges in total. The same for caps, in the point set reflected in the x-axis.
- for every j from -D-2 to C+2 it computes integer prices of the gaps with total sum_r max(lambda_r - j, 0), and
  checks on the list of ALL cups that a cup with m edges pays at least m - j. The two facts prove each other optimal.
- for j = C-1 the gaps with a positive price meet all longest cups, and there are as many of them as compatible
  longest cups. This is Corollary 8.
Control: if one unit of one price is taken away, some cup has to pay too little.
"""
import random, sys
from fractions import Fraction as Q
from itertools import combinations
from math import comb

def slopes(P):
    """slope of each pair, or None if two points or two slopes coincide"""
    if len({x for x, _ in P}) < len(P): return None
    s = {(i, j): Q(P[j][1] - P[i][1], P[j][0] - P[i][0]) for i, j in combinations(range(len(P)), 2)}
    return s if len(set(s.values())) == len(s) else None

def gaps_of(path, s, cuts):
    """the gaps (point, number) that the walker of a cup occupies; gap k of i lies between cuts[i][k-1] and cuts[i][k]"""
    out = set(); jumps = [s[e] for e in zip(path, path[1:])]
    for k, i in enumerate(path):
        lo = cuts[i].index(jumps[k - 1]) + 1 if k else 0
        hi = cuts[i].index(jumps[k]) if k < len(jumps) else len(cuts[i])
        out |= {(i, g) for g in range(lo, hi + 1)}
    return frozenset(out)

def all_cups(n, s):
    out = []
    def go(p):
        out.append(tuple(p))
        for k in range(p[-1] + 1, n):
            if len(p) == 1 or s[p[-2], p[-1]] < s[p[-1], k]: go(p + [k])
    for i in range(n): go([i])
    return out

class Network:
    """arcs [from, to, capacity left, gain, name]; arc a^1 is the reverse of arc a"""
    def __init__(self, n, s, cuts):
        self.node = {'S': 0, 'T': 1}; self.arcs = []; self.n = n
        for (i, j), t in s.items(): self.add((i, t), (j, t), n, 1, ('jump', i, j))
        for i in range(n):
            chain = ['S'] + [(i, t) for t in cuts[i]] + ['T']
            for g in range(n): self.add(chain[g], chain[g + 1], 1, 0, ('gap', i, g))
    def add(self, u, v, cap, gain, name):
        u, v = (self.node.setdefault(x, len(self.node)) for x in (u, v))
        self.arcs += [[u, v, cap, gain, name], [v, u, 0, -gain, None]]
    def potential(self, extra, start):
        """longest distances by repeated relaxation over the arcs with capacity left and the extra arcs"""
        d = start; last = [None] * len(self.node)
        A = [(a, x[0], x[1], x[3]) for a, x in enumerate(self.arcs) if x[2]] + [(None, u, v, g) for u, v, g in extra]
        for _ in range(len(d) + 1):
            new = False
            for a, u, v, g in A:
                if d[u] is not None and (d[v] is None or d[u] + g > d[v]): d[v] = d[u] + g; last[v] = a; new = True
            if not new: return d, last
        raise ValueError('positive cycle')
    def augment(self):
        d, last = self.potential([], [0] + [None] * (len(self.node) - 1)); v = 1
        while v: a = last[v]; self.arcs[a][2] -= 1; self.arcs[a ^ 1][2] += 1; v = self.arcs[a][0]
    def used(self):
        """the jumps and gaps with flow"""
        use = [x[4] for a, x in enumerate(self.arcs) if x[4] and self.arcs[a ^ 1][2]]
        jump = {e[1:] for e in use if e[0] == 'jump'}; gap = {e[1:] for e in use if e[0] == 'gap'}
        return jump, gap
    def prices(self, r, j):
        """integer prices from potentials: gain 1 along jumps, at most j from S to T, equality if there is flow"""
        d, _ = self.potential([(1, 0, -j)] + ([(0, 1, j)] if r else []), [0] * len(self.node))
        p = {x[4][1:]: max(0, d[x[0]] - d[x[1]]) for x in self.arcs if x[4] and x[4][0] == 'gap'}
        return {g: x for g, x in p.items() if x}

def split(n, s, cuts, jump, gap):
    """the walkers of a flow, followed in time"""
    paths = {i: [i] for i in range(n) if (i, 0) in gap}
    for i, j in sorted(jump, key=s.get): p = paths.pop(i); assert j not in paths; paths[j] = p + [j]
    return list(paths.values())

def best(P, s, bad):
    """F(0..n), its cups checked, the networks with a flow of value r replayed for the prices"""
    n = len(P); cuts = [sorted(t for e, t in s.items() if i in e) for i in range(n)]
    cups = [(len(p) - 1, gaps_of(p, s, cuts)) for p in all_cups(n, s)]
    F = [0]; N = Network(n, s, cuts); nets = [[x[:] for x in N.arcs]]
    for r in range(1, n + 1):
        N.augment(); nets.append([x[:] for x in N.arcs]); W = split(n, s, cuts, *N.used())
        G = [gaps_of(p, s, cuts) for p in W]
        bad.append(not (len(W) == r and len(set().union(*G)) == sum(map(len, G))
                        and all(s[p[k - 1], p[k]] < s[p[k], p[k + 1]] for p in W for k in range(1, len(p) - 1))))
        F.append(sum(len(p) - 1 for p in W))
    return F, cups, N, nets

def levels(P, s):
    """r walkers start at the r lowest points and jump whenever they can; count[r] is the number of jumps"""
    n = len(P); count = [0] * (n + 1); ok = True; time = sorted(s, key=s.get)
    for r in range(n + 1):
        at = set(range(r)); pairs = {e for e in s if r - 1 == sum(P[k][1] - P[e[0]][1] < s[e] * (P[k][0] - P[e[0]][0])
                                                                  for k in range(n) if k not in e)}
        for a, (i, j) in enumerate(time):
            jump = i in at and j not in at; ok &= jump == ((i, j) in pairs); count[r] += jump
            if jump: at ^= {i, j}
            t = (s[time[a]] + s[time[a + 1]]) / 2 if a + 1 < len(time) else s[time[a]] + 1
            ok &= at == set(sorted(range(n), key=lambda k: P[k][1] - t * P[k][0])[:r])
    return ok, count

def test(P, count):
    s = slopes(P); n = len(P); bad = []
    F, cups, N, nets = best(P, s, bad); G, caps, _, _ = best([(x, -y) for x, y in P], {e: -t for e, t in s.items()}, bad)
    C, D = max(m for m, _ in cups), max(m for m, _ in caps); lam = [F[r] - F[r - 1] for r in range(1, n + 1)]
    bad.append(not (all(G[n - r] == F[r] for r in range(n + 1)) and lam == sorted(lam, reverse=True) and F[n] == 0
                    and lam[0] == C and lam[-1] == -D and lam.count(C) * (C + D) <= D * n
                    and lam.count(C) >= n - comb(C - 1 + D, D) and lam.count(-D) >= n - comb(C + D - 1, C)))
    for j in range(-D - 2, C + 3):
        r = sum(x > j for x in lam); N.arcs = nets[r]; p = N.prices(r, j)
        fair = lambda p: all(sum(p.get(g, 0) for g in gs) >= m - j for m, gs in cups)
        bad.append(not (fair(p) and sum(p.values()) == F[r] - j * r)); count['prices'] += 1
        if p: g = random.choice(sorted(p)); count['control'] += 1; bad.append(fair({**p, g: p[g] - 1}))
        if j == C - 1: bad.append(not (len(p) == lam.count(C) and all(gs & p.keys() for m, gs in cups if m == C)))
    if n == comb(C + D, C): count['extremal'] += 1; bad.append(lam != [C] * (n * D // (C + D)) + [-D] * (n * C // (C + D)))
    ok, L = levels(P, s); bad.append(not (ok and all(x <= y <= min(r * C, (n - r) * D) for r, (x, y) in enumerate(zip(L, F)))))
    count['strict'] += L != F; count['sets'] += 1; count['bad'] += sum(bad)
    return lam, cups, C, D

def random_points(n):
    while True:
        k = random.randrange(3); X = [random.randrange(10 ** 4) for _ in range(n)]
        P = sorted((x, [random.randrange(10 ** 4), (1 - 2 * (n % 2)) * (x - 5000) ** 2 // 5000 + random.randrange(500),
                        4000 * (x // 2500 % 2) + random.randrange(2000)][k]) for x in X)
        if slopes(P): return P

def extremal(c, d):
    """Erdos and Szekeres: B(c-1,d) and B(c,d-1) points, the second set far to the upper right along a steep line"""
    if not c or not d: return [(Q(0), Q(0))]
    A, Z = extremal(c - 1, d), extremal(c, d - 1)
    def small(P):                                            # flatten into a box of width 1 with slopes at most 1
        w = max(x for x, _ in P) or 1; t = max([abs(x) for x in (slopes(P) or {}).values()] or [1]) or 1
        return [(x / w, y / w / t) for x, y in P]
    e = Q(random.randrange(1, 1000), 10 ** 6)                  # avoids parallel lines
    return small(A) + [(x * (1 + e) + 2, y * (1 + e / 3) + 9 + e) for x, y in small(Z)]

def fan(m):
    """the example before Corollary 9 with delta = 1/100, both rows bent to caps"""
    b = [Q(i * i, 10 ** 5) + Q(i ** 3, 10 ** 8) for i in range(m + 1)]
    return [(-1 + Q(i, 100), 2 * i - b[i]) for i in range(1, m + 1)] + [(Q(0), Q(0))] + \
           [(1 + Q(i, 100), 1 - 2 * i - b[i] * 11 / 10) for i in range(1, m + 1)]

if __name__ == '__main__':
    random.seed(7); count = dict.fromkeys(('sets', 'bad', 'prices', 'control', 'extremal', 'strict'), 0)
    for n, k in ((2, 3), (3, 20), (4, 60), (5, 100), (6, 100), (7, 60), (8, 30), (9, 10)):
        for _ in range(k): test(random_points(n), count)
    print(f"Theorem 7, random points: {count['sets']} sets with 2-9 points, {count['prices']} price systems, "
          f"{count['extremal']} sets with B(C,D) points, {count['bad']} violations")
    print(f"control: {count['control']} price systems with one unit less, all fail")
    print(f"levels: F is larger than the number of pairs for some r in {count['strict']} sets")
    for c, d in ((1, 4), (2, 2), (3, 2), (2, 3), (4, 2), (3, 3)):
        lam, _, C, D = test(extremal(c, d), count); count['bad'] += (C, D) != (c, d)
        print(f"Corollary 9, C={c} D={d}: {len(lam)} points, {lam.count(c)} entries {c} and {lam.count(-d)} entries {-d}")
    lam = test([(0, 7), (1, 7), (2, 0), (3, 8), (4, 4), (5, 5)], count)[0]; print("Figure 2:", lam)
    for m in (2, 3, 4):
        lam, cups, C, _ = test(fan(m), count); one = all(any(g[0] == m for g in gs) for k, gs in cups if k == C)
        count['bad'] += not (C == 2 and one and lam.count(2) == m)
        print(f"example with m={m}: longest cups {C} edges, all through the origin: {one}, compatible: {lam.count(2)}")
    print(f"violations in total: {count['bad']}"); sys.exit(count['bad'] > 0)
