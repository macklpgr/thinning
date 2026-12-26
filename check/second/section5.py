"""Second test of Section 5: Theorem 12 with the two small tables in its proof, and Proposition 11.

Written from the paper, without the programs in the folder above. The tables are read from ../../paper/main.tex.

Theorem 12:     the colours are given by the rule in the proof and everything is checked by listing all sets of four and
                five vertices. Every vertex lies on a path with two edges of each colour, so the local lengths are
                2, 2, 2 as well. The digits in the first small table and the bounds in the second one are computed again.
                Controls: some four vertices have no red triple, and most damaged tables fail.
Proposition 11: ALL ways to divide the triples of 4 or 5 vertices into classes, with any number of colours. For 6
                vertices the terms are at most 1/6 unless some vertex has all its triples in one colour, so only these
                colourings are listed, again with any number of colours; by symmetry it is vertex 1, 2 or 3. J is taken
                with the three longest sides only, which can make the sum larger but not smaller.
                Control: if J is replaced by J - 1, some sum exceeds 1.
"""
import os, re, sys
from functools import lru_cache
from itertools import combinations
from math import lcm

tex = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'paper', 'main.tex')).read()
def table(start):
    body = tex[tex.index(start):]; body = body[:body.index(r'\end{tabular}')].replace(r'\hline', '')
    return [[x.strip() for x in row.split('&')] for row in body.split(r'\\') if row.strip()]

head, *rows = table(r'$i\backslash j$')
digit = {(int(r[0]), int(j)): int(x) for r in rows for j, x in zip(head[1:], r[1:]) if x}
V = range(1, 15); assert set(digit) == set(combinations(V, 2)) and set(digit.values()) <= set(range(1, 9))

def theorem12(digit):
    """(everything holds, triples of each colour, four-sets without a red triple, five-sets without a red triple)"""
    bit = lambda e, k: digit[e] - 1 >> 2 - k & 1; col = {}
    for u, v, w in combinations(V, 3):
        k = [k for k in range(3) if not bit((u, v), k) and bit((v, w), k)]
        if not k: return False, None, None, None
        col[u, v, w] = k[0]
    short = all(col[a, b, c] != col[b, c, d] for a, b, c, d in combinations(V, 4))
    local = all({col[t] for t in col if v in t} == {0, 1, 2} for v in V)
    free = [sum(all(col[t] for t in combinations(S, 3)) for S in combinations(V, m)) for m in (4, 5)]
    return short and local and not free[1], [list(col.values()).count(k) for k in range(3)], *free

def small_tables():
    head, first, second = table('$v$&2&3'); ok = [int(x) for x in head[1:]] == list(range(2, 14))
    inside = lambda x, y: (x - 1) & ~(y - 1) == 0               # the bits of the digit x are among those of y
    for v, up, down in zip(range(2, 14), first[1:], second[1:]):
        U = {digit[u, v] for u in range(1, v)}; W = {digit[v, w] for w in range(v + 1, 15)}
        ok &= {int(x) for x in up.split(',')} == {x for x in U if not any(x != y and inside(x, y) for y in U)}
        ok &= {int(x) for x in down.split(',')} == {x for x in W if not any(x != y and inside(y, x) for y in W)}
        ok &= not any(inside(y, x) for x in U for y in W)
    head, first, second = table('$k$&0&1--4')
    def largest(X, one):                                       # most elements of X with only 1-pairs, or only 0-pairs
        return max(m for m in range(len(X) + 1) if any(all((digit[e] > 4) == one for e in combinations(S, 2)) for S in combinations(X, m)))
    for cell, a, b in zip(head[1:], first[1:], second[1:]):
        k = [int(x) for x in cell.split('--')]
        for k in range(k[0], k[-1] + 1): ok &= largest(range(1, k + 1), True) <= int(a) and largest(range(k + 1, 15), False) <= int(b)
        ok &= int(a) + int(b) <= 4
    return ok

@lru_cache(None)
def J(a, b, c):
    """down-sets of [a]x[b]x[c], as c layers that shrink"""
    S = []
    def go(h, top):
        if len(h) == a: S.append(h); return
        for x in range(top + 1): go(h + (x,), x)
    go((), b); f = dict.fromkeys(S, 1)
    for _ in range(c - 1): f = {y: sum(f[x] for x in S if all(p <= q for p, q in zip(y, x))) for y in S}
    return sum(f.values())
SIDES = [(a, b, c) for a in range(1, 6) for b in range(1, a + 1) for c in range(1, b + 1)]
L = lcm(*(J(*s) for s in SIDES)); M = lcm(*(J(*s) - 1 for s in SIDES))
TERM = {s: L // J(*s) for s in SIDES}; WRONG = {s: M // (J(*s) - 1) for s in SIDES}
ADD = {(s, x): tuple(sorted(s + (x,), reverse=True)[:3]) for s in SIDES for x in range(1, 6)}

def partitions(n, pure=None):
    """all partitions of the triples; if pure is a vertex, all triples that contain it are in one class.
    Returns the number of partitions, of sums above 1 and equal to 1, and of sums above 1 with J - 1"""
    T = list(combinations(range(n), 3)); free = [t for t in T if pure not in t]; rest = [t for t in T if pure in t]
    seq = [S for k in range(2, n + 1) for S in combinations(range(n), k)]
    def lengths(X):
        c = [1] * n
        for S in seq:
            if all(S[i:i + 3] in X for i in range(len(S) - 2)):
                for v in S: c[v] = max(c[v], len(S) - 1)
        return tuple(c)
    sub = lambda m: {t for i, t in enumerate(free) if m >> i & 1}
    plain = [lengths(sub(m)) for m in range(1 << len(free))]; out = [0, 0, 0, 0]
    def go(left, state):
        if not left:
            s = sum(TERM[x] for x in state); out[0] += 1; out[1] += s > L; out[2] += s == L; out[3] += sum(WRONG[x] for x in state) > M
            return
        low = left & -left; more = m = left ^ low
        while True:
            go(more ^ m, [ADD[x, c] for x, c in zip(state, plain[m | low])])
            if not m: return
            m = (m - 1) & more
    full = (1 << len(free)) - 1
    if pure is None: go(full, [(1, 1, 1)] * n)
    else:
        for m in range(full + 1): go(full ^ m, [(c, 1, 1) for c in lengths(sub(m) | set(rest))])
    return out

if __name__ == '__main__':
    ok, number, four, five = theorem12(digit); small = small_tables()
    print(f"Theorem 12: {len(digit)} digits from main.tex, {number} triples of each colour, all conditions hold: {ok}")
    print(f"sets without a red triple: {four} with 4 vertices, {five} with 5 vertices; small tables in the proof correct: {small}")
    fail = sum(not theorem12({**digit, e: 9 - x})[0] for e, x in digit.items())
    print(f"control: {fail} of {len(digit)} tables with one digit k replaced by 9-k fail"); sys.stdout.flush()
    bad = not (ok and small and four and fail > len(digit) // 2)
    for n, pure in ((4, None), (5, None), (6, 0), (6, 1), (6, 2)):
        seen, above, equal, wrong = partitions(n, pure); bad |= above > 0 or not wrong
        print(f"Proposition 11, {n} vertices{'' if pure is None else f', all triples at vertex {pure + 1} in one colour'}: {seen} "
              f"colourings, sum above 1: {above}, equal to 1: {equal}; control with J-1: above 1 for {wrong}"); sys.stdout.flush()
    sys.exit(bad)
