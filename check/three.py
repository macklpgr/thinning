"""Theorem 11: three colours on 14 vertices. All paths of one colour have at most 2 edges, and every 5 vertices contain
a red triple. The table is the one in the paper: row i lists the digits of the pairs i,j for j = i+1,...,14. The digit
k stands for the three bits of k-1. A triple u<v<w gets the first colour whose bit is 0 at uv and 1 at vw."""
from itertools import combinations
TABLE = """1115551111155 325552222255 25522555222 5355353533 322222266 27262666 3667366 664644 77444 4444 666 77 8""".split()
n = 14
bits = {(i, i + 1 + k): tuple(int(b) for b in format(int(x) - 1, '03b')) for i, row in enumerate(TABLE) for k, x in enumerate(row)}
assert len(bits) == 91 and all(len(row) == 13 - i for i, row in enumerate(TABLE))
def colour(bits):
    col = {}
    for u, v, w in combinations(range(n), 3):
        up = [c for c in range(3) if bits[u, v][c] < bits[v, w][c]]
        if not up: return None
        col[u, v, w] = up[0]
    return col
def longest(col, c):                                # edges of a longest path of colour c, from the triples alone
    L = {}
    for j in range(n):
        for i in range(j): L[i, j] = 1 + max([L[h, i] for h in range(i) if col[h, i, j] == c] or [0])
    return max(L.values())
def without_red(col, k): return sum(all(col[t] for t in combinations(s, 3)) for s in combinations(range(n), k))
col = colour(bits); lengths = [longest(col, c) for c in range(3)]; four, five = without_red(col, 4), without_red(col, 5)
print(f'three colours, 14 vertices: longest paths {lengths}, sets without a red triple: {four} with 4 vertices, {five} with 5')
bad = sum(1 for e in bits if (c := colour({**bits, e: tuple(1 - b for b in bits[e])})) and not without_red(c, 5))
print(f'control: after changing one entry of the table, {bad} of 91 tables still work')
raise SystemExit(not (max(lengths) == 2 and four and not five and bad < 91))
