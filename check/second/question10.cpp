// Second test of Question 10 for three colours, for all colourings of the triples of n vertices (n = 3,...,6).
// Written from the paper, without the program in the folder above.
//
// Method: a colouring is a partition of the set of triples into three classes. For EACH SET X of triples a table holds
// the vector of the numbers c(v), the largest number of edges of a path through v whose consecutive triples are all in
// X. It is found from the definition, by going through all sets of vertices. Then the program goes through all
// partitions {X,Y,Z}: X contains the first triple, Y runs through the subsets of the rest that contain the first
// triple outside X, and Z is what is left. So each colouring is seen once up to renaming the colours.
// J(a,b,c) is counted as the number of down-sets, layer by layer. The sum of 1/J is computed with integers: 2^56/J is
// rounded down, which decides all sums below 1 - 6/2^56, and the others are added as exact fractions.
// Controls: the number of partitions is (3^(m-1)+1)/2 for m triples; if the third colour is ignored and J(a,b,1) is
// used, the sum has to exceed 1 for some colouring of 5 vertices.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
typedef unsigned __int128 Big;
const uint64_t ONE = uint64_t(1) << 56;

// down-sets of [a]x[b]x[c]: c layers, each a down-set of [a]x[b] inside the one before, given by its column heights
long downsets(int a, int b, int c) {
    vector<vector<int>> S; vector<int> h(a);
    auto list = [&](auto self, int i, int top) -> void {
        if (i == a) { S.push_back(h); return; }
        for (h[i] = 0; h[i] <= top; h[i]++) self(self, i + 1, h[i]);
    };
    list(list, 0, b);
    vector<long> f(S.size(), 1);                                  // ways to choose the layers so far, by the last one
    for (int k = 1; k < c; k++) {
        vector<long> g(S.size(), 0);
        for (size_t x = 0; x < S.size(); x++) for (size_t y = 0; y < S.size(); y++) {
            bool in = true; for (int i = 0; i < a; i++) in = in && S[y][i] <= S[x][i];
            if (in) g[y] += f[x];
        }
        f = g;
    }
    return accumulate(f.begin(), f.end(), 0L);
}
// compares 1/a[0] + 1/a[1] + ... with 1 exactly
int compare(const vector<long>& a) {
    Big p = 0, q = 1;
    for (long x : a) { p = p * x + q; q *= x; Big s = p, t = q; while (t) { Big r = s % t; s = t; t = r; } p /= s; q /= s; }
    return p > q ? 1 : p == q ? 0 : -1;
}
int main(int argc, char** argv) {
    int n = argc > 1 ? atoi(argv[1]) : 5; if (n < 3 || n > 6) return 2;
    int id[6][6][6], m = 0;
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) for (int k = j + 1; k < n; k++) id[i][j][k] = m++;
    long J[125]; uint64_t inv[125];                               // J at the index (a-1) + 5(b-1) + 25(c-1)
    for (int a = 1; a <= 5; a++) for (int b = 1; b <= 5; b++) for (int c = 1; c <= 5; c++) {
        int x = a - 1 + 5 * (b - 1) + 25 * (c - 1); J[x] = downsets(a, b, c); inv[x] = ONE / J[x]; }
    if (J[0] != 2 || J[1 + 5 + 25] != 20 || J[5 + 25] != 6) return 3;

    // each sequence of at least two vertices with the set of triples it needs
    vector<pair<uint32_t, int>> seq;
    for (int T = 0; T < 1 << n; T++) {
        vector<int> v; for (int i = 0; i < n; i++) if (T >> i & 1) v.push_back(i);
        if (v.size() < 2) continue;
        uint32_t need = 0; for (size_t i = 0; i + 2 < v.size(); i++) need |= 1u << id[v[i]][v[i + 1]][v[i + 2]];
        seq.push_back({need, T});
    }
    const uint32_t all = (1u << m) - 1;
    vector<uint64_t> len(all + 1);                                // byte v of len[X] is c(v) - 1
    for (uint32_t X = 0; X <= all; X++) {
        int c[6] = {};
        for (auto& s : seq) if ((s.first & ~X) == 0) { int e = __builtin_popcount(s.second) - 1;
            for (int v = 0; v < n; v++) if (s.second >> v & 1 && e > c[v]) c[v] = e; }
        for (int v = 0; v < n; v++) len[X] |= uint64_t(c[v] - 1) << 8 * v;
    }

    long seen = 0, above = 0, equal[4] = {}, control = 0; uint64_t second = 0; map<vector<long>, int> known;
    for (uint32_t X = 1; X <= all; X += 2) {
        uint32_t rest = all & ~X, first = rest & -rest, more = rest & ~first, W = more;
        while (true) {                                            // W runs through the subsets of more, from the top
            uint32_t Y = rest ? W | first : 0, Z = rest & ~Y;
            uint64_t t = len[X] + 5 * len[Y] + 25 * len[Z], sum = 0; seen++;
            for (int v = 0; v < n; v++) sum += inv[t >> 8 * v & 255];
            if (sum + n > ONE) {                                  // the true sum lies between sum and sum + n
                vector<long> a; for (int v = 0; v < n; v++) a.push_back(J[t >> 8 * v & 255]);
                auto it = known.find(a); if (it == known.end()) it = known.insert({a, compare(a)}).first;
                if (it->second > 0) above++;
                else if (it->second == 0) equal[1 + (Y != 0) + (Z != 0)]++;
                else if (sum > second) second = sum;
            } else if (sum > second) second = sum;
            if (n == 5) { uint64_t u = len[X] + 5 * len[Y], s = 0; for (int v = 0; v < n; v++) s += inv[u >> 8 * v & 255]; control += s > ONE; }
            if (!W) break;
            W = (W - 1) & more;
        }
    }
    long count = 1; for (int i = 1; i < m; i++) count *= 3;
    long eq = equal[1] + equal[2] + equal[3];
    printf("n=%d: %ld colourings up to renaming, sum above 1: %ld, equal to 1: %ld (with 1, 2, 3 colours: %ld, %ld, %ld), next largest sum %.9f\n",
           n, seen, above, eq, equal[1], equal[2], equal[3], double(second) / ONE);
    bool good = seen == (count + 1) / 2 && !above;
    if (n == 5) { printf("control: with J(a,b,1) in place of J(a,b,c) the sum exceeds 1 for %ld colourings\n", control); good = good && control; }
    return !good;
}
