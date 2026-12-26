// Question 10 for three colours: goes through all 3-colourings of the triples of n vertices, up to renaming the
// colours, and finds the largest value of the sum of 1/J(c1(v),c2(v),c3(v)).
// Sums within 1e-6 of 1 are decided exactly with integers.   Use: colours n   (n = 3,...,6; n = 6 takes minutes)
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
using namespace std;
typedef __int128 Z;
int n, m, T[20][3], id[6][6][6], col[20];
long J[6][6][6], seen = 0, equal1 = 0, above = 0; double best = 0;
map<array<long, 6>, int> verdict;                 // sorted values of J -> sign of (sum - 1)

int exact(array<long, 6> a) {                     // compare the sum of 1/a[i] with 1
    sort(a.begin(), a.begin() + n);               // the other entries are 0
    auto it = verdict.find(a); if (it != verdict.end()) return it->second;
    Z p = 0, q = 1;
    for (int v = 0; v < n; v++) { p = p * a[v] + q; q *= a[v]; Z x = p, y = q; while (y) { Z r = x % y; x = y; y = r; } p /= x; q /= x; }
    return verdict[a] = p > q ? 1 : p == q ? 0 : -1;
}
void evaluate() {
    int c[6][3] = {};
    for (int k = 0; k < 3; k++) {
        int L[6][6], R[6][6];                      // edges up to and including ij, and from ij on, in colour k
        for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) { L[i][j] = 1; for (int h = 0; h < i; h++) if (col[id[h][i][j]] == k) L[i][j] = max(L[i][j], L[h][i] + 1); }
        for (int i = n - 2; i >= 0; i--) for (int j = n - 1; j > i; j--) {
            R[i][j] = 1; for (int l = j + 1; l < n; l++) if (col[id[i][j][l]] == k) R[i][j] = max(R[i][j], R[j][l] + 1);
            int s = L[i][j] + R[i][j] - 1; c[i][k] = max(c[i][k], s); c[j][k] = max(c[j][k], s); }
    }
    double s = 0; array<long, 6> a{};
    for (int v = 0; v < n; v++) { a[v] = J[c[v][0]][c[v][1]][c[v][2]]; s += 1.0 / a[v]; }
    seen++; best = max(best, s);
    if (s > 1 - 1e-6) {
        int e = exact(a); above += e > 0; equal1 += e == 0;
        if ((e > 0) != (s > 1 + 1e-12)) { puts("exact and floating-point values disagree"); exit(4); }
    }
}
void go(int t, int used) {                         // a new colour is always the next unused one
    if (t == m) { evaluate(); return; }
    for (int k = 0; k <= min(used, 2); k++) { col[t] = k; go(t + 1, max(used, k + 1)); }
}
int main(int argc, char **argv) {
    n = argc > 1 ? atoi(argv[1]) : 5; if (n < 3 || n > 6) return 2;
    for (int k = 2; k < n; k++) for (int j = 1; j < k; j++) for (int i = 0; i < j; i++) { T[m][0] = i; id[i][j][k] = m++; }
    for (int a = 1; a < 6; a++) for (int b = 1; b < 6; b++) for (int c = 1; c < 6; c++) {   // MacMahon's formula, exactly
        Z p = 1, q = 1;
        for (int i = 1; i <= a; i++) for (int j = 1; j <= b; j++) { p *= i + j + c - 1; q *= i + j - 1; Z x = p, y = q; while (y) { Z r = x % y; x = y; y = r; } p /= x; q /= x; }
        J[a][b][c] = (long)(p / q); }
    if (J[2][2][2] != 20 || J[1][2][2] != 6 || J[3][1][2] != 10) return 3;
    go(0, 0);
    printf("n=%d: %ld colourings up to renaming, largest sum %.9f, sum equal to 1: %ld, above 1: %ld\n", n, seen, best, equal1, above);
    return above > 0;
}
