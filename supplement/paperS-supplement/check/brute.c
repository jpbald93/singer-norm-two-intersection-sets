/* Enumerate all S subset of Z_n (Gray code); F(u) = sum_y mult[y] * [u+y in S].
   Print S (bitmask) whenever F takes exactly two values.
   usage: brute n mult_0 ... mult_{n-1} */
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
    int n = atoi(argv[1]);
    int mult[128], F[128], ys[512], ny = 0;
    for (int i = 0; i < n; i++) { mult[i] = atoi(argv[2 + i]); F[i] = 0;
        for (int k = 0; k < mult[i]; k++) ys[ny++] = i; }
    unsigned long long total = 1ULL << n, S = 0, found = 0;
    for (unsigned long long g = 1; g < total; g++) {
        int k = __builtin_ctzll(g);            /* flip element k */
        unsigned long long bit = 1ULL << k;
        int delta = (S & bit) ? -1 : 1;
        S ^= bit;
        for (int t = 0; t < ny; t++) { int u = k - ys[t]; if (u < 0) u += n; F[u] += delta; }
        int a = F[0], b = -1, ok = 1;
        for (int u = 1; u < n; u++) {
            int v = F[u];
            if (v == a) continue;
            if (b < 0) { b = v; continue; }
            if (v != b) { ok = 0; break; }
        }
        if (ok && b >= 0) { printf("%llu %d %d\n", S, a < b ? a : b, a < b ? b : a); found++; }
    }
    fprintf(stderr, "n=%d: %llu two-valued sets\n", n, found);
    return 0;
}
