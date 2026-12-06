"""Remarks 4.3(2) and 4.3(4): all unions of H-orbits in PG(2,s^2) with exactly two intersection numbers,
for s = 2, 3, 4, 5, by enumerating ALL 2^n subsets S of A = Z_n (n = s^2+s+1) with the C program brute.c
(no reduction modulo p).  F(t) = sum_y nu(l1)(y) [y + t in S] are the intersection numbers of nu^{-1}(S)
with the lines of one H-orbit of lines.  Each set found is classified as a line of PG(2,s), the
complement of a line, a coset of the subgroup of index 3 of A (when 3 | n), the complement of such a coset,
or OTHER.  Build first:  gcc -O3 -o brute brute.c"""
import os, subprocess, collections
from singer_data import nu_l1_and_B

here = os.path.dirname(os.path.abspath(__file__))
for p, e in [(2, 1), (3, 1), (2, 2), (5, 1)]:
    s, n, nu, B = nu_l1_and_B(p, e)
    out = subprocess.run([os.path.join(here, "brute"), str(n)] + [str(int(x)) for x in nu],
                         capture_output=True, text=True, check=True)
    full = frozenset(range(n))
    lines = {frozenset(((B + a) % n).tolist()) for a in range(n)}
    cosets = {frozenset(range(r, n, 3)) for r in range(3)} if n % 3 == 0 else set()
    kinds = collections.Counter()
    for row in out.stdout.split("\n"):
        if not row: continue
        mask, lo, hi = map(int, row.split())
        S = frozenset(k for k in range(n) if mask >> k & 1)
        kind = ("line" if S in lines else "complement of a line" if full - S in lines else
                "coset of index-3 subgroup" if S in cosets else
                "complement of such a coset" if full - S in cosets else "OTHER")
        kinds[(kind, f"|S|={len(S)}", f"type ({lo},{hi})")] += 1
    print(f"s={s} (n={n}): {sum(kinds.values())} two-intersection unions of H-orbits", flush=True)
    for k, v in sorted(kinds.items()):
        print(f"    {v:3d} x {k[0]}, {k[1]}, {k[2]}", flush=True)
