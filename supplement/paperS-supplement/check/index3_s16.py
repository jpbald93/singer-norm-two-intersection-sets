"""Remark 4.3(4) for s = 16: the orbits of the subgroup of index 3 of the Singer group of PG(2,256),
i.e. nu^{-1}(S) for the cosets S of 3Z_273, and their intersection numbers with lines; also the
intersection numbers of the lines of PG(2,16) with S (Theorem 1.3 with j = 4 predicts |S| mod 4)."""
import numpy as np
from singer_data import nu_l1_and_B, product

s, n, nu, B = nu_l1_and_B(2, 4)
print("s=16: nu(l1) = 2A - B.B exactly:", bool((nu == 2 - product(B, n)).all()), flush=True)
for r in range(3):
    S = np.zeros(n, int); S[r::3] = 1
    F = [int((nu * np.roll(S, -t)).sum()) for t in range(n)]
    quot = sorted({int(S[(B + a) % n].sum()) for a in range(n)})
    print(f"coset {r}: |nu^-1(S)| = {S.sum() * (s * s - s + 1)}, line intersection numbers {sorted(set(F))}; "
          f"lines of PG(2,16) meet S (|S| = {S.sum()}, = {S.sum() % 4} mod 4) in {quot} points", flush=True)
