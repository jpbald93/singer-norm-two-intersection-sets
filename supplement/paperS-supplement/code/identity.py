"""Check D mod (s^2+s+1) = 2A - (m D_B + t)^2 as multisets (group ring identity), for big Singer set D of
PG(2,s^2) and small Singer set D_B of PG(2,s)."""
import pickle, sys, numpy as np, math
def check(bigfile, smallfile, s):
    D = pickle.load(open(bigfile, "rb")); DB = pickle.load(open(smallfile, "rb"))
    n = s * s + s + 1
    assert len(D) == s * s + 1 and len(DB) == s + 1
    DA = np.bincount([d % n for d in D], minlength=n)
    hits = []
    for m in range(1, n):
        if math.gcd(m, n) != 1: continue
        sq = np.zeros(n, dtype=int)
        DBm = [(m * d) % n for d in DB]
        for a in DBm:
            for b in DBm: sq[(a + b) % n] += 1
        for t in range(n):
            if (2 - np.roll(sq, t) == DA).all(): hits.append((m, t)); break
    mult = sorted(np.unique(DA, return_counts=True)[1].tolist())
    print(f"s={s}: multiplicities of D mod {n}: values {sorted(set(DA.tolist()))}, identity holds for {len(hits)} multipliers, e.g. {hits[:3]}")
check("D_3_2.pkl", "D_3_1.pkl", 3)
check("D25.pkl", "D_5_1.pkl", 5)
check("D49.pkl", "D_7_1.pkl", 7)
check("D81.pkl", "D_3_2.pkl", 9)
check("D121.pkl", "D_11_1.pkl", 11)
