"""Exhaustive check of Theorem 1.2 for p = 2, 3 and 5: all subsets S of A = Z_{p^2+p+1} for which
K = preimage of S (union of H-orbits) has exactly two intersection numbers with lines of PG(2,p^2).
For p = 5 the search uses that all intersection numbers are congruent mod p (mod-p parametrisation);
this suffices because n - m != 1 (Lemma 4.1: a set of type (m, m+1) is a point or its complement).
"""
import pickle, itertools, numpy as np
def lines_of(DB, n): return [frozenset((d + t) % n for d in DB) for t in range(n)]
def run(bigfile, smallfile, p):
    D = pickle.load(open(bigfile, "rb")); DB = pickle.load(open(smallfile, "rb"))
    n = p * p + p + 1
    A = np.zeros((n, n), dtype=np.int64)          # F = A @ S : line-orbit intersection numbers
    for u in range(n):
        for d in D: A[u, (d + u) % n] += 1
    sols = []
    if n <= 13:
        for bits in range(1 << n):
            S = np.array([(bits >> i) & 1 for i in range(n)])
            v = set((A @ S).tolist())
            if len(v) == 2: sols.append(tuple(np.nonzero(S)[0]))
    else:
        for c in range(p):
            Aug = np.concatenate([A % p, np.full((n, 1), c)], axis=1); r = 0; piv = []
            for col in range(n):
                i0 = next((i for i in range(r, n) if Aug[i, col] % p), None)
                if i0 is None: continue
                Aug[[r, i0]] = Aug[[i0, r]]; Aug[r] = (Aug[r] * pow(int(Aug[r, col]), p - 2, p)) % p
                for i in range(n):
                    if i != r and Aug[i, col]: Aug[i] = (Aug[i] - Aug[i, col] * Aug[r]) % p
                piv.append(col); r += 1
            if (Aug[r:, n] % p).any(): continue
            free = [col for col in range(n) if col not in piv]
            for fv in itertools.product((0, 1), repeat=len(free)):
                S = np.zeros(n, dtype=np.int64); S[free] = fv
                for i, col in enumerate(piv): S[col] = (Aug[i, n] - Aug[i, free] @ np.array(fv)) % p
                if (S > 1).any(): continue
                v = set((A @ S).tolist())
                if len(v) == 2: sols.append(tuple(np.nonzero(S)[0]))
    # compare with lines / complements of lines of the quotient plane (both orientations)
    L1 = lines_of(DB, n); L2 = lines_of([(-d) % n for d in DB], n)
    allA = frozenset(range(n))
    def kind(S):
        S = frozenset(S)
        for name, L in (("line", L1), ("line'", L2)):
            if S in L: return name
            if allA - S in L: return "co-" + name
        return "OTHER(size %d)" % len(S)
    from collections import Counter
    # multiplier relating the two Singer sets is unknown; test all multipliers m for the 'line' test
    kinds = Counter()
    for S in sols:
        k = None
        for m in range(1, n):
            if np.gcd(m, n) != 1: continue
            Sm = frozenset((m * x) % n for x in S)
            kk = kind(Sm)
            if not kk.startswith("OTHER"): k = kk; break
        kinds[k or kind(S)] += 1
    print(f"p={p}: {len(sols)} two-intersection unions of H-orbits; classification: {dict(kinds)}")
    # intersection numbers of the found sets
    print("   sizes/types:", sorted({(len(S), tuple(sorted(set((A @ np.isin(np.arange(n), S).astype(int)).tolist())))) for S in sols}))
run("D_2_2.pkl", "D_2_1.pkl", 2)
run("D_3_2.pkl", "D_3_1.pkl", 3)
import os
if not os.path.exists("D_5_1.pkl"): os.system("python3 singer.py 5 1 D_5_1.pkl > /dev/null")
run("D25.pkl", "D_5_1.pkl", 5)
