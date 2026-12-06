"""Theorem 1.1 with one primitive element: nu(l1) = 2A - B.B exactly (a = 1), for
s in {2,3,4,5,7,8,9,11,16}; for odd s also B.B = C + 2 Ext(C) and nu(l1) = C + 2 Int(C), C = {2b}
(additive notation), with tangents, external and internal points computed combinatorially;
for even s the description of Remark 3.1(4): nu(l1) = B + 2Y, Y = points on none of the lines yB."""
import numpy as np
from singer_data import nu_l1_and_B, product

for p, e in [(2, 1), (3, 1), (2, 2), (5, 1), (7, 1), (2, 3), (3, 2), (11, 1), (2, 4)]:
    s, n, nu, B = nu_l1_and_B(p, e)
    BB = product(B, n)
    msg = f"s={s:3d}: |l1|={nu.sum()}, nu(l1) = 2A - B.B exactly: {bool((nu == 2 - BB).all())}, multiplicities {sorted(set(nu.tolist()))}"
    lines = [(B + a) % n for a in range(n)]
    if s % 2:
        C = np.zeros(n, int); C[(2 * B) % n] = 1
        meet = np.array([C[L].sum() for L in lines])
        oval = len(set(((2 * B) % n).tolist())) == s + 1 and meet.max() <= 2
        ontang = np.zeros(n, int)
        for L, m in zip(lines, meet):
            if m == 1: ontang[L] += 1
        Ext = ((ontang == 2) & (C == 0)).astype(int); Int = ((ontang == 0) & (C == 0)).astype(int)
        msg += (f"; C oval: {oval}, |Ext|={Ext.sum()}, |Int|={Int.sum()}, B.B = C+2Ext: {bool((BB == C + 2*Ext).all())}, "
                f"nu = C+2Int: {bool((nu == C + 2*Int).all())}")
    else:
        one = set(np.nonzero(nu == 1)[0].tolist()); two = set(np.nonzero(nu == 2)[0].tolist())
        cover = np.zeros(n, int)
        for y in B: cover[(B + y) % n] += 1
        msg += (f"; multiplicity-1 points = B: {one == set(B.tolist())}, |Y|={len(two)} = s(s-1)/2: {len(two) == s*(s-1)//2}, "
                f"Y = points on no line yB: {two == set(np.nonzero(cover == 0)[0].tolist())}")
    print(msg, flush=True)
