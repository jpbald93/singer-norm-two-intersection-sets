"""Proposition 1.5, projection step, recomputed independently: all n in {0..7}^13 with sum 41 and
L_t = sum_y nu(y) n_{(y+t) mod 13} in {224, 233, ..., 287} for every t, by meet-in-the-middle
(no modular elimination); orbits under k -> m k + t, m in {1,3,9}.  Writes s9_data.json."""
import json, itertools, numpy as np
from singer_data import nu_l1_and_B, product

s, n, nu, B = nu_l1_and_B(3, 2)
assert (nu == 2 - product(B, n)).all()
M, f, size = 13, 7, 41
nu13 = np.bincount(np.arange(n) % M, weights=nu, minlength=M).astype(np.int64)
W = np.array([[nu13[(k - t) % M] for k in range(M)] for t in range(M)], dtype=np.int64)   # L = W n
allowed = set(range(224, 288, 9))
left = np.array(list(itertools.product(range(f + 1), repeat=7)), dtype=np.int64)    # n_0..n_6
right = np.array(list(itertools.product(range(f + 1), repeat=6)), dtype=np.int64)   # n_7..n_12
PL, PR = left @ W[:, :7].T, right @ W[:, 7:].T
pw = 9 ** np.arange(M, dtype=np.int64)
keyL = (((8 - PL) % 9) @ pw) * 64 + (size - left.sum(1))
keyR = ((PR % 9) @ pw) * 64 + right.sum(1)
order = np.argsort(keyR); kR = keyR[order]
sols = set()
for li in np.nonzero((size - left.sum(1) >= 0) & (size - left.sum(1) <= 6 * f))[0]:
    lo, hi = np.searchsorted(kR, keyL[li]), np.searchsorted(kR, keyL[li], side="right")
    for ri in order[lo:hi]:
        if all(int(v) in allowed for v in PL[li] + PR[ri]):
            sols.add(tuple(left[li].tolist() + right[ri].tolist()))
print("projected vectors:", len(sols), flush=True)

def img(v, m, t):
    w = [0] * M
    for k in range(M): w[(m * k + t) % M] = v[k]
    return tuple(w)
mult3 = any((np.roll(nu13, t) == np.bincount((3 * np.arange(n)) % M, weights=nu, minlength=M)).all() for t in range(M))
print("3 is a multiplier of nu(l1) modulo 13 (up to translation):", mult3, flush=True)
reps = sorted({min(img(v, m, t) for m in (1, 3, 9) for t in range(M)) for v in sols})
print("orbits under k -> mk+t, m in {1,3,9}:", len(reps), flush=True)
json.dump(dict(nu=nu.tolist(), B=B.tolist(), reps=reps), open("s9_data.json", "w"))
