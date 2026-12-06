"""q = 81, order 73: lift the 314 Z_13 classes to S in Z_91 with the extra necessary condition of
Theorem 1.3 (every line of the quotient plane PG(2,9) meets S in a number = |S| (mod 3)).
The orientation of the quotient lines is fixed by D mod 91 = 2A - (m D_B)^2 and checked on unitals."""
import sys, pickle, json, time, math, numpy as np
from ortools.sat.python import cp_model
size, mm, nn, tl = map(int, sys.argv[1:5]); lo = int(sys.argv[5]) if len(sys.argv) > 5 else 0
IDX = [int(a) for a in sys.argv[6].split(',')] if len(sys.argv) > 6 else None
D = pickle.load(open("D81.pkl", "rb")); DB0 = pickle.load(open("D_3_2.pkl", "rb"))
N, Q1, M, f, s = 6643, 91, 13, 7, 9
DA = np.bincount([d % Q1 for d in D], minlength=Q1)
mult = None
for m in range(1, Q1):
    if math.gcd(m, Q1) != 1: continue
    sq = np.zeros(Q1, dtype=int)
    for a in DB0:
        for b in DB0: sq[(m * a + m * b) % Q1] += 1
    if (2 - sq == DA).all(): mult = m; break
DB = [(mult * d) % Q1 for d in DB0]
print(json.dumps(dict(multiplier=mult)), flush=True)
found = pickle.load(open(f"lvl1_81_{size}.pkl", "rb"))
MM = [1, 3, 9]
def img(v, m, t):
    w = [0] * M
    for k in range(M): w[(m * k + t) % M] = v[k]
    return tuple(w)
reps = sorted({min(img(v, m, t) for m in MM for t in range(M)) for v in found})
k = size // 73; res = k % 3
linevals = [v for v in range(0, s + 2) if v % 3 == res]
print(json.dumps(dict(classes=len(reps), quotient_line_values=linevals)), flush=True)
dom = cp_model.Domain.FromValues([mm, nn]); dom2 = cp_model.Domain.FromValues(linevals)
for idx in (IDX if IDX is not None else range(lo, len(reps))):
    nv = reps[idx]
    md = cp_model.CpModel(); x = [md.NewBoolVar("") for _ in range(Q1)]
    for kk in range(M): md.Add(sum(x[kk + j * M] for j in range(f)) == nv[kk])
    for u in range(Q1): md.AddLinearExpressionInDomain(sum(x[(d + u) % Q1] for d in D), dom)
    for a in range(Q1): md.AddLinearExpressionInDomain(sum(x[(d + a) % Q1] for d in DB), dom2)
    sv = cp_model.CpSolver(); sv.parameters.max_time_in_seconds = tl; sv.parameters.num_workers = 1
    t0 = time.time(); st = sv.StatusName(sv.Solve(md))
    out = dict(idx=idx, status=st, t=round(time.time() - t0, 2))
    if st in ("OPTIMAL", "FEASIBLE"):
        S = [j for j in range(Q1) if sv.Value(x[j])]; Ks = {a for a in range(N) if a % Q1 in S}
        out["types"] = sorted({sum((d + t) % N in Ks for d in D) for t in range(N)})
    print(json.dumps(out), flush=True)
