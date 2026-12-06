"""(lift81d: as lift81c, plus the symmetry breaking x[k0] = 1 for the first fibre k0 with 0 < n_k0 < 7;
translations by multiples of 13 fix every fibre and act transitively on it, and all conditions are
translation invariant.)
q = 81, order 73, lifts with both necessary conditions: S meets every quotient line (translates of DB) in
|S| mod 3 points, and the set E of n-line orbits meets every translate of -DB in |E| mod 3 points."""
import sys, pickle, json, time, math, numpy as np
from ortools.sat.python import cp_model
size, mm, nn, tl = map(int, sys.argv[1:5]); idxs = [int(a) for a in sys.argv[5].split(",")] if len(sys.argv) > 5 else None
D = pickle.load(open("D81.pkl", "rb")); DB0 = pickle.load(open("D_3_2.pkl", "rb"))
N, Q1, M, f, s = 6643, 91, 13, 7, 9
DB = [(10 * d) % Q1 for d in DB0]; DBi = [(-d) % Q1 for d in DB]
found = pickle.load(open(f"lvl1_81_{size}.pkl", "rb"))
MM = [1, 3, 9]
def img(v, m, t):
    w = [0] * M
    for k in range(M): w[(m * k + t) % M] = v[k]
    return tuple(w)
reps = sorted({min(img(v, m, t) for m in MM for t in range(M)) for v in found})
k = size // 73
Esize = (k * len(D) - Q1 * mm) // (nn - mm)
v1 = [v for v in range(0, s + 2) if v % 3 == k % 3]; v2 = [v for v in range(0, s + 2) if v % 3 == Esize % 3]
print(json.dumps(dict(classes=len(reps), S_line_values=v1, E_size=Esize, E_line_values=v2)), flush=True)
for idx in (idxs if idxs is not None else range(len(reps))):
    nv = reps[idx]
    md = cp_model.CpModel(); x = [md.NewBoolVar("") for _ in range(Q1)]; e = [md.NewBoolVar("") for _ in range(Q1)]
    for kk in range(M): md.Add(sum(x[kk + j * M] for j in range(f)) == nv[kk])
    k0 = next(kk for kk in range(M) if 0 < nv[kk] < f); md.Add(x[k0] == 1)
    for u in range(Q1): md.Add(sum(x[(d + u) % Q1] for d in D) == mm + (nn - mm) * e[u])
    md.Add(sum(e) == Esize)
    for a in range(Q1):
        md.AddLinearExpressionInDomain(sum(x[(d + a) % Q1] for d in DB), cp_model.Domain.FromValues(v1))
        md.AddLinearExpressionInDomain(sum(e[(d + a) % Q1] for d in DBi), cp_model.Domain.FromValues(v2))
    sv = cp_model.CpSolver(); sv.parameters.max_time_in_seconds = tl; sv.parameters.num_workers = 1; sv.parameters.random_seed = 7
    t0 = time.time(); st = sv.StatusName(sv.Solve(md))
    out = dict(idx=idx, status=st, t=round(time.time() - t0, 2))
    if st in ("OPTIMAL", "FEASIBLE"):
        S = [j for j in range(Q1) if sv.Value(x[j])]; Ks = {a for a in range(N) if a % Q1 in S}
        out["types"] = sorted({sum((d + t) % N in Ks for d in D) for t in range(N)})
    print(json.dumps(out), flush=True)
