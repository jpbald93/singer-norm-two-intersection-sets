"""Proposition 1.5, lifting step, with the MIP solver HiGHS (first model, independent data from
s9_project_mitm.py):  x_j in {0,1} (j in Z_91); fibre sums sum_{j = k mod 13} x_j = n_k;
sum_y nu(y) x_{y+t} = LO + 9 e_t with e_t in {0,1} (values {32,41});
sum_{b in B} x_{b+a} = CR + 3 z_a with z_a in {0,..,ZMAX} (Theorem 1.3: values {2,5,8}).

usage: s9_lift_highs.py TIMELIMIT [all | i,j,...]        one JSON line per class
       s9_lift_highs.py TIMELIMIT control                unital control: S = a line of PG(2,9)
                                                         (values {1,10}, congruence {1,4,7,10})"""
import sys, json, time, numpy as np, highspy

D = json.load(open("s9_data.json"))
nu, B, reps = np.array(D["nu"]), D["B"], D["reps"]
n, M = 91, 13


def solve(nv, LO, CR, ZMAX, tl):
    h = highspy.Highs(); h.setOptionValue("output_flag", False)
    h.setOptionValue("time_limit", tl); h.setOptionValue("threads", 1)
    for _ in range(n): h.addVar(0, 1)          # x
    for _ in range(n): h.addVar(0, 1)          # e
    for _ in range(n): h.addVar(0, ZMAX)       # z
    nvar = 3 * n
    h.changeColsIntegrality(nvar, np.arange(nvar, dtype=np.int32),
                            np.array([highspy.HighsVarType.kInteger] * nvar))
    for k in range(M):
        cols = np.arange(k, n, M, dtype=np.int32)
        h.addRow(nv[k], nv[k], len(cols), cols, np.ones(len(cols)))
    for t in range(n):
        coef = {}
        for y in range(n):
            if nu[y]: coef[(y + t) % n] = coef.get((y + t) % n, 0) + int(nu[y])
        coef[n + t] = -9
        cols = np.array(list(coef), dtype=np.int32)
        h.addRow(LO, LO, len(cols), cols, np.array([coef[c] for c in cols], dtype=float))
    for a in range(n):
        cols = np.array([(b + a) % n for b in B] + [2 * n + a], dtype=np.int32)
        h.addRow(CR, CR, len(cols), cols, np.array([1.0] * len(B) + [-3.0]))
    t0 = time.time(); h.run()
    return h.modelStatusToString(h.getModelStatus()), round(time.time() - t0, 2)


tl = float(sys.argv[1]); what = sys.argv[2] if len(sys.argv) > 2 else "all"
if what == "control":
    line = [(b + 5) % n for b in B]
    nv = [sum(1 for x in line if x % M == k) for k in range(M)]
    st, t = solve(nv, 1, 1, 3, tl)
    print(json.dumps(dict(control="unital (line of PG(2,9))", fibre_vector=nv, status=st, t=t)), flush=True)
else:
    idxs = range(len(reps)) if what == "all" else [int(a) for a in what.split(",")]
    for idx in idxs:
        st, t = solve(reps[idx], 32, 2, 2, tl)
        print(json.dumps(dict(idx=idx, status=st, t=t)), flush=True)
