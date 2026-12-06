# check/: independent re-computation

Python 3 with numpy, `galois` (finite fields) and `highspy` (HiGHS MIP solver), and a C compiler:

    pip install numpy galois highspy
    gcc -O3 -o brute brute.c

Run every script from this folder. None of them reads `code/` or `data/`.

- `singer_data.py`: shared module. It takes one primitive element w of E = F_{s^6} and u = w^(s^3+1) for
  K = F_{s^3}, so that ν(i) = i mod (s²+s+1) and Theorem 1.1 holds with a = 1. It returns ν(ℓ₁) as a
  multiplicity vector and the line B of PG(2,s).
- `norm_identity.py`: Theorem 1.1, ν(ℓ₁) = 2A − B·B exactly, for s ∈ {2,3,4,5,7,8,9,11,16}.
  - Odd s: C = {2b} is an oval, B·B = C + 2Ext(C) and ν(ℓ₁) = C + 2Int(C).
  - Even s (Remark 3.1(4)): the multiplicity-1 points are exactly B, and the multiplicity-2 points are the
    s(s−1)/2 points on none of the lines yB.
  - Log: `logs/norm_identity.log`.
- `brute.c`, `classify_all.py`: Remarks 4.3(2) and 4.3(4). Enumerates all 2ⁿ subsets S ⊆ Z_n (Gray code)
  for s = 2, 3, 4, 5 and classifies the unions of H-orbits with exactly two intersection numbers.
  - s = 2, 3, 5: 14, 26 and 62 sets, all lines or complements of lines.
  - s = 4: 48 sets. These are the 42 lines and line complements, the 3 cosets of the subgroup of index 3
    (type (3,7) in PG(2,16)) and their 3 complements (type (10,14)).
  - Log: `logs/classify_all.log`.
- `index3_s16.py`: Remark 4.3(4) for s = 16. The orbits of the index-3 subgroup of the Singer group of
  PG(2,256) have type (75,91), and the lines of PG(2,16) meet the corresponding cosets in 3 or 7 points.
  Log: `logs/index3_s16.log`.
- `s9_project_mitm.py`: Proposition 1.5, projection step, by meet-in-the-middle. It finds 12090 vectors in
  314 orbits and writes `s9_data.json`. Log: `logs/s9_project_mitm.log`.
- `s9_lift_highs.py TIMELIMIT all|i,j,...|control`: Proposition 1.5, lifting step, first model, solved
  with HiGHS (one thread).
  - Logs: `logs/s9_lift_highs_even.log` and `logs/s9_lift_highs_odd.log` (even and odd class indices,
    run in parallel, 600 s limit); every class is Infeasible.
  - `logs/s9_lift_highs_control.log`: for the projection of a line of PG(2,9) (unital, values {1,10},
    congruence {1,4,7,10}) the same model finds a solution.
  - `logs/s9_lift_highs_summary.txt`: timing summary.

HiGHS and CP-SAT report infeasibility without a certificate that could be checked independently of the
solver.
