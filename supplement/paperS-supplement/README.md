# Supplement: Norms of lines and two-intersection sets invariant under the Singer subgroup of order q − √q + 1

All programs are Python 3 (numpy; `ortools` for CP-SAT). Run them from `data/`, where the Singer
difference sets are stored, e.g. `cd data && python3 ../code/identity.py`.

## code/

- `singer.py p e out.pkl` — Singer difference set of PG(2, p^e) in Z_{q²+q+1}, from a primitive
  polynomial of degree 3e over F_p (used to produce the files in `data/`).
- `identity.py` — numerical check of Theorem 1.1 (the norm identity ν(ℓ) = 2·PG(2,s) − B·B in the
  group ring) for s = 3, 5, 7, 9, 11. Independent primitive elements are used for PG(2,s²) and PG(2,s),
  so the check allows a multiplier and a translation. Log: `logs/identity.log`.
- `classify_H.py` — exhaustive check of Theorem 1.2 for p = 2, 3, 5 (all unions of H-orbits with two
  intersection numbers; 14, 26 and 62 sets, the unitals and their complements). Log: `logs/classify_H.log`.
- `proj_mod9.py size m n --level1-only` — s = 9 (q = 81, |H| = 73): projection of S ⊆ Z_91 to the fibre
  counts n_k over Z_13 and their enumeration modulo 9 (unit-pivot elimination over Z/9, then over F_3).
  `2993 32 41` gives 12090 vectors (`logs/proj_mod9_2993.log`, `data/lvl1_81_2993.pkl`);
  the unital control `730 1 10` gives 13 vectors.
- `lift81b.py size m n timelimit [start] [idx,...]` — the lifts of Proposition 1.5: for each of the 314
  classes of projected vectors under k ↦ mk + t (m ∈ {1,3,9}), CP-SAT (one worker) looks for S ⊆ Z_91 with
  the prescribed fibre counts, all line-orbit intersection numbers in {32, 41}, and |S ∩ aB'| ∈ {2,5,8}
  for all quotient lines aB' (Theorem 1.3). The orientation of the quotient lines (multiplier 10) is
  fixed by the identity of Theorem 1.1 and checked on unitals.
- `lift81c.py size m n timelimit [idx,...]` — second model used as a check: as `lift81b.py`, plus
  variables for the set X of orbits of n-lines, |X| = 50 and |X ∩ aB'^(−1)| ≡ |X| (mod 3) (Lemma 6.1).
- `lift81d.py`, `lift81d_seed7.py` — `lift81c.py` plus the symmetry breaking x[k0] = 1 (translations by
  multiples of 13 fix every fibre, act transitively on it and preserve all conditions); the second file
  only sets CP-SAT's random seed to 7. Used for class 233 of the second model.
- `summarize_lifts.py log ...` — aggregates the lift logs.

## data/

`D_p_e.pkl`, `D25.pkl`, `D49.pkl`, `D81.pkl`, `D121.pkl`: Singer difference sets of PG(2, p^e) and of
PG(2, 25), PG(2, 49), PG(2, 81), PG(2, 121). `lvl1_81_2993.pkl`, `lvl1_81_730.pkl`: projected vectors.

## logs/

- `lift81b_main.log` (classes 0–237, 120 s limit), `lift81b_main_part2.log` (238–298, 900 s),
  `lift81b_main_part3.log` (299–313, 900 s), `lift81b_hard.log` (193, 213, 233 rerun, 3600 s).
  `summary_lift81b.txt`: all 314 classes INFEASIBLE; median 0.19 s, maximum 652 s, 284 under 10 s,
  1.03 CPU hours in total.
- Second model: `lift81c_all_a.log` (classes 0–156), `lift81c_all_b.log` (157 upwards),
  `lift81c_all_c.log` (313 downwards; classes 260–273 were run by both processes, with identical results),
  all with a 900 s limit; `lift81c_hard_a.log`, `lift81c_hard_b.log` (193, 238 and 213, 233 rerun with a
  3600 s limit); `lift81d_233_seed7.log` (class 233 with symmetry breaking and seed 7: INFEASIBLE, 1205 s).
  `lift81d_233.log` is the same run with the default seed, stopped after about 50 minutes when the seed-7
  run had finished. `summary_lift81c.txt`: all 314 classes INFEASIBLE.
- `control_lift81b_730.log`, `control_lift81c_730.log`, `control_lift81d_730.log`: all three programs find
  the unitals (type (1,10)) in the 730-point control.
- `identity.log`, `classify_H.log`, `proj_mod9_2993.log`, `proj_mod9_730.log`: Theorem 1.1 check,
  Theorem 1.2 check, and the projections.

CaDiCaL (pysat), with the constraints of either model, did not decide class 0 within 10 minutes, so both
lift computations use CP-SAT (OR-Tools, one worker). The independent re-computation in `check/` uses the
MIP solver HiGHS instead.

## check/ (independent re-computation, added in the revision)

Separately written programs, which share no code or data with `code/` and `data/`; see `check/README.md`.
They regenerate the Singer data from one primitive element of F_{s^6} (so Theorem 1.1 holds with a = 1 and
no multiplier or orientation has to be fixed) and check Theorem 1.1 and Remark 3.1(4) for
s ∈ {2,3,4,5,7,8,9,11,16}, Theorem 1.2 for p = 2, 3, 5 by enumerating all subsets (no reduction modulo p),
the extra examples for s = 4 and s = 16 of Remark 4.3(4), and Proposition 1.5 (meet-in-the-middle
enumeration of the projected vectors, lifts with HiGHS).

AI assistance: the computations, scripts and the draft were produced with the assistance of Claude
(Anthropic).
