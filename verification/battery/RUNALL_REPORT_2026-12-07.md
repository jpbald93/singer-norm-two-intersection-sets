# leancheck — singer_run (2026-12-07 20:58 UTC)

- path: /home/jackagent/singer_run
- HEAD: not a git repo
- uncommitted entries: 0

## Layers 1-2 — gate and tamper
```
'SingerNorm.sum_chi_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingerNorm.hasse_davenport_two_even' depends on axioms: [propext, Classical.choice, Quot.sound]
PASS (264 declarations, standard axioms only)
rejected: wrong exponent bound (ceil)
rejected: wrong sign (valuation product)
rejected: separability at p | N
rejected: wrong valuation bound
rejected: wrong multiplicity
rejected: step at p | exponent
rejected: wrong value of p
rejected: wrong counting sum
rejected: wrong divisibility
rejected: split count off by one
real tree restored, byte-identical
tamper: 53 rejected, 0 missed
```
## Layers 4,5,8 — mutations, contradiction probe, satisfiability
# Lean statement audit (jack)

Generated 2026-12-07 21:09 UTC

## TOTAL (per repo, duplicates counted in each repo)
{"thm": 211, "mut": 446, "killed": 446, "surv": 0, "tout": 3, "contra": 0, "sat": 0, "unres": 0, "nohyp": 0, "invalid": 0}

Baseline failures (files skipped): 0

## singer_run
- theorems: 211
- step 1 mutants: 446 | killed 443 | killed-timeout 3 | SURVIVED 0 | unattributed 0
- step 2a contradiction probe: CONTRADICTORY 0 | ok 152 | no-hyp 59 | invalid 0 | timeout 0
- step 2b satisfiable: CERTIFIED 0 | unresolved 0 | stmt-invalid 0 | llm-error 0
- step 2b+ satisfiable by linked hand-written witness (separate from CERTIFIED): 0 [0 of them not certified by step 2b] | rejected claims 0
  - killed by timeout `transCoeffMul_eq_mulShift_twoAminusBB` [lit3->4@144] (heartbeat limit)
  - killed by timeout `exists_transCoeffMul` [lit3->4@178] (heartbeat limit)
  - killed by timeout `transCoeff_char_twoAminusBB` [lit3->4@102] (heartbeat limit)
  - no mutants generated (manual look): add_mem_HF, add_mem_Kset, disjoint_erase_hit, disjoint_hit, inv_mem_Kset, isSquare_of_mem_Ksub, lemma14_divisibility, mem_H_iff, mem_Kadd, mem_P, mem_hit, mem_pts, mem_thru, mul_mem_Kset, neg_mem_Kset, norm2_mem, not_mem_HF_of_atr, nu_mem_Aunits_of_mem_Lunits, nu_mem_Kunits, odd_pow_of_ne_two, orbit_eq_of_mk_eq, separable_cyclotomic_zmod, squarefree_cyclotomic_zmod, tr2_mem, tr2_mem_Kset_m, tr3_mem_Kset

## Layers 6,9 — hypothesis ablation and bridge inventory
# gap checks (ablation + bridge inventory)

## hypothesis ablation
jobs 274 | UNUSED 2 | NEEDED 272 | SKIP 0 | timeout 0 | bad-control decls 0

- UNUSED `congruence_final` : `(hm : 1 ≤ m)`
- UNUSED `lineB_sum` : `(hcard : Nat.card E = p ^ (6 * m))`

see inventory.md for the definition table
## Layer 7 — unused-variable linter
linter (library): 2 warnings in 17 files
linter (scratch): 0 warnings in 0 files

## Verdict
| check | result |
|---|---|
| gate (layer 1) | PASS (264 declarations, standard axioms only) |
| tamper (layer 2) | 0/0 planted defects rejected, **not all rejected** |
| baseline build | 17 of 17 files ok |
| conclusion mutations (layer 4) | **446/446 rejected** (443 by error, 3 by timeout/heartbeat); 0 SURVIVED, 0 unattributed |
| contradiction probe (layer 5) | 0 contradictory, 152 probed ok — no-hyp 59 |
| satisfiability (layer 8) | 0/0 certified [0 with hypotheses, 0 hypothesis-free binders, 0 closed], 0 unresolved, 0 stmt-invalid |
| satisfiability by linked hand-written witness (layer 8b, separate) | 0 theorems linked (0 not certified by layer 8); 0 rejected claims; layer 8 + 8b: 0/0 credited, 0 unresolved |
| hypothesis ablation (layer 6) | 427 needed, **2 unused**, 0 skipped, 0 timeout; bad controls 0 |
| linter, library (layer 7) | 2 warnings in 17 files |
| linter, scratch (layer 7) | 0 warnings in 0 files |
| bridge inventory (layer 9) | 52 notions, 8 has-bridge, 44 NO-BRIDGE (see inventory.md) |

unused hypotheses (check each by hand): `congruence_final`: (hm : 1 ≤ m), `lineB_sum`: (hcard : Nat.card E = p ^ (6 * m))
LEANCHECK DONE Mon Dec  7 09:37:11 PM UTC 2026
