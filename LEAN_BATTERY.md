# Lean battery, layers 1–10 — run 2026-12-07

The series' battery run on the Singer tree at the commit the paper cites. Layers 4–9 of the fifteen-layer
ladder had been waived at v1.19.0 on the ground that they presuppose a tree proving the paper's numbered
statements. That ground is wrong for layers 4–9 as the harness implements them: each of those checks is a
property of the declarations that exist, not of the paper's eleven. A tree that proves six of them still
carries every one of these layers for the 211 theorems and 267 declarations it does have. They were
therefore run, and this record replaces the waiver.

## What was run

| item | value |
|---|---|
| host | jack (`jackagent@100.72.132.55`, gmktec) |
| source | fresh `git clone --branch v1.19.0` of `jpbald93/singer-norm-two-intersection-sets`, `lean/` |
| tree | `~/singer_run` on jack; sources byte-identical to the clone (`diff -rq`, 17 files) |
| pin | Lean at `ed6783d`; toolchain `leanprover/lean4:v4.25.0`; Mathlib `1ccd71f89cbb` |
| build | `lake build` → **3,291 jobs, exit 0** |
| battery | `bash ~/leancheck/runall.sh singer_run --fast`, 2026-12-07 20:58–21:09 UTC |
| ablation | `AUDIT_MODULE=lc_mod GAPDIR=lc_gap_singer_run python3 ~/leancheck/gapcheck.py`, 21:12–22:05 UTC |
| witnesses | `mkmod.py singer_run` (no `--fast`), then `lc_mod.py` in three passes, 2026-12-07 22:16 – 2026-12-08 00:40 UTC |
| raw records | `verification/battery/` (`RUNALL_REPORT`, `RUNALL_LOG`, `GAPCHECK_REPORT`, `GAPCHECK_INVENTORY`, `lint.json`, `SAT_REPORT`, `SAT_TABLE`, `SAT_RESULTS.jsonl`, `FIELDS_AT_PIN.log`) |

The tree was not edited. The mutation layer restores its copy and compares byte-identically
(`real tree restored, byte-identical`), and `diff -rq` against the clone after the whole run reports no
difference.

## Verdict, in the paper's fifteen-layer numbering

| layer | check | result |
|---|---|---|
| 1 build | `lake build` | **PASS** — 3,291 jobs, exit 0 |
| 2 no hole | gate forbidden-token scan | **PASS** — no `sorry`, `admit`, `native_decide` |
| 3 axioms | `#print axioms`, 264 gated declarations | **PASS** — all on `propext`, `Classical.choice`, `Quot.sound` |
| 4 hypotheses used | ablation, 146 declarations with hypotheses, 274 jobs | **272 NEEDED, 2 UNUSED**, 0 skipped, 0 timeout, all controls compiled (§4) |
| 5 conclusion used | conclusion mutation, 211 theorems; then witnesses that the hypotheses are inhabited | **443 killed, 0 survived**, 3 killed only by timeout (§5); satisfiability **101 of 211 certified**, 110 unresolved with their reasons (§5b) |
| 6 forbidden constructs | gate token scan + unused-variable linter | token scan clean; linter **2 warnings**, both the unused `hcard` (§4) |
| 7 tamper | `tests/tamper.sh` | **PASS** — 53 defects rejected, 0 missed, tree restored |
| 8 mutation | same run as layer 5 | **446 mutants, 443 killed, 3 timeout, 0 survived**; 26 declarations produced no mutant (§5) |
| 9 contradiction | contradiction probe, 211 theorems | **0 contradictory**; 152 ok, 59 no-hypothesis, 0 invalid, 0 timeout |
| 10 definition bridges | gapcheck inventory + `LAYER10_BRIDGES.md` | heuristic: 52 notions, 8 bridged, 44 flagged (§6); the manual bridge record covers 14 and names 3 narrowings |

How the harness's step numbers map to the ladder, since the two differ: harness 1 `gate` = ladder 1–3;
harness 4 `mutations` = ladder 8; harness 5 `contradiction` = ladder 9; harness 6 `ablation` = ladder 4;
harness 7 `linter` = ladder 6; harness 8 `satisfiability` = part of ladder 5; harness 9 `inventory` =
ladder 10.

## 4 — hypotheses used

274 ablation jobs over the 146 declarations that carry hypotheses: **272 NEEDED, 2 UNUSED, 0 SKIP,
0 timeout, 0 bad-control declarations**. The two unused ones:

- `congruence_final`: `(hm : 1 ≤ m)`.
- `lineB_sum`: `(hcard : Nat.card E = p ^ (6 * m))`.

`hcard` is also the only finding of the linter, which reports 2 warnings in 17 files, both the unused
`hcard` — once in `psiB` (`Transport.lean:313`) and once in `lineB_sum` (`TransportLine.lean:220`). Neither
is a defect in a proof: both declarations are true without the hypothesis, so the hypothesis is redundant
rather than the proof incomplete. They are left in place, because dropping a hypothesis strengthens a Lean
statement that the paper's prose does not claim, and a change of that kind belongs to the mathematics, not
to a verification pass. Recorded here as UNUSED, which is what the layer asks for.

## 5, 8 — conclusion used, and mutants

211 theorems, **446 mutants generated, 443 killed, 3 killed only by timeout, 0 survived, 0 unattributed**.
The three timeouts are named in the run record and are all mutants of the transport lemmas, at the same
mutation site:

- `transCoeffMul_eq_mulShift_twoAminusBB` `[lit3->4@144]`
- `exists_transCoeffMul` `[lit3->4@178]`
- `transCoeff_char_twoAminusBB` `[lit3->4@102]`

A killed-by-timeout mutant is not the same as a killed one: the record says timeout, and the layer is
reported as 443 killed plus 3 timeouts rather than 446 killed.

Twenty-six declarations produced no mutant at all and are listed for manual inspection in the run record
(`add_mem_HF`, `add_mem_Kset`, `disjoint_erase_hit`, `disjoint_hit`, `inv_mem_Kset`,
`isSquare_of_mem_Ksub`, `lemma14_divisibility`, `mem_H_iff`, `mem_Kadd`, `mem_P`, `mem_hit`, `mem_pts`,
`mem_thru`, `mul_mem_Kset`, `neg_mem_Kset`, `norm2_mem`, `not_mem_HF_of_atr`, `nu_mem_Aunits_of_mem_Lunits`,
`nu_mem_Kunits`, `odd_pow_of_ne_two`, `orbit_eq_of_mk_eq`, `separable_cyclotomic_zmod`,
`squarefree_cyclotomic_zmod`, `tr2_mem`, `tr2_mem_Kset_m`, `tr3_mem_Kset`). Most are membership and
separation lemmas whose statements the generator cannot mutate into a well-typed one. `lemma14_divisibility`
was the exception worth naming: the formalised Lemma 2.6, a paper-level theorem, and the generator gave it
no mutant. Three mutants are now written by hand against its statement — conclusion `(n-m) ∣ (q+1)`,
conclusion `(n-m) ∣ (q*q)`, and hypothesis `n < m` — and **all three are rejected by Lean** at the pin, so
the declaration carries killed-mutant evidence; the diffs and the compiler logs are in
`verification/galois/mutants/`. The other 25 remain generator coverage holes.

## 9 — contradiction

211 probes: **0 contradictory hypothesis sets**, 152 `ok`, 59 `no-hyp` (statements with no hypotheses to
combine), 0 `invalid`, 0 timeout. The 59 are counted as no-hypothesis rather than as support.

## 5b — satisfiability, the witness half of layer 5

**Run, and it reaches 101 of 211.** The `--fast` run had left this half empty — the harness line
`sat = []  # fast mode` — and it was recorded as a hole. It has now been run on the same tree, in three
passes, 2026-12-07 22:16 – 2026-12-08 00:40 UTC. The harness builds the statement itself,
`∃ <every in-scope section variable and binder of the theorem>, True`, places it after the declaration, and
has a local model (qwen3:32b on jack) propose concrete witnesses; **only Lean decides**, every certificate
is a compiled `example`, and the model never writes or weakens the statement. Two harness defaults written
for the series' inner-product papers were corrected during the pass — the type slot defaulted to `ℚ`, and
now picks `ZMod 2` (a field) or `Multiplicative (ZMod 2)` (a group) when the statement needs `Fintype`; the
prompt hints name the same two types — and the first pass's 24 group-structure failures are an artefact of
the old default, not of the tree. `SAT_REPORT.md` is the write-up; `SAT_RESULTS.jsonl` the 211 rows.

| | count |
|---|---|
| SAT-CERTIFIED — deterministic witness / model witness | **101** (54 / 47) |
| unresolved | 110 |
| statement invalid, model error | 0, 0 |

Of the 72 theorems with no propositional hypothesis, 61 certify; of the 139 that carry one, 40 certify.
The 139 split sharply: 71 of them pin `Nat.card` of the ambient field and **none** of those 71 is
certifiable, while 40 of the other 68 are.

**Why the 110 were unresolved.** 71 needed a finite field of a prescribed size, 14 one of a prescribed
characteristic and size, 13 an inhabited witness for the tree's abstract `Plane` (that is the formalised
Lemma 2.6 and its neighbours — no concrete plane is named), 9 a number field or a height-one prime of ℤ,
and 3 were plain witness-search misses with no field involved. The first two were one obstruction: at the
pin `GaloisField p n` has **no `Fintype` instance**, so the only nameable finite fields were `ZMod 2` and
`ZMod 3` (`FIELDS_AT_PIN.log`). That is 85 of the 110.

**Addendum, 2026-12-08 — the instance and 28 of the 85.** `Fintype.ofFinite` supplies the missing instance
noncomputably, so `GaloisField p n` can be named at any prime-power order. Instantiating the harness's
existential by hand for the blocked rows, with the cardinality hypothesis discharged by `GaloisField.card`,
**28 of the 85 now carry a compiled witness** (`verification/galois/GALOIS_WITNESS.lean`, record
`GALOIS_WITNESS.md`): `card_H`, `card_Kadd`, `card_Kset`, `card_Ksub_cubic`, `card_P`, `card_ker_tr3`,
`card_line_E`, `card_roots`, `card_traceZero_orbits`, `card_traceZero_units`, `card_trace_zero_E`,
`card_units`, `card_unitsPow_cube`, `exists_tr2_eq_one`, `exists_tr2_ne_zero`, `exists_tr3_eq_one`,
`exists_tr3_ne_zero`, `norm2_mem`, `normE_mem`, `pow_card_six`, `pow_q_sq`, `tr2_mem`, `tr3K_apply`,
`tr3_mem_Kset`, `tr3_surjective_on_Kset`, `trE_mem`, `transCoeff_aug`, `two_le_pow`. The count is therefore
**129 of 211 certified**, 82 unresolved.

**Why the remaining 57 do not fall to the same fix.** Each needs a witness that is more than a field: a
non-trivial multiplicative character (30 rows, including `singer_sum` and `hasse_davenport_two`), an
additive character with `FactorsThroughTrace` (8), an element of prescribed trace or norm such as `x ∈ Kset`
(12), or a unit group or quotient of one (7). Each is constructible in principle — the unit group of a
finite field is cyclic — but it is a Lean term per row, not an instance.

**What it establishes.** For 129 statements, Lean has been shown a model of their hypotheses, so they are
not vacuously true for want of an instance. For the other 82 it establishes nothing — and it is not
evidence of contradiction: layer 9 finds 0 contradictory hypothesis sets in the same 211. For the 57
remaining field-order statements a finite field of every prime-power order exists and can now be named; what
is missing is the character or element witness, not the field.

## 10 — definition-bridge inventory

The heuristic inventory lists 52 locally-defined notions: **8 flagged has-bridge, 44 NO-BRIDGE**. The
heuristic looks for a lemma that mentions the notion and a statement of the same shape, so it misses every
bridge that is a theorem rather than a restatement — including all fourteen that `LAYER10_BRIDGES.md`
records by hand (`nu`/`nuBar`, `H`, `lineB`, `twoAminusBB`, `transCoeff`, `lineCount`, `heightOneVal`, and
the rest), and the three narrowings that record names. The number to quote for this paper is the manual
one; the inventory is evidence only that the heuristic cannot see these bridges, which is a known limit of
layer 9 and is why the series also carries layer 10.

## Reproducing

```bash
ssh jackagent@100.72.132.55
git clone --branch v1.19.0 https://github.com/jpbald93/singer-norm-two-intersection-sets /tmp/s
mkdir -p ~/singer_run && cp -r /tmp/s/lean/. ~/singer_run/
mkdir -p ~/singer_run/.lake && ln -sfn ~/snevily_lean/.lake/packages ~/singer_run/.lake/packages
cd ~/singer_run && ~/.elan/bin/lake build
cd ~ && bash ~/leancheck/runall.sh singer_run --fast          # layers 1,2,4,5,7,8,9
cd ~/leancheck && AUDIT_MODULE=lc_mod AUDIT_MODULE_DIR=$HOME/lc_mod \
  GAPDIR=lc_gap_singer_run python3 gapcheck.py                # layers 4,10 (ablation, inventory)
cd ~/leancheck && python3 mkmod.py singer_run                 # no --fast: the witness jobs are kept
cd ~/lc_mod && python3 lc_mod.py                              # layer 5b (satisfiability), resumable
```

The `--fast` flag is what leaves the sat pass empty; dropping it runs the local model over all 211
theorems and takes hours, which is the one thing this record still owes.
