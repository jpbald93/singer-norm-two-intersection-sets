# Singer-norm Lean tree

The arithmetic core of "Norms of lines and two-intersection sets invariant under the Singer subgroup
of order q − √q + 1", in Lean 4 with Mathlib.

| | |
|---|---|
| build | `lake build SingerNorm` — 3291 jobs, exit 0 |
| gate | `./gate.sh` — build, forbidden-token scan, one `#print axioms` per required declaration: `PASS (264 declarations, standard axioms only)` |
| tamper | `tests/tamper.sh` — 53 planted defects, all rejected; the real tree byte-identical afterwards |

`PIN.md` pins the toolchain, Mathlib, the tree and the counts; `RECEIPT.txt` carries the sha256 of every
source. **Status.** Partial. What is proved, statement by statement, is `COVERAGE.md`; the scope of
Lemma 1.7 and the road to it are in `LEAN_L17_SCOPE.md` at the root of the deposit.
