# Singer-norm Lean tree

The arithmetic core of "Norms of lines and two-intersection sets invariant under the Singer subgroup
of order q − √q + 1", in Lean 4 with Mathlib.

| | |
|---|---|
| build | `lake build SingerNorm` — 3018 jobs, exit 0 |
| gate | `./gate.sh` — build, forbidden-token scan, one `#print axioms` per required declaration |
| tamper | `tests/tamper.sh` — five planted defects, all rejected; real tree byte-identical afterwards |
| source | `SingerNorm/Basic.lean` |

**Status.** Partial. What is proved, and which paper statements have no Lean counterpart yet, is in
`COVERAGE.md`. No theorem of the paper is proved here yet; the paper says so.
