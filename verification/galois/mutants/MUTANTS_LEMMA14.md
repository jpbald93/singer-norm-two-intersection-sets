# Hand-written mutants for `lemma14_divisibility`

Run 2026-12-08 02:05–02:20 UTC, local computer, tree `ed6783d`, Mathlib pin `1ccd71f89c`.

## Why

The mutation battery killed 443 of 446 mutants, but `lemma14_divisibility` produced none: the generator's
syntactic mutations of this statement did not typecheck, so the declaration had no killed-mutant evidence
and the record (`LEAN_BATTERY.md` §5, `SAT_REPORT.md`) said its only machine evidence was the axiom audit.
That is a gap in the *generator*, not in the theorem. The three mutants below are written by hand against
the statement and checked the same way the battery checks its own: the mutant must be **rejected** by Lean,
which shows the proof depends on the exact claim.

## Mutants

| id | change | Lean's answer |
|---|---|---|
| M1 | conclusion `(n - m) ∣ q` → `(n - m) ∣ (q + 1)` | rejected — `hdvd` has type `(n-m) ∣ q`, expected `(n-m) ∣ (q+1)` (Lemma14.lean:269) |
| M2 | hypothesis `(hmn : m < n)` → `(hmn : n < m)` | rejected — `hmn` has type `n < m`, expected `m < n`, and `omega` then fails at Lemma14.lean:210 |
| M3 | conclusion `(n - m) ∣ q` → `(n - m) ∣ (q * q)` | rejected — same application mismatch as M1 at Lemma14.lean:269 |

All three were compiled from a byte-copy of `lean/SingerNorm/Lemma14.lean` with only the one line changed;
`lake env lean` exits 1 on each, and exits 0 on the unmodified file at the same pin. The diffs are in
`MUTANTS.diff`.

## Consequence for the record

The declaration is no longer in the "no mutant" class: it now has 3 killed mutants, and the sentence in
`LEAN_BATTERY.md` §5 and in the paper's §11 that made it the exception is corrected to say so. The
remaining no-mutant declarations (25) are still generator coverage holes — they are membership and
separation lemmas whose statements the generator cannot mutate into well-typed terms — and are unchanged by
this pass.
