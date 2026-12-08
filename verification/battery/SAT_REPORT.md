# Layer 5, satisfiability half — the witness pass

Run 2026-12-07 22:16 – 2026-12-08 00:40 UTC on jack, on the tree the paper cites (`ed6783d`, sources
byte-identical to the tag, 17 files). This record replaces the "not established" note in `LEAN_BATTERY.md`
at v1.19.2, where the pass had been skipped by `runall.sh --fast`.

## Method

The harness builds the statement itself:

    ∃ <every in-scope section variable and binder of the theorem>, True

and places it directly after the declaration in a copy of the file, so the theorem's own hypotheses become
the things that must be satisfied. A local model (qwen3:32b, ollama on jack) proposes concrete witnesses —
a type, a value, a one-line tactic for a hypothesis — and **only Lean decides**: every certificate is a
compiled `example`, the model never writes or weakens the statement, and a rejected certificate is fed back
to the model for at most three attempts. Deterministic witness patterns are tried first, before any model
call. The harness is `~/leancheck/lc_audit.py` (step 2b); the module is generated per repo by `mkmod.py`.

Two defaults of the harness were corrected in the course of the pass, and both are part of the record:

1. The type slot's default witness was `ℚ` (or `ℂ`), written for the series' inner-product papers. A
   statement here that needs `[Fintype E]` cannot use `ℚ`. The default is now a nameable finite type:
   `ZMod 2` where the statement needs a field, `Multiplicative (ZMod 2)` where it needs a group. The first
   pass, run with the old default, left 24 statements unresolved for want of a group structure; the
   corrected passes are the ones recorded.
2. The model's hint block, likewise written for the inner-product papers, now names those two types and
   says that `GaloisField p n` has no `Fintype` instance at the pin.

Three passes were run: the full pass (22:16–00:00), then the unresolved statements re-run with the type
default corrected (00:04–00:34), then the ten group-typed and tactic-failed ones re-run with the hint
corrected (00:34–00:40). `SAT_RESULTS.jsonl` is the final state, one row per theorem; the superseded
per-pass files stay on jack and are not part of the deposit.

## Result

**101 of the 211 theorems are SAT-CERTIFIED** — their hypotheses, together with every section variable in
scope, are jointly inhabited, in a certificate Lean accepted. 110 are unresolved, 0 are `stmt-invalid` (the
script's own statement elaborated against a `sorry` in every case, so no statement was malformed), and 0
are `llm-error`.

| | count |
|---|---|
| theorems | 211 (158 distinct statements) |
| SAT-CERTIFIED, deterministic witness | 54 |
| SAT-CERTIFIED, model witness | 47 |
| unresolved | 110 |
| statement invalid / model error | 0 / 0 |

The interesting split is by kind. Of the 72 theorems with **no propositional hypothesis**, 61 certify — as
they should, since almost any model will do. Of the 139 that carry a hypothesis, 40 certify. And the 139
split again: **71 of them pin `Nat.card` of the ambient field, and not one of those 71 is certifiable**;
of the other 68, 40 certify (59%).

## Why the 110 are not certified

| reason | count |
|---|---|
| needs a finite field of prescribed size (`Nat.card E = s^6` and the like) | 71 |
| needs a finite field of prescribed characteristic and size (`CharP E p` with `Fintype E`) | 14 |
| needs an inhabited witness for the tree's abstract `Plane` structure | 13 |
| needs a number field, or a height-one prime of ℤ | 9 |
| witness search missed, no field involved | 3 |

The first two rows are one obstruction: **the pin cannot name a finite field other than `ZMod 2` and
`ZMod 3`.** `GaloisField p n` has no `Fintype` instance at Mathlib `1ccd71f89cbb`, so a statement that
requires a field of order `s^6` (or of characteristic `p` and order `p^n`) has no concrete model to offer —
`#synth Fintype (GaloisField 2 6)` fails, while `Field (ZMod 2)`, `Fintype (ZMod 2)`,
`CommGroup (Multiplicative (ZMod 2))` and `IsCyclic (Multiplicative (ZMod 2))` all resolve
(`FIELDS_AT_PIN.log`, source `fields_at_pin.lean.txt`). That is 85 of the 110.

The plane row is the formalised Lemma 2.6 (`lemma14_divisibility` and its neighbours): the tree states the
divisibility for an arbitrary plane of order `q` and names no concrete plane, so no inhabitant of `Plane q`
can be offered. The number-field row is the Dedekind layer (`𝓞 K`, `heightOneVal`, `HeightOneSpectrum ℤ`).
The last three are plain witness-search misses on statements with no field in them: `padic_step_core` (an
abstract commutative monoid with arithmetic hypotheses), `char_twoAminusBB` (a nontrivial `MulChar` on a
finite group), and `multiplicity_eq_one_of_mem_normalizedFactors_squarefree`.

## What this establishes, and what it does not

It establishes, for 101 statements, that they are not vacuously true for want of an instance: Lean itself
has been shown a model of their hypotheses. It establishes nothing for the other 110, and it is not
evidence that their hypotheses are contradictory — layer 9's contradiction probe finds 0 contradictory
hypothesis sets in the same 211. For the 85 field-order statements the mathematics is not in doubt (a
finite field of every prime-power order exists, and the paper's theorems are stated conditionally on such
an `E`); what is missing is one library instance, not one idea. The line to quote for the paper is: the
witness half reaches the statements whose hypotheses do not prescribe the ambient field, and the reach is
blocked on a Mathlib instance rather than on this paper.

## Records

- `SAT_RESULTS.jsonl` — 211 rows, the harness's own records (statement, status, certificate, attempts).
- `SAT_TABLE.md` — the same, grouped: every unresolved statement under its reason, every certificate as
  the `example` Lean accepted.
- `FIELDS_AT_PIN.log` — the `#synth` check of the instances that exist and the one that does not.

## Addendum, 2026-12-08 02:15 UTC — 28 of the 85, and why the block was an instance

The paragraph above says the 85 field-order rows are blocked by one library instance. That instance is
`Fintype (GaloisField p n)`, which Mathlib withholds although it gives the type `Field`, `CharP`, `Finite`
and `IsSplittingField`. `Fintype.ofFinite` supplies it noncomputably, so a witness can name a model of
every prime-power order. Instantiating the harness's existential by hand for the blocked rows — the
cardinality hypothesis discharged by `GaloisField.card` and `norm_num`, no model in the loop — **28 of the
85 now carry a compiled witness** at the pin. The certificate file is
`verification/galois/GALOIS_WITNESS.lean`; the record, with the model used per row, is
`verification/galois/GALOIS_WITNESS.md`.

The count for this report is therefore **129 of 211 SAT-CERTIFIED, 82 unresolved** (57 of the 85 still
open, plus the 13 plane rows, the 9 number-field rows and the 3 misses). The 57 need more than a field: a
non-trivial multiplicative character (30), an additive character with `FactorsThroughTrace` (8), an element
of prescribed trace or norm such as `x ∈ Kset` (12), or a unit group or quotient (7).
