# Layer 5 addendum — the `Fintype` obstruction, closed for 28 of the 85 rows

Run 2026-12-08 01:40–02:15 UTC on the local computer, against the tree the paper cites (`ed6783d`) and the
pinned Mathlib (`1ccd71f89c`, toolchain `leanprover/lean4:v4.25.0`).

## What was blocked, and why the block was not mathematics

The witness pass (`verification/battery/SAT_REPORT.md`) left 110 of 211 theorems unresolved. 85 of them
failed for one reason: the statement prescribes the order or the characteristic of its ambient field, and at
the pin the only finite fields that can be *named* are `ZMod 2` and `ZMod 3`, because `Fintype (GaloisField
p n)` does not synthesise.

That instance is a library convenience, not a theorem. `GaloisField p n` is defined as a splitting field and
`deriving` gives it `Field`, `CharP _ p`, `Finite`, `FiniteDimensional (ZMod p)` and
`IsSplittingField`; only `Fintype` is withheld. `Fintype.ofFinite` supplies it noncomputably, so a witness
can now name a model of every prime-power order.

## Method

For each blocked statement the harness's own existential,

    ∃ <every in-scope binder and section variable>, True

is instantiated by hand with `E := GaloisField p n` and the numeric parameters chosen to satisfy the
statement's cardinality equation; the cardinality hypothesis is discharged by `GaloisField.card` followed by
`norm_num`. Every line of `GALOIS_WITNESS.lean` is a `noncomputable example` that Lean accepts at the pin —
the record is the compiled file, not a claim about it. Deterministic, no model in the loop.

Instance details that mattered: the `Fact p.Prime` instance must be in scope *before* the type
`GaloisField p n` is elaborated (the file does this with a local `haveI`), and each example needs
`noncomputable` because `Fintype.ofFinite` is noncomputable.

## Result

**28 of the 85 rows now carry a Lean-checked witness**, so layer 5 reads 129 of 211 certified rather than
101. The rest of this file lists them with the model used.

| theorem | model | cardinality |
|---|---|---|
| `card_H` | `GaloisField 2 6` | `Nat.card = 2^6` |
| `card_Kadd` | `GaloisField 2 3` | `Nat.card = 2^3` |
| `card_Kset` | `GaloisField 2 3` | `Nat.card = 2^3` |
| `card_Ksub_cubic` | `GaloisField 2 6` | `Nat.card = 2^6` |
| `card_P` | `GaloisField 2 6` | `Nat.card = 2^6` |
| `card_ker_tr3` | `GaloisField 2 3` | `Nat.card = 2^3` |
| `card_line_E` | `GaloisField 2 6` | `Nat.card = 2^6` |
| `card_roots` | `GaloisField 2 6` | `Nat.card = 2^6` |
| `card_traceZero_orbits` | `GaloisField 2 3` | `Nat.card = 2^3` |
| `card_traceZero_units` | `GaloisField 2 3` | `Nat.card = 2^3` |
| `card_trace_zero_E` | `GaloisField 2 6` | `Nat.card = 2^6` |
| `card_units` | `GaloisField 2 6` | `Nat.card = 2^6` |
| `card_unitsPow_cube` | `GaloisField 2 3` | `Nat.card = 2^3` |
| `exists_tr2_eq_one` | `GaloisField 2 4` | `Nat.card = 2^4` |
| `exists_tr2_ne_zero` | `GaloisField 2 4` | `Nat.card = 2^4` |
| `exists_tr3_eq_one` | `GaloisField 2 3` | `Nat.card = 2^3` |
| `exists_tr3_ne_zero` | `GaloisField 2 3` | `Nat.card = 2^3` |
| `norm2_mem` | `GaloisField 3 2` | `Nat.card = 3^2` |
| `normE_mem` | `GaloisField 2 6` | `Nat.card = 2^6` |
| `pow_card_six` | `GaloisField 2 6` | `Nat.card = 2^6` |
| `pow_q_sq` | `GaloisField 3 2` | `Nat.card = 3^2` |
| `tr2_mem` | `GaloisField 3 2` | `Nat.card = 3^2` |
| `tr3K_apply` | `GaloisField 2 3` | `Nat.card = 2^3` |
| `tr3_mem_Kset` | `GaloisField 2 3` | `Nat.card = 2^3` |
| `tr3_surjective_on_Kset` | `GaloisField 2 3` | `Nat.card = 2^3` |
| `trE_mem` | `GaloisField 2 6` | `Nat.card = 2^6` |
| `transCoeff_aug` | `GaloisField 2 6` | `Nat.card = 2^6` |
| `two_le_pow` | `GaloisField 2 3` | `Nat.card = 2^3` |

## What remains in the 85

57 rows are still unresolved, and none of them now fails for the missing instance: each needs a witness
that is more than a field. They fall into four groups, all readable from the statements in
`SAT_TABLE.md`:

1. a non-trivial multiplicative character `χ : MulChar E ℂ` (or one on `Ksub p n E`) together with
   `χ ≠ 1` — 30 rows, including `singer_sum`, `hasse_davenport_two`, `chiTransport_*`;
2. an additive character `ψ` with `FactorsThroughTrace` — 8 rows;
3. an element with a prescribed trace or norm (`x ∈ Kset p n E`, `atr n x = 1`) — 12 rows;
4. a unit group `Eˣ` or a quotient of it — 7 rows.

Each is constructible in principle — a finite field has cyclic unit group, so a character of order dividing
`p^n − 1` exists — but the construction is a Lean term per row, not an instance, and is not claimed here.
Nothing in this addendum changes any paper statement, any proof, or any other layer.

## What this establishes, and what it does not

It establishes that 28 previously unwitnessed statements have inhabited hypotheses in a model Lean checks.
It does not establish non-vacuity for the remaining 82 unresolved statements (57 of them here, 13 needing an
inhabited plane, 9 a number field, 3 witness-search misses), and it is not evidence of contradiction
anywhere: layer 9 finds none in the same 211.
