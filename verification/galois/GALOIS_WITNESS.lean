import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Layer 5 addendum: witnesses for the rows blocked by the missing `Fintype` instance

At the pin (Mathlib `1ccd71f89c`) `GaloisField p n` carries `Field`, `CharP` and `Finite`, but not a
`Fintype` instance, so the witness pass of 2026-12-08 could not name a model of any prescribed order and
left 85 statements unresolved for that reason.  `Fintype.ofFinite` supplies the missing instance locally
(noncomputably) and every witness below is checked by Lean at the pin.

Each witness is the existential the harness builds: an ambient field `E := GaloisField p n`, its
structure, the numeric parameters of the statement, and the cardinality hypothesis, proved from
`GaloisField.card`.  Nothing about the paper's tree changes; these are models.

Generated 2026-12-08 by the layer-5 addendum; every `example` below compiles at the pin.
-/

set_option linter.unusedVariables false

open scoped Classical

/-- Witness for `card_H`. -/
noncomputable example : ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (s : ℕ) (hs : 2 ≤ s) (hcard : Nat.card E = s ^ 6), True := by

  classical
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨GaloisField 2 6, inferInstance, (Fintype.ofFinite _), inferInstance, 2, by norm_num, (by rw [GaloisField.card 2 6 (by decide)]; try norm_num), trivial⟩
/-- Witness for `card_Kadd`. -/
noncomputable example : ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : Fact p.Prime) (_ : CharP E p) (hcard : Nat.card E = p ^ (3 * n)), True := by

  classical
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨2, 1, GaloisField 2 3, inferInstance, (Fintype.ofFinite _), ⟨by decide⟩, inferInstance, (by rw [GaloisField.card 2 3 (by decide)]; try norm_num), trivial⟩
/-- Witness for `card_Kset`. -/
noncomputable example : ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : Fact p.Prime) (_ : CharP E p) (hcard : Nat.card E = p ^ (3 * n)), True := by

  classical
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨2, 1, GaloisField 2 3, inferInstance, (Fintype.ofFinite _), ⟨by decide⟩, inferInstance, (by rw [GaloisField.card 2 3 (by decide)]; try norm_num), trivial⟩
/-- Witness for `card_Ksub_cubic`. -/
noncomputable example : ∃ (p m : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : Fact p.Prime) (_ : CharP E p) (hcard : Nat.card E = p ^ (6 * m)), True := by

  classical
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨2, 1, GaloisField 2 6, inferInstance, (Fintype.ofFinite _), inferInstance, ⟨by decide⟩, inferInstance, (by rw [GaloisField.card 2 6 (by decide)]; try norm_num), trivial⟩
/-- Witness for `card_P`. -/
noncomputable example : ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (s : ℕ) (hs : 1 ≤ s) (hcard : Nat.card E = s ^ 6), True := by

  classical
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨GaloisField 2 6, inferInstance, (Fintype.ofFinite _), inferInstance, 2, by norm_num, (by rw [GaloisField.card 2 6 (by decide)]; try norm_num), trivial⟩
/-- Witness for `card_ker_tr3`. -/
noncomputable example : ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : Fact p.Prime) (_ : CharP E p) (hcard : Nat.card E = p ^ (3 * n)), True := by

  classical
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨2, 1, GaloisField 2 3, inferInstance, (Fintype.ofFinite _), ⟨by decide⟩, inferInstance, (by rw [GaloisField.card 2 3 (by decide)]; try norm_num), trivial⟩
/-- Witness for `card_line_E`. -/
noncomputable example : ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : Fact p.Prime) (_ : CharP E p) (m : ℕ) (hcard : Nat.card E = p ^ (6 * m)) (_ : DecidableEq E), True := by

  classical
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨2, 1, GaloisField 2 6, inferInstance, (Fintype.ofFinite _), inferInstance, ⟨by decide⟩, inferInstance, 1, (by rw [GaloisField.card 2 6 (by decide)]; try norm_num), inferInstance, trivial⟩
/-- Witness for `card_roots`. -/
noncomputable example : ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (s : ℕ) (hcard : Nat.card E = s ^ 6) (n : ℕ), True := by

  classical
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨GaloisField 2 6, inferInstance, (Fintype.ofFinite _), inferInstance, 2, (by rw [GaloisField.card 2 6 (by decide)]; try norm_num), 1, trivial⟩
/-- Witness for `card_traceZero_orbits`. -/
noncomputable example : ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : Fact p.Prime) (_ : CharP E p) (hcard : Nat.card E = p ^ (3 * n)), True := by

  classical
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨2, 1, GaloisField 2 3, inferInstance, (Fintype.ofFinite _), inferInstance, ⟨by decide⟩, inferInstance, (by rw [GaloisField.card 2 3 (by decide)]; try norm_num), trivial⟩
/-- Witness for `card_traceZero_units`. -/
noncomputable example : ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : Fact p.Prime) (_ : CharP E p) (hcard : Nat.card E = p ^ (3 * n)), True := by

  classical
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨2, 1, GaloisField 2 3, inferInstance, (Fintype.ofFinite _), ⟨by decide⟩, inferInstance, (by rw [GaloisField.card 2 3 (by decide)]; try norm_num), trivial⟩
/-- Witness for `card_trace_zero_E`. -/
noncomputable example : ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : Fact p.Prime) (_ : CharP E p) (m : ℕ) (hcard : Nat.card E = p ^ (6 * m)), True := by

  classical
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨2, 1, GaloisField 2 6, inferInstance, (Fintype.ofFinite _), ⟨by decide⟩, inferInstance, 1, (by rw [GaloisField.card 2 6 (by decide)]; try norm_num), trivial⟩
/-- Witness for `card_units`. -/
noncomputable example : ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (s : ℕ) (hcard : Nat.card E = s ^ 6), True := by

  classical
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨GaloisField 2 6, inferInstance, (Fintype.ofFinite _), inferInstance, 2, (by rw [GaloisField.card 2 6 (by decide)]; try norm_num), trivial⟩
/-- Witness for `card_unitsPow_cube`. -/
noncomputable example : ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : Fact p.Prime) (_ : CharP E p) (hcard : Nat.card E = p ^ (3 * n)), True := by

  classical
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨2, 1, GaloisField 2 3, inferInstance, (Fintype.ofFinite _), inferInstance, ⟨by decide⟩, inferInstance, (by rw [GaloisField.card 2 3 (by decide)]; try norm_num), trivial⟩
/-- Witness for `exists_tr2_eq_one`. -/
noncomputable example : ∃ (n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : CharP E 2) (hcard : Nat.card E = (2 ^ n) ^ 2), True := by

  classical
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨2, GaloisField 2 4, inferInstance, (Fintype.ofFinite _), inferInstance, inferInstance, (by rw [GaloisField.card 2 4 (by decide)]; try norm_num), trivial⟩
/-- Witness for `exists_tr2_ne_zero`. -/
noncomputable example : ∃ (n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : CharP E 2) (hcard : Nat.card E = (2 ^ n) ^ 2), True := by

  classical
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨2, GaloisField 2 4, inferInstance, (Fintype.ofFinite _), inferInstance, inferInstance, (by rw [GaloisField.card 2 4 (by decide)]; try norm_num), trivial⟩
/-- Witness for `exists_tr3_eq_one`. -/
noncomputable example : ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : Fact p.Prime) (_ : CharP E p) (hcard : Nat.card E = p ^ (3 * n)), True := by

  classical
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨2, 1, GaloisField 2 3, inferInstance, (Fintype.ofFinite _), ⟨by decide⟩, inferInstance, (by rw [GaloisField.card 2 3 (by decide)]; try norm_num), trivial⟩
/-- Witness for `exists_tr3_ne_zero`. -/
noncomputable example : ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : Fact p.Prime) (_ : CharP E p) (hcard : Nat.card E = p ^ (3 * n)), True := by

  classical
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨2, 1, GaloisField 2 3, inferInstance, (Fintype.ofFinite _), ⟨by decide⟩, inferInstance, (by rw [GaloisField.card 2 3 (by decide)]; try norm_num), trivial⟩
/-- Witness for `norm2_mem`. -/
noncomputable example : ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : Fact p.Prime) (_ : CharP E p) (hcard : Nat.card E = (p ^ n) ^ 2) (x : E), True := by

  classical
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨3, 1, GaloisField 3 2, inferInstance, (Fintype.ofFinite _), ⟨by decide⟩, inferInstance, (by rw [GaloisField.card 3 2 (by decide)]; try norm_num), (0 : GaloisField 3 2), trivial⟩
/-- Witness for `normE_mem`. -/
noncomputable example : ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (p m : ℕ) (_ : Fact p.Prime) (_ : CharP E p) (hcard : Nat.card E = p ^ (6 * m)) (x : E), True := by

  classical
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨GaloisField 2 6, inferInstance, (Fintype.ofFinite _), inferInstance, 2, 1, ⟨by decide⟩, inferInstance, (by rw [GaloisField.card 2 6 (by decide)]; try norm_num), (0 : GaloisField 2 6), trivial⟩
/-- Witness for `pow_card_six`. -/
noncomputable example : ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (p m : ℕ) (_ : Fact p.Prime) (_ : CharP E p) (hcard : Nat.card E = p ^ (6 * m)) (x : E), True := by

  classical
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨GaloisField 2 6, inferInstance, (Fintype.ofFinite _), inferInstance, 2, 1, ⟨by decide⟩, inferInstance, (by rw [GaloisField.card 2 6 (by decide)]; try norm_num), (0 : GaloisField 2 6), trivial⟩
/-- Witness for `pow_q_sq`. -/
noncomputable example : ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : Fact p.Prime) (_ : CharP E p) (hcard : Nat.card E = (p ^ n) ^ 2) (x : E), True := by

  classical
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨3, 1, GaloisField 3 2, inferInstance, (Fintype.ofFinite _), ⟨by decide⟩, inferInstance, (by rw [GaloisField.card 3 2 (by decide)]; try norm_num), (0 : GaloisField 3 2), trivial⟩
/-- Witness for `tr2_mem`. -/
noncomputable example : ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : Fact p.Prime) (_ : CharP E p) (hcard : Nat.card E = (p ^ n) ^ 2) (x : E), True := by

  classical
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨3, 1, GaloisField 3 2, inferInstance, (Fintype.ofFinite _), ⟨by decide⟩, inferInstance, (by rw [GaloisField.card 3 2 (by decide)]; try norm_num), (0 : GaloisField 3 2), trivial⟩
/-- Witness for `tr3K_apply`. -/
noncomputable example : ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : Fact p.Prime) (_ : CharP E p) (hcard : Nat.card E = p ^ (3 * n)) (x : E), True := by

  classical
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨2, 1, GaloisField 2 3, inferInstance, (Fintype.ofFinite _), ⟨by decide⟩, inferInstance, (by rw [GaloisField.card 2 3 (by decide)]; try norm_num), (0 : GaloisField 2 3), trivial⟩
/-- Witness for `tr3_mem_Kset`. -/
noncomputable example : ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : Fact p.Prime) (_ : CharP E p) (hcard : Nat.card E = p ^ (3 * n)) (x : E), True := by

  classical
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨2, 1, GaloisField 2 3, inferInstance, (Fintype.ofFinite _), ⟨by decide⟩, inferInstance, (by rw [GaloisField.card 2 3 (by decide)]; try norm_num), (0 : GaloisField 2 3), trivial⟩
/-- Witness for `tr3_surjective_on_Kset`. -/
noncomputable example : ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : Fact p.Prime) (_ : CharP E p) (hcard : Nat.card E = p ^ (3 * n)), True := by

  classical
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨2, 1, GaloisField 2 3, inferInstance, (Fintype.ofFinite _), ⟨by decide⟩, inferInstance, (by rw [GaloisField.card 2 3 (by decide)]; try norm_num), trivial⟩
/-- Witness for `trE_mem`. -/
noncomputable example : ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (p m : ℕ) (_ : Fact p.Prime) (_ : CharP E p) (hcard : Nat.card E = p ^ (6 * m)) (x : E), True := by

  classical
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨GaloisField 2 6, inferInstance, (Fintype.ofFinite _), inferInstance, 2, 1, ⟨by decide⟩, inferInstance, (by rw [GaloisField.card 2 6 (by decide)]; try norm_num), (0 : GaloisField 2 6), trivial⟩
/-- Witness for `transCoeff_aug`. -/
noncomputable example : ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (p m : ℕ) (_ : Fact p.Prime) (_ : CharP E p) (hcard : Nat.card E = p ^ (6 * m)), True := by

  classical
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨GaloisField 2 6, inferInstance, (Fintype.ofFinite _), inferInstance, 2, 1, ⟨by decide⟩, inferInstance, (by rw [GaloisField.card 2 6 (by decide)]; try norm_num), trivial⟩
/-- Witness for `two_le_pow`. -/
noncomputable example : ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : Fact p.Prime) (_ : CharP E p) (hcard : Nat.card E = p ^ (3 * n)), True := by

  classical
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨2, 1, GaloisField 2 3, inferInstance, (Fintype.ofFinite _), ⟨by decide⟩, inferInstance, (by rw [GaloisField.card 2 3 (by decide)]; try norm_num), trivial⟩
