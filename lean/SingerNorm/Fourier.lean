import SingerNorm.Basic
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Fourier inversion on a finite abelian group

This file supplies the step that the proof of Theorem 1.1 needs between the character sums
(Lemma 1.6, Lemma 1.7) and the group-ring identity: **the characters of a finite abelian group
separate functions**.  Precisely, if a function `f : A → ℂ` has vanishing character sum
`∑ a, f a * χ a` at every character `χ`, then `f = 0`.

The proof is the standard two orthogonality relations, both proved here on top of Mathlib's
`MulChar` API:

* `sum_eq_zero_of_ne_one` (Mathlib): `χ ≠ 1 → ∑ a, χ a = 0`;
* `sum_char_eq_zero` (here): `a ≠ 1 → ∑ χ, χ a = 0`, by multiplying by a character that does not
  vanish at `a` (`MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity`) and using that multiplication
  permutes the character group;

and then a double sum: `∑ a, f a * ∑ χ, χ (a * b⁻¹) = ∑ χ, (∑ a, f a * χ a) * χ (b⁻¹) = 0` on one
side, and `= f b * |A|` on the other because `∑ χ, χ (a * b⁻¹)` vanishes unless `a = b`.

The paper's `A = K^* / F_s^*` is a finite abelian group, so the theorems apply to it verbatim; the
bookkeeping that identifies the two sides of the group-ring identity with two functions on `A` is the
next step, not this one.
-/

namespace SingerNorm

open scoped Classical

variable {A : Type*} [CommGroup A] [Fintype A]

/-- The character group of a finite abelian group is finite, so sums over it make sense. -/
noncomputable instance mulCharFintype : Fintype (MulChar A ℂ) := Fintype.ofFinite _

/-- The number of characters equals the order of the group. -/
theorem card_mulChar : Nat.card (MulChar A ℂ) = Nat.card A := by
  rw [MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity A ℂ]
  refine Nat.card_congr ?_
  refine
    { toFun := fun u => (u : A)
      invFun := fun a => ⟨a, a⁻¹, mul_inv_cancel a, inv_mul_cancel a⟩
      left_inv := fun u => by ext; rfl
      right_inv := fun a => rfl }

/-- **Second orthogonality.**  For `a ≠ 1`, the sum of `χ a` over all characters vanishes. -/
theorem sum_char_eq_zero {a : A} (ha : a ≠ 1) : ∑ χ : MulChar A ℂ, χ a = 0 := by
  classical
  obtain ⟨ψ, hψ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity A ℂ ha
  refine eq_zero_of_mul_eq_self_left hψ ?_
  simp only [Finset.mul_sum, ← MulChar.mul_apply]
  exact Fintype.sum_bijective _ (Group.mulLeft_bijective ψ) _ _ fun χ' => rfl

/-- **Second orthogonality, at the identity.** -/
theorem sum_char_one : ∑ χ : MulChar A ℂ, χ (1 : A) = (Nat.card A : ℂ) := by
  have h1 : ∀ χ : MulChar A ℂ, χ (1 : A) = 1 := fun χ => map_one χ
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [← Nat.card_eq_fintype_card, card_mulChar]

/-- **Fourier inversion, separation form.**  A complex-valued function on a finite abelian group
whose character sums all vanish is zero. -/
theorem eq_zero_of_fourier (f : A → ℂ) (h : ∀ χ : MulChar A ℂ, ∑ a, f a * χ a = 0) : f = 0 := by
  classical
  funext b
  -- swap the two sums
  have hswap : ∑ a, f a * (∑ χ : MulChar A ℂ, χ (a * b⁻¹))
      = ∑ χ : MulChar A ℂ, ∑ a, f a * χ (a * b⁻¹) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  have hinner : ∀ χ : MulChar A ℂ, ∑ a, f a * χ (a * b⁻¹) = 0 := by
    intro χ
    have hsplit : ∑ a, f a * χ (a * b⁻¹) = (∑ a, f a * χ a) * χ b⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro a _
      rw [map_mul]
      ring
    rw [hsplit, h χ, zero_mul]
  have hzero : ∑ a, f a * (∑ χ : MulChar A ℂ, χ (a * b⁻¹)) = 0 := by
    rw [hswap]
    exact Finset.sum_eq_zero (fun χ _ => hinner χ)
  -- the same sum, collapsed at `a = b`
  have hval : ∑ a, f a * (∑ χ : MulChar A ℂ, χ (a * b⁻¹)) = f b * (Nat.card A : ℂ) := by
    have hterm : ∀ a, a ≠ b → f a * (∑ χ : MulChar A ℂ, χ (a * b⁻¹)) = 0 := by
      intro a hab
      have hne : a * b⁻¹ ≠ 1 := by
        intro hcon
        exact hab (by
          calc a = a * b⁻¹ * b := by group
            _ = 1 * b := by rw [hcon]
            _ = b := one_mul b)
      rw [sum_char_eq_zero hne, mul_zero]
    calc ∑ a, f a * (∑ χ : MulChar A ℂ, χ (a * b⁻¹))
        = f b * (∑ χ : MulChar A ℂ, χ (b * b⁻¹)) :=
          Finset.sum_eq_single (s := Finset.univ) (a := b)
            (f := fun a => f a * (∑ χ : MulChar A ℂ, χ (a * b⁻¹)))
            (fun a _ hab => hterm a hab) (fun hb => absurd (Finset.mem_univ b) hb)
      _ = f b * (Nat.card A : ℂ) := by rw [mul_inv_cancel b, sum_char_one]
  rw [hval] at hzero
  have hpos : (Nat.card A : ℂ) ≠ 0 := by
    have : 0 < Nat.card A := Nat.card_pos
    exact_mod_cast this.ne'
  exact (mul_eq_zero.mp hzero).resolve_right hpos

/-- **Fourier inversion, comparison form.**  Two functions with the same character sums at every
nontrivial character and the same total are equal. -/
theorem eq_of_fourier_eq (f g : A → ℂ)
    (h : ∀ χ : MulChar A ℂ, χ ≠ 1 → ∑ a, f a * χ a = ∑ a, g a * χ a)
    (h1 : ∑ a, f a = ∑ a, g a) : f = g := by
  classical
  have hd : ∀ χ : MulChar A ℂ, ∑ a, (f a - g a) * χ a = 0 := by
    intro χ
    have hsplit : ∑ a, (f a - g a) * χ a = ∑ a, f a * χ a - ∑ a, g a * χ a := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro a _
      ring
    rw [hsplit]
    by_cases hχ : χ = 1
    · subst hχ
      have hone : ∀ a : A, (1 : MulChar A ℂ) a = 1 := fun a =>
        MulChar.one_apply (isUnit_iff_exists_inv.mpr ⟨a⁻¹, mul_inv_cancel a⟩)
      have hf : ∑ a, f a * (1 : MulChar A ℂ) a = ∑ a, f a := by
        refine Finset.sum_congr rfl ?_
        intro a _
        rw [hone a, mul_one]
      have hg : ∑ a, g a * (1 : MulChar A ℂ) a = ∑ a, g a := by
        refine Finset.sum_congr rfl ?_
        intro a _
        rw [hone a, mul_one]
      rw [hf, hg, h1, sub_self]
    · rw [h χ hχ, sub_self]
  have := eq_zero_of_fourier (fun a => f a - g a) hd
  funext a
  exact sub_eq_zero.mp (congrFun this a)

/-- **Fourier inversion for group-ring coefficients.**  Two integer-valued functions on a finite
abelian group that have the same total and the same character sums at every nontrivial character are
equal.  This is the form the proof of Theorem 1.1 uses: two elements of `ℤ[A]` with the same character
values and the same augmentation coincide. -/
theorem eq_of_fourier_eq_int (f g : A → ℤ)
    (h : ∀ χ : MulChar A ℂ, χ ≠ 1 → ∑ a, (f a : ℂ) * χ a = ∑ a, (g a : ℂ) * χ a)
    (h1 : ∑ a, f a = ∑ a, g a) : f = g := by
  classical
  have hf : ∀ a, ((f a : ℤ) : ℂ) = (f a : ℂ) := fun a => rfl
  have hfcast : ∑ a, ((f a : ℤ) : ℂ) = ∑ a, ((g a : ℤ) : ℂ) := by
    have := congrArg (fun z : ℤ => (z : ℂ)) h1
    simpa using this
  have := eq_of_fourier_eq (fun a => (f a : ℂ)) (fun a => (g a : ℂ)) h hfcast
  funext a
  exact_mod_cast congrFun this a

end SingerNorm
