import SingerNorm.Fourier
import SingerNorm.Instantiation
import SingerNorm.Trace

/-!
# The coefficient side of Theorem 1.1: `2A - B · B` on the group ring

The proof of Theorem 1.1 ends with a Fourier inversion: two elements of `ℤ[A]` with the same
augmentation and the same character sums at every nontrivial character are equal, and one of them is
`ν(ℓ₁)`. This file supplies the other one, `2A - B · B`:

* `prodCoeff B` is the coefficient function of the product `B · B = ∑_{y,z ∈ B} [y z]` in `ℤ[A]`,
  and `twoAminusBB B` is the coefficient function of `2 · [A] - B · B`, i.e. `a ↦ 2 - (B · B)(a)`;
* `sum_prodCoeff`, `sum_twoAminusBB`: the two augmentations, `|B| ^ 2` and `2|A| - |B| ^ 2`;
* `char_prodCoeff`, `char_twoAminusBB`: the character sums, `ψ(B) ^ 2` and `- ψ(B) ^ 2`;
* `eq_twoAminusBB`: **`2A - B · B` is the only element of `ℤ[A]` with those characters and that
  augmentation.**  This is the sense in which the coefficient side is pinned down: anything with the
  augmentation `s ^ 2 + 1` and the character values `-ψ(B) ^ 2` *is* `2A - B · B`.

The second half instantiates the line.  `lineB p m K` is the set of `F_s^*`-classes of trace-zero
units of `K = F_{s^3}`, `s = p ^ m` --- the line `B` of `PG(2,s) = K^* / F_s^*` --- and
`card_lineB` reads its `s + 1` points off the orbit count of `Trace.lean`, `card_quotient` the
`s ^ 2 + s + 1` points of the plane.  Hence the augmentation of the paper's element is `s ^ 2 + 1`.

Nothing here depends on the norm map: this is the group-ring side of the identity only.  The step that
is still missing is the analytic one, `ψ(ν(ℓ₁)) = -ψ(B) ^ 2` (Lemma 1.6 and Lemma 1.7 together), and
the transport of `ν(ℓ₁)` from `ℤ[E^* / F_s^*]` to `ℤ[K^* / F_s^*]`.
-/

namespace SingerNorm

open scoped Classical

section Abstract

variable {A : Type*} [CommGroup A] [Fintype A]

/-- **The coefficient function of `B · B`.**  In `ℤ[A]` the product of `B = ∑_{y ∈ B} [y]` with
itself is `∑_{y,z ∈ B} [y z]`; `prodCoeff B a` is the coefficient of `a`, i.e. the number of pairs
`(y, z) ∈ B × B` with `y z = a`. -/
noncomputable def prodCoeff (B : Finset A) (a : A) : ℤ :=
  (((B.product B).filter (fun p => p.1 * p.2 = a)).card : ℤ)

/-- **The coefficient function of `2 · [A] - B · B`.**  Here `A` is the whole group, so `[A]` is the
constant function `1` on `A`; the element `2 · [A] - B · B` of `ℤ[A]` is therefore the function
`a ↦ 2 - (B · B)(a)`.  This is the right-hand side of Theorem 1.1. -/
noncomputable def twoAminusBB (B : Finset A) : A → ℤ :=
  fun a => 2 - prodCoeff B a

omit [Fintype A] in
/-- The coefficient of `B · B` at `a`, as a complex number, is the sum over the pairs of the indicator
of `y z = a`. -/
theorem coe_prodCoeff (B : Finset A) (a : A) :
    ((prodCoeff B a : ℤ) : ℂ)
      = ∑ p ∈ B.product B, (if p.1 * p.2 = a then (1 : ℂ) else 0) := by
  classical
  unfold prodCoeff
  push_cast
  rw [Finset.card_filter]
  push_cast
  rfl

/-- **The augmentation of `B · B` is `|B| ^ 2`.** -/
theorem sum_prodCoeff (B : Finset A) : ∑ a, prodCoeff B a = (B.card : ℤ) * B.card := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := B.product B) (t := Finset.univ)
    (f := fun p : A × A => p.1 * p.2) (fun x _ => Finset.mem_univ _)
  have hcast : ((B.product B).card : ℤ) = ∑ a, prodCoeff B a := by
    rw [h]
    push_cast
    rfl
  have hcard : ((B.product B).card : ℤ) = (B.card : ℤ) * B.card := by
    have hp : (B.product B).card = B.card * B.card := by
      simp [Finset.card_product]
    rw [hp]
    push_cast
    ring
  rw [← hcast, hcard]

/-- **The character sum of `B · B` is the square of the character sum of `B`.**  No hypothesis on
`ψ` is needed: it holds for every character, the trivial one included. -/
theorem char_prodCoeff (B : Finset A) (ψ : MulChar A ℂ) :
    ∑ a, (prodCoeff B a : ℂ) * ψ a = (∑ y ∈ B, ψ y) ^ 2 := by
  classical
  have hcollapse : ∀ p : A × A,
      (∑ a, (if p.1 * p.2 = a then (1 : ℂ) else 0) * ψ a) = ψ (p.1 * p.2) := by
    intro p
    have hterm : ∀ a : A, (if p.1 * p.2 = a then (1 : ℂ) else 0) * ψ a
        = if p.1 * p.2 = a then ψ a else 0 := by
      intro a
      split_ifs with h
      · exact one_mul _
      · exact zero_mul _
    rw [Finset.sum_congr rfl (fun a _ => hterm a), Finset.sum_ite_eq]
    simp
  calc ∑ a, (prodCoeff B a : ℂ) * ψ a
      = ∑ a, (∑ p ∈ B.product B, (if p.1 * p.2 = a then (1 : ℂ) else 0)) * ψ a :=
        Finset.sum_congr rfl (fun a _ => by rw [coe_prodCoeff])
    _ = ∑ a, ∑ p ∈ B.product B, (if p.1 * p.2 = a then (1 : ℂ) else 0) * ψ a := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.sum_mul]
    _ = ∑ p ∈ B.product B, ∑ a, (if p.1 * p.2 = a then (1 : ℂ) else 0) * ψ a :=
        Finset.sum_comm
    _ = ∑ p ∈ B.product B, ψ (p.1 * p.2) :=
        Finset.sum_congr rfl (fun p _ => hcollapse p)
    _ = ∑ y ∈ B, ∑ z ∈ B, ψ (y * z) := Finset.sum_product ..
    _ = (∑ y ∈ B, ψ y) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun z _ => map_mul ψ y z)

/-- **The augmentation of `2 · [A] - B · B`.** -/
theorem sum_twoAminusBB (B : Finset A) :
    ∑ a, twoAminusBB B a = 2 * Nat.card A - (B.card : ℤ) * B.card := by
  classical
  simp only [twoAminusBB]
  rw [Finset.sum_sub_distrib, sum_prodCoeff, Finset.sum_const, nsmul_eq_mul,
    Nat.card_eq_fintype_card, Finset.card_univ]
  ring

/-- **The character sums of `2 · [A] - B · B`.**  At a nontrivial character the whole group
contributes nothing --- `[A]` pairs with `ψ` to `0` --- and what is left is `- ψ(B) ^ 2`.  This is
the value the paper computes as `-ψ(B) ^ 2 = ψ(2A - B · B)`. -/
theorem char_twoAminusBB (B : Finset A) (ψ : MulChar A ℂ) (hψ : ψ ≠ 1) :
    ∑ a, (twoAminusBB B a : ℂ) * ψ a = - (∑ y ∈ B, ψ y) ^ 2 := by
  classical
  have hterm : ∀ a : A, (twoAminusBB B a : ℂ) * ψ a
      = 2 * ψ a - (prodCoeff B a : ℂ) * ψ a := by
    intro a
    unfold twoAminusBB
    push_cast
    ring
  calc ∑ a, (twoAminusBB B a : ℂ) * ψ a
      = ∑ a, (2 * ψ a - (prodCoeff B a : ℂ) * ψ a) :=
        Finset.sum_congr rfl (fun a _ => hterm a)
    _ = 2 * (∑ a, ψ a) - ∑ a, (prodCoeff B a : ℂ) * ψ a := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = 2 * 0 - (∑ y ∈ B, ψ y) ^ 2 := by
        rw [char_prodCoeff B ψ, MulChar.sum_eq_zero_of_ne_one hψ]
    _ = - (∑ y ∈ B, ψ y) ^ 2 := by ring

/-- **`2A - B · B` is the only element of `ℤ[A]` with the paper's characters and augmentation.**
Any integer-valued function on `A` with augmentation `2|A| - |B| ^ 2` and character values
`-ψ(B) ^ 2` at every nontrivial character is `2A - B · B`.  Composed with `char_sum_normImage` this
is the last step of the proof of Theorem 1.1: all that is left on the other side is the identity
`ψ(ν(ℓ₁)) = -ψ(B) ^ 2`. -/
theorem eq_twoAminusBB (B : Finset A) (f : A → ℤ)
    (h1 : ∑ a, f a = 2 * Nat.card A - (B.card : ℤ) * B.card)
    (h : ∀ ψ : MulChar A ℂ, ψ ≠ 1 → ∑ a, (f a : ℂ) * ψ a = - (∑ y ∈ B, ψ y) ^ 2) :
    f = twoAminusBB B := by
  refine eq_of_fourier_eq_int f (twoAminusBB B) (fun ψ hψ => ?_) ?_
  · rw [h ψ hψ, char_twoAminusBB B ψ hψ]
  · rw [h1, sum_twoAminusBB]

end Abstract

section Line

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {p m : ℕ} [Fact p.Prime] [CharP K p]

/-- **The line `B` of `PG(2,s)`, `s = p ^ m`, in the Singer representation `K^* / F_s^*`**: the
classes of the trace-zero units of `K = F_{s^3}`.  Here `K^* / F_s^*` is `Kˣ ⧸ unitsPow p m`, the
fixed points of `x ↦ x ^ s` being `F_s^*`, and `tr3 p m y = y + y ^ s + y ^ (s ^ 2)` is the trace
`K → F_s`. -/
noncomputable def lineB (p m : ℕ) (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Fact p.Prime] [CharP K p] : Finset (Kˣ ⧸ unitsPow (E := K) p m) :=
  Finset.univ.image (fun q : MulAction.orbitRel.Quotient ↥(unitsPow (E := K) p m)
      (TraceZeroUnits p m K) =>
    ((QuotientGroup.mk' (unitsPow (E := K) p m)) ((Quotient.out q : TraceZeroUnits p m K) : Kˣ)))

omit [DecidableEq K] in
/-- Two trace-zero units with the same class are in the same `F_s^*`-orbit.  This is what makes the
orbit quotient of `Trace.lean` the same thing as the set of classes. -/
theorem orbit_eq_of_mk_eq {u v : TraceZeroUnits p m K}
    (h : (QuotientGroup.mk' (unitsPow (E := K) p m)) u.1
      = (QuotientGroup.mk' (unitsPow (E := K) p m)) v.1) :
    MulAction.orbitRel ↥(unitsPow (E := K) p m) (TraceZeroUnits p m K) u v := by
  classical
  have hmem : (u.1 : Kˣ) * (v.1 : Kˣ)⁻¹ ∈ unitsPow (E := K) p m := by
    have hker : (u.1 : Kˣ) * (v.1 : Kˣ)⁻¹
        ∈ MonoidHom.ker (QuotientGroup.mk' (unitsPow (E := K) p m)) := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h]
      exact mul_inv_cancel _
    rwa [QuotientGroup.ker_mk'] at hker
  refine ⟨⟨(u.1 : Kˣ) * (v.1 : Kˣ)⁻¹, hmem⟩, ?_⟩
  apply Subtype.ext
  show ((u.1 : Kˣ) * (v.1 : Kˣ)⁻¹) * (v.1 : Kˣ) = (u.1 : Kˣ)
  rw [mul_assoc, inv_mul_cancel, mul_one]

/-- **The line has `s + 1` points.**  At `K = F_{s^3}` the trace-zero units fall into `s + 1`
`F_s^*`-orbits (`card_traceZero_orbits`), and the classes of the orbits are exactly the points of
`B`. -/
theorem card_lineB (hcard : Nat.card K = p ^ (3 * m)) :
    (lineB p m K).card = p ^ m + 1 := by
  classical
  have hinj : Function.Injective
      (fun q : MulAction.orbitRel.Quotient ↥(unitsPow (E := K) p m) (TraceZeroUnits p m K) =>
        (QuotientGroup.mk' (unitsPow (E := K) p m)) ((Quotient.out q : TraceZeroUnits p m K) : Kˣ)) := by
    intro q₁ q₂ hq
    have hrel := orbit_eq_of_mk_eq (p := p) (m := m) (K := K) hq
    have hthis : (⟦Quotient.out q₁⟧ : MulAction.orbitRel.Quotient ↥(unitsPow (E := K) p m)
        (TraceZeroUnits p m K)) = ⟦Quotient.out q₂⟧ := Quotient.sound hrel
    exact (Quotient.out_eq q₁).symm.trans (hthis.trans (Quotient.out_eq q₂))
  have hcard' : Nat.card (MulAction.orbitRel.Quotient ↥(unitsPow (E := K) p m)
      (TraceZeroUnits p m K)) = p ^ m + 1 := card_traceZero_orbits hcard
  rw [lineB, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    ← Nat.card_eq_fintype_card]
  exact hcard'

/-- **`PG(2,s)` has `s ^ 2 + s + 1` points.**  The quotient `K^* / F_s^*` of the group of order
`s ^ 3 - 1` by the subgroup of order `s - 1`. -/
theorem card_quotient (hcard : Nat.card K = p ^ (3 * m)) :
    Nat.card (Kˣ ⧸ unitsPow (E := K) p m) = (p ^ m) ^ 2 + p ^ m + 1 := by
  classical
  have hcardu : Nat.card Kˣ = (p ^ m) ^ 3 - 1 := by
    rw [Nat.card_units, hcard]
    congr 1
    rw [show 3 * m = m * 3 by ring, pow_mul]
  have hunits : Nat.card ↥(unitsPow (E := K) p m) = p ^ m - 1 := card_unitsPow_cube hcard
  have hsplit := Subgroup.card_eq_card_quotient_mul_card_subgroup (unitsPow (E := K) p m)
  have hN : Nat.card (Kˣ ⧸ unitsPow (E := K) p m) * (p ^ m - 1)
      = ((p ^ m) ^ 2 + p ^ m + 1) * (p ^ m - 1) := by
    have hq : 1 ≤ p ^ m := Nat.one_le_pow m p (Fact.out : Nat.Prime p).pos
    have hkey : (p ^ m) ^ 3 - 1 = ((p ^ m) ^ 2 + p ^ m + 1) * (p ^ m - 1) := by
      have h1 : (p ^ m - 1) + 1 = p ^ m := Nat.sub_add_cancel hq
      have h2 : ((p ^ m) ^ 2 + p ^ m + 1) * (p ^ m - 1) + 1 = (p ^ m) ^ 3 := by
        nlinarith [h1]
      omega
    calc Nat.card (Kˣ ⧸ unitsPow (E := K) p m) * (p ^ m - 1)
        = Nat.card (Kˣ ⧸ unitsPow (E := K) p m) * Nat.card ↥(unitsPow (E := K) p m) := by
          rw [hunits]
      _ = Nat.card Kˣ := hsplit.symm
      _ = ((p ^ m) ^ 2 + p ^ m + 1) * (p ^ m - 1) := by rw [hcardu, hkey]
  have hpos : 0 < p ^ m - 1 := by
    have h2 : 2 ≤ p ^ m := two_le_pow (n := m) (p := p) (E := K) hcard
    omega
  exact Nat.eq_of_mul_eq_mul_right hpos hN

/-- **The augmentation of the paper's element is `s ^ 2 + 1`.**  `2|A| - |B| ^ 2` at
`|A| = s ^ 2 + s + 1` and `|B| = s + 1` is `s ^ 2 + 1`, the number of points of a line of
`PG(2,s^2)` --- the augmentation of `ν(ℓ₁)`, which also has `s ^ 2 + 1` points. -/
theorem sum_twoAminusBB_lineB (hcard : Nat.card K = p ^ (3 * m)) :
    ∑ a, twoAminusBB (lineB p m K) a = ((p ^ m) ^ 2 + 1 : ℤ) := by
  classical
  rw [sum_twoAminusBB, card_lineB hcard, card_quotient hcard]
  push_cast
  ring

end Line

section Augmentation

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]

/-- **The augmentation of the norm image is the number of points.**  Every point of `S` lies in
exactly one fibre of `ν̄`, so the coefficients of `ν(S)` sum to `|S|`.  At `S = ℓ₁` this is `s ^ 2 + 1`
--- the same number as the augmentation of `2A - B · B` computed in `sum_twoAminusBB_lineB` --- so
the paper's "both sides have augmentation `s ^ 2 + 1`" is a theorem at both ends. -/
theorem sum_normImage (s : ℕ) (S : Finset (Eˣ ⧸ Lunits (E := E) s)) :
    ∑ a, normImage (E := E) s S a = (S.card : ℤ) := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := S) (t := Finset.univ)
    (f := fun g => nuBar (E := E) s g) (fun x _ => by simp)
  have hcast : (S.card : ℤ) = ∑ a, normImage (E := E) s S a := by
    rw [h]
    push_cast
    rfl
  exact hcast.symm

end Augmentation

end SingerNorm
