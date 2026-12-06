import SingerNorm.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Algebra.Group.AddChar
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.Tactic

/-!
# The quadratic extension `F_{q^2} / F_q`

For Lemma 1.7 (Hasse–Davenport) in the case `m = 2` the base field is `K = F_{s^3}` and the top
field is `E = F_{s^6} = K^2`.  This file builds that model on top of the Frobenius: `q = p ^ n`,
`E` a finite field with `q ^ 2` elements and characteristic `p`, `Ksub` the subfield of fixed points
of `x ↦ x ^ q` (so `K = F_q`), `tr2 x = x + x ^ q` (the relative trace) and `norm2 x = x ^ (q + 1)`
(the relative norm).

The model avoids `Algebra ↥Ksub E` altogether: everything is done inside `E`, the subfield is a
`Subfield E`, and the trace and norm are explicit maps into it.
-/

namespace SingerNorm

open Finset

/-- The Frobenius `x ↦ x ^ (p ^ n)` is additive. -/
lemma add_pow_frob {p n : ℕ} {E : Type*} [CommSemiring E] [Fact p.Prime] [CharP E p] (x y : E) :
    (x + y) ^ (p ^ n) = x ^ (p ^ n) + y ^ (p ^ n) :=
  add_pow_char_pow x y p n

/-- `F_q` inside `E`, `q = p ^ n`: the fixed points of `x ↦ x ^ q`. -/
def Ksub (p n : ℕ) (E : Type*) [Field E] [Fact p.Prime] [CharP E p] : Subfield E where
  carrier := {x | x ^ (p ^ n) = x}
  add_mem' := by
    intro x y hx hy
    show (x + y) ^ (p ^ n) = x + y
    rw [add_pow_frob, hx, hy]
  zero_mem' := by
    show (0 : E) ^ (p ^ n) = 0
    exact zero_pow (pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero)
  neg_mem' := by
    intro x hx
    show (-x) ^ (p ^ n) = -x
    have hp : 0 < p := (Fact.out : Nat.Prime p).pos
    have hn : (-1 : E) ^ (p ^ n) = -1 := by
      rcases (Fact.out : Nat.Prime p).eq_two_or_odd with h2 | hmod
      · haveI : CharP E 2 := by rw [← h2]; infer_instance
        have hone : (-1 : E) = 1 := by
          have h2' : (1 : E) + 1 = 0 := by
            rw [← Nat.cast_one, ← Nat.cast_add, show (1 + 1 : ℕ) = 2 by norm_num,
              CharP.cast_eq_zero]
          linear_combination (norm := ring_nf) -h2'
        rw [hone, one_pow]
      · exact Odd.neg_one_pow (Nat.odd_iff.mpr hmod).pow
    calc (-x) ^ (p ^ n) = (-1 : E) ^ (p ^ n) * x ^ (p ^ n) := by
          rw [show -x = (-1 : E) * x by ring, mul_pow]
      _ = (-1) * x := by rw [hn, hx]
      _ = -x := by ring
  mul_mem' := by
    intro x y hx hy
    show (x * y) ^ (p ^ n) = x * y
    rw [mul_pow, hx, hy]
  one_mem' := by
    show (1 : E) ^ (p ^ n) = 1
    exact one_pow _
  inv_mem' := by
    intro x hx
    show x⁻¹ ^ (p ^ n) = x⁻¹
    rw [inv_pow]
    exact congrArg Inv.inv hx

section Model

variable {p n : ℕ} {E : Type*} [Field E] [Fintype E] [Fact p.Prime] [CharP E p]

lemma mem_Ksub {x : E} : x ∈ Ksub p n E ↔ x ^ (p ^ n) = x := Iff.rfl

/-- In `E = F_{q^2}`, every element satisfies `x ^ (q^2) = x`. -/
lemma pow_q_sq (hcard : Nat.card E = (p ^ n) ^ 2) (x : E) : x ^ ((p ^ n) ^ 2) = x := by
  have hE : Fintype.card E = (p ^ n) ^ 2 := by rw [← Nat.card_eq_fintype_card]; exact hcard
  have h := FiniteField.pow_card (K := E) x
  rwa [hE] at h

/-- The relative trace `E → F_q`. -/
def tr2 (p n : ℕ) (x : E) : E := x + x ^ (p ^ n)

/-- The relative norm `E → F_q`. -/
def norm2 (p n : ℕ) (x : E) : E := x ^ (p ^ n + 1)

lemma tr2_add (x y : E) : tr2 p n (x + y) = tr2 p n x + tr2 p n y := by
  simp only [tr2, add_pow_frob]
  ring

lemma tr2_mem (hcard : Nat.card E = (p ^ n) ^ 2) (x : E) : tr2 p n x ∈ Ksub p n E := by
  rw [mem_Ksub]
  simp only [tr2]
  rw [add_pow_frob, ← pow_mul]
  have hqq : (p ^ n) * (p ^ n) = (p ^ n) ^ 2 := by ring
  rw [hqq, pow_q_sq hcard]
  ring

lemma norm2_mem (hcard : Nat.card E = (p ^ n) ^ 2) (x : E) : norm2 p n x ∈ Ksub p n E := by
  rw [mem_Ksub]
  simp only [norm2]
  rw [← pow_mul]
  have hexp : (p ^ n + 1) * (p ^ n) = (p ^ n) ^ 2 + (p ^ n) := by ring
  rw [hexp, pow_add, pow_q_sq hcard, pow_succ]
  ring

end Model


section Count

variable {p n : ℕ} {E : Type*} [Field E] [Fintype E] [Fact p.Prime] [CharP E p]

/-- `2` is nonzero in a field of odd characteristic. -/
lemma two_ne_zero_of_odd (hp2 : p ≠ 2) : (2 : E) ≠ 0 := by
  intro h
  have hd : p ∣ 2 := (CharP.cast_eq_zero_iff E p 2).mp h
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h1
  · exact (Fact.out : Nat.Prime p).ne_one h1
  · exact hp2 h1

/-- **The count inside a field of odd characteristic**:
`#{y : y(u − y) = v} = 1 + χ₂(u² − 4v)`.  The substitution `z = u − 2y` turns the count of `y`
into the count of square roots of `u² − 4v`. -/
theorem count_in_Ksub {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ} [Fact p.Prime]
    [CharP F p] (hp2 : p ≠ 2) (u v : F) :
    ((Finset.univ.filter (fun y : F => y * (u - y) = v)).card : ℤ)
      = quadraticChar F (u ^ 2 - 4 * v) + 1 := by
  classical
  have hF : ringChar F ≠ 2 := by rw [ringChar.eq F p]; exact hp2
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp h
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h1
    · exact (Fact.out : Nat.Prime p).ne_one h1
    · exact hp2 h1
  have hbij : (Finset.univ.filter (fun y : F => y * (u - y) = v)).card
      = (Finset.univ.filter (fun z : F => z ^ 2 = u ^ 2 - 4 * v)).card := by
    refine Finset.card_bij (fun y _ => u - 2 * y) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      linear_combination (-4 : ℤ) * hy
    · intro y1 _ y2 _ h
      have hh : 2 * y1 = 2 * y2 := by linear_combination -h
      exact mul_left_cancel₀ h2 hh
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨(u - z) / 2, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h4 : (4 : F) ≠ 0 := by
          rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
        have hsplit : u - (u - z) / 2 = (u + z) / 2 := by field_simp; ring
        rw [hsplit]
        have hprod : (u - z) / 2 * ((u + z) / 2) = (u ^ 2 - z ^ 2) / 4 := by
          field_simp; ring
        rw [hprod, hz]
        field_simp
        ring
      · show u - 2 * ((u - z) / 2) = z
        have hdouble : 2 * ((u - z) / 2) = u - z := by field_simp
        rw [hdouble]
        ring
  rw [hbij, ← quadraticChar_card_sqrts (F := F) hF (u ^ 2 - 4 * v), Set.toFinset_setOf]

end Count


noncomputable instance instFintypeKsub (p n : ℕ) (E : Type*) [Field E] [Fintype E]
    [Fact p.Prime] [CharP E p] : Fintype ↥(Ksub p n E) :=
  Fintype.ofFinite ↥(Ksub p n E)

noncomputable instance instDecEqKsub (p n : ℕ) (E : Type*) [Field E] [Fintype E]
    [Fact p.Prime] [CharP E p] : DecidableEq ↥(Ksub p n E) := Classical.decEq _

/-- **The count inside `K = F_q`**: `#{y ∈ K : y(u − y) = v} = 1 + χ₂(u² − 4v)`. -/
theorem count_in_K {p n : ℕ} {E : Type*} [Field E] [Fintype E] [Fact p.Prime] [CharP E p]
    (hp2 : p ≠ 2) (u v : ↥(Ksub p n E)) :
    ((Finset.univ.filter (fun y : ↥(Ksub p n E) => y * (u - y) = v)).card : ℤ)
      = quadraticChar ↥(Ksub p n E) (u ^ 2 - 4 * v) + 1 :=
  count_in_Ksub hp2 u v

section Fibre

/-- In odd characteristic the Frobenius commutes with negation. -/
lemma frob_neg {p n : ℕ} {E : Type*} [Field E] [Fact p.Prime] (hp2 : p ≠ 2) (x : E) :
    (-x) ^ (p ^ n) = -(x ^ (p ^ n)) := by
  rcases (Fact.out : Nat.Prime p).eq_two_or_odd with h2 | hmod
  · exact absurd h2 hp2
  · have hneg : (-1 : E) ^ (p ^ n) = -1 :=
      Odd.neg_one_pow (Nat.odd_iff.mpr hmod).pow
    rw [show -x = (-1 : E) * x by ring, mul_pow, hneg, neg_mul, one_mul]

lemma odd_pow_of_ne_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ) : Odd (p ^ n) := by
  rcases (Fact.out : Nat.Prime p).eq_two_or_odd with h2 | hmod
  · exact absurd h2 hp2
  · exact (Nat.odd_iff.mpr hmod).pow

lemma half_sq_of_odd (q : ℕ) (h : Odd q) : q ^ 2 / 2 = (q + 1) / 2 * (q - 1) := by
  obtain ⟨k, rfl⟩ := h
  have h1 : (2 * k + 1 - 1) = 2 * k := by omega
  have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, Nat.mul_div_right _ (by norm_num)]
  have h3 : (2 * k + 1) ^ 2 / 2 = 2 * k * k + 2 * k := by
    refine Nat.div_eq_of_lt_le ?_ ?_ <;> nlinarith
  rw [h1, h2, h3]
  ring

variable {p n : ℕ} {E : Type*} [Field E] [Fintype E] [Fact p.Prime] [CharP E p]

/-- Every element of `K = F_q` is a square in `E = F_{q^2}` (odd `q`). -/
lemma isSquare_of_mem_Ksub (hp2 : p ≠ 2) (hcard : Nat.card E = (p ^ n) ^ 2) {c : E}
    (hc : c ∈ Ksub p n E) : IsSquare c := by
  rcases eq_or_ne c 0 with h0 | h0
  · subst h0; exact ⟨0, by ring⟩
  · have hF : ringChar E ≠ 2 := by rw [ringChar.eq E p]; exact hp2
    rw [FiniteField.isSquare_iff hF h0]
    have hE : Fintype.card E = (p ^ n) ^ 2 := by rw [← Nat.card_eq_fintype_card]; exact hcard
    have hcp : c ^ (p ^ n) = c := mem_Ksub.mp hc
    have hq1 : 1 ≤ p ^ n := Nat.one_le_pow n p (Fact.out : Nat.Prime p).pos
    have hc1 : c ^ (p ^ n - 1) = 1 := by
      have hmul : c ^ (p ^ n - 1) * c = 1 * c := by
        rw [one_mul, ← pow_succ, Nat.sub_add_cancel hq1, hcp]
      exact mul_right_cancel₀ h0 hmul
    rw [hE, half_sq_of_odd _ (odd_pow_of_ne_two hp2 n), Nat.mul_comm, pow_mul, hc1, one_pow]

/-- **The `(Tr, N)` fibre count.** For `u, t ∈ K = F_q` and `E = F_{q^2}`, the number of `x ∈ E`
with `Tr x = u` and `N x = t` is `1 - χ₂(u² - 4t)`. -/
theorem card_fibre [DecidableEq E] (hp2 : p ≠ 2) (hcard : Nat.card E = (p ^ n) ^ 2) (u t : ↥(Ksub p n E)) :
    ((Finset.univ.filter (fun x : E => tr2 p n x = (u : E) ∧ norm2 p n x = (t : E))).card : ℤ)
      = 1 - quadraticChar ↥(Ksub p n E) (u ^ 2 - 4 * t) := by
  classical
  set Δ : ↥(Ksub p n E) := u ^ 2 - 4 * t with hΔ
  have hΔE : (Δ : E) = (u : E) ^ 2 - 4 * (t : E) := by
    rw [hΔ]; push_cast
    rw [show ((4 : ↥(Ksub p n E)) : E) = (4 : E) from rfl]
  have h2 : (2 : E) ≠ 0 := two_ne_zero_of_odd hp2
  have h4 : (4 : E) ≠ 0 := by
    rw [show (4 : E) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have h2q : (2 : E) ^ (p ^ n) = 2 := by
    have h : (2 : E) = 1 + 1 := by norm_num
    rw [h, add_pow_frob]
    norm_num
  have hu : (u : E) ^ (p ^ n) = (u : E) := mem_Ksub.mp u.2
  have ht : (t : E) ^ (p ^ n) = (t : E) := mem_Ksub.mp t.2
  -- Step 1: bijection with the set of `δ` with `δ² = u² - 4t` and `δ^q = -δ`
  have hbij : (Finset.univ.filter (fun x : E => tr2 p n x = (u : E) ∧ norm2 p n x = (t : E))).card
      = (Finset.univ.filter (fun δ : E => δ ^ 2 = (Δ : E) ∧ δ ^ (p ^ n) = -δ)).card := by
    refine Finset.card_bij (fun x _ => 2 * x - (u : E)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨htr, hnorm⟩ := hx
      have hxq : x ^ (p ^ n) = (u : E) - x := by
        have h : x + x ^ (p ^ n) = (u : E) := htr
        linear_combination h
      have hsq : x * x = (u : E) * x - (t : E) := by
        have h : x ^ (p ^ n + 1) = (t : E) := hnorm
        rw [pow_succ, hxq] at h
        linear_combination -h
      constructor
      · rw [hΔE]
        linear_combination 4 * hsq
      · calc (2 * x - (u : E)) ^ (p ^ n)
            = (2 : E) ^ (p ^ n) * x ^ (p ^ n) - (u : E) ^ (p ^ n) := by
              rw [sub_pow_char_pow, mul_pow]
          _ = 2 * x ^ (p ^ n) - (u : E) := by rw [h2q, hu]
          _ = -(2 * x - (u : E)) := by rw [hxq]; ring
    · intro x1 _ x2 _ h
      have h' : 2 * x1 = 2 * x2 := by linear_combination h
      exact mul_left_cancel₀ h2 h'
    · intro δ hδ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hδ
      obtain ⟨hsq, hfrob⟩ := hδ
      refine ⟨((u : E) + δ) / 2, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hq : (((u : E) + δ) / 2) ^ (p ^ n) = ((u : E) - δ) / 2 := by
          rw [div_pow, add_pow_frob, hu, hfrob, h2q]
          ring
        constructor
        · have h : (((u : E) + δ) / 2) + (((u : E) + δ) / 2) ^ (p ^ n) = (u : E) := by
            rw [hq]; field_simp; ring
          exact h
        · have h : (((u : E) + δ) / 2) ^ (p ^ n + 1) = (t : E) := by
            rw [pow_succ, hq]
            have h3 : ((u : E) - δ) / 2 * (((u : E) + δ) / 2) = ((u : E) ^ 2 - δ ^ 2) / 4 := by
              rw [div_mul_div_comm]; ring
            rw [h3, hsq, hΔE]
            rw [show (u : E) ^ 2 - ((u : E) ^ 2 - 4 * (t : E)) = 4 * (t : E) by ring,
              mul_div_cancel_left₀ _ h4]
          exact h
      · show 2 * (((u : E) + δ) / 2) - (u : E) = δ
        field_simp
        ring
  rw [hbij]
  rcases eq_or_ne (Δ : E) 0 with hΔE0 | hΔE0
  · -- Δ = 0: the δ-set is `{0}`
    have hΔ0 : Δ = 0 := by
      apply Subtype.coe_injective
      show (Δ : E) = ((0 : ↥(Ksub p n E)) : E)
      rw [hΔE0]
      simp
    have hsingle : (Finset.univ.filter (fun δ : E => δ ^ 2 = (Δ : E) ∧ δ ^ (p ^ n) = -δ)) = {0} := by
      ext δ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, -⟩
        rw [hΔE0] at h1
        rw [pow_two] at h1
        exact mul_self_eq_zero.mp h1
      · rintro rfl
        constructor
        · rw [hΔE0]; norm_num
        · rw [zero_pow (pow_ne_zero n (Fact.out : Nat.Prime p).ne_zero)]
          ring
    rw [hsingle, Finset.card_singleton, hΔ0, quadraticChar_zero]
    norm_num
  · have hΔ0 : Δ ≠ 0 := by
      intro h; exact hΔE0 (by rw [h]; simp)
    rcases quadraticChar_dichotomy (F := ↥(Ksub p n E)) hΔ0 with hχ1 | hχm1
    · -- Δ is a square in `K`: no `δ`
      obtain ⟨z, hz⟩ := (quadraticChar_one_iff_isSquare hΔ0).mp hχ1
      have hzE : (z : E) ^ 2 = (Δ : E) := by
        have h : ((z * z : ↥(Ksub p n E)) : E) = (Δ : E) := by rw [hz]
        push_cast at h
        simpa [pow_two] using h
      have hempty : (Finset.univ.filter (fun δ : E => δ ^ 2 = (Δ : E) ∧ δ ^ (p ^ n) = -δ)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro δ hδ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hδ
        obtain ⟨hsq, hfrob⟩ := hδ
        have hfac : (δ - (z : E)) * (δ + (z : E)) = 0 := by
          linear_combination hsq - hzE
        have hδK : δ ∈ Ksub p n E := by
          rcases mul_eq_zero.mp hfac with h | h
          · rw [sub_eq_zero] at h; rw [h]; exact z.2
          · rw [add_eq_zero_iff_eq_neg] at h; rw [h]; exact neg_mem z.2
        have h1 : δ ^ (p ^ n) = δ := mem_Ksub.mp hδK
        rw [hfrob] at h1
        have hzero : δ = 0 := by
          have h2δ : (2 : E) * δ = 0 := by linear_combination -h1
          exact (mul_eq_zero.mp h2δ).resolve_left h2
        have : (Δ : E) = 0 := by rw [← hsq, hzero]; ring
        exact hΔE0 this
      rw [hempty, Finset.card_empty, hχ1]
      norm_num
    · -- Δ is a nonsquare in `K`: exactly `r` and `-r`
      obtain ⟨r, hr⟩ := isSquare_of_mem_Ksub (n := n) (p := p) (E := E) hp2 hcard Δ.2
      have hrD : r ^ 2 = (Δ : E) := by rw [pow_two, hr]
      have hrK : r ∉ Ksub p n E := by
        intro hrk
        have hsq : IsSquare (Δ : ↥(Ksub p n E)) := by
          refine ⟨⟨r, hrk⟩, ?_⟩
          apply Subtype.coe_injective
          push_cast
          simpa [pow_two] using hrD.symm
        have h1 : quadraticChar ↥(Ksub p n E) Δ = 1 :=
          (quadraticChar_one_iff_isSquare hΔ0).mpr hsq
        rw [h1] at hχm1
        norm_num at hχm1
      have hr0 : r ≠ 0 := by
        rintro rfl
        exact hΔE0 (by rw [← hrD]; ring)
      have hrq : r ^ (p ^ n) = -r := by
        have hsq : (r ^ (p ^ n)) ^ 2 = r ^ 2 := by
          have step1 : (r ^ (p ^ n)) ^ 2 = (r ^ 2) ^ (p ^ n) := by
            rw [← pow_mul, ← pow_mul, Nat.mul_comm]
          rw [step1, hrD]
          exact mem_Ksub.mp Δ.2
        have hfac : (r ^ (p ^ n) - r) * (r ^ (p ^ n) + r) = 0 := by
          linear_combination hsq
        have hne : r ^ (p ^ n) ≠ r := fun h => hrK (mem_Ksub.mpr h)
        rcases mul_eq_zero.mp hfac with h | h
        · exact absurd (sub_eq_zero.mp h) hne
        · rw [add_eq_zero_iff_eq_neg] at h; exact h
      have hset : (Finset.univ.filter (fun δ : E => δ ^ 2 = (Δ : E) ∧ δ ^ (p ^ n) = -δ)) = {r, -r} := by
        ext δ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          have hfac : (δ - r) * (δ + r) = 0 := by linear_combination h1 - hrD
          rcases mul_eq_zero.mp hfac with h | h
          · left; linear_combination h
          · right; rw [add_eq_zero_iff_eq_neg] at h; exact h
        · rintro (rfl | rfl)
          · exact ⟨hrD, hrq⟩
          · constructor
            · simpa using hrD
            · rw [frob_neg hp2, hrq]
      have hne2 : r ≠ -r := by
        intro h
        apply hr0
        have h2r : (2 : E) * r = 0 := by linear_combination h
        exact (mul_eq_zero.mp h2r).resolve_left h2
      rw [hset, Finset.card_pair hne2, hχm1]
      norm_num

end Fibre

/-- `2 ^ (p ^ n) = 2` in characteristic `p`. -/
lemma two_pow_frob {p n : ℕ} {E : Type*} [Field E] [Fact p.Prime] [CharP E p] :
    (2 : E) ^ (p ^ n) = 2 := by
  have h : (2 : E) = 1 + 1 := by norm_num
  rw [h, add_pow_frob]
  norm_num

section Assembly

variable {p n : ℕ} {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Fact p.Prime] [CharP E p]

/-- The relative norm, as a map into `K`. -/
def normToK (hcard : Nat.card E = (p ^ n) ^ 2) (x : E) : ↥(Ksub p n E) :=
  ⟨norm2 p n x, norm2_mem hcard x⟩

/-- The relative trace, as a map into `K`. -/
def trToK (hcard : Nat.card E = (p ^ n) ^ 2) (x : E) : ↥(Ksub p n E) :=
  ⟨tr2 p n x, tr2_mem hcard x⟩

/-- **Level-set identity**: a sum of a weight composed with `g` is the sum, over the values of `g`,
of the weight times the size of the fibre. -/
lemma sum_comp_eq_sum_card_mul {α β : Type*} [Fintype β] [DecidableEq β]
    (s : Finset α) (g : α → β) (w : β → ℂ) :
    Finset.sum s (fun a => w (g a))
      = ∑ b : β, ((s.filter (fun a => g a = b)).card : ℂ) * w b := by
  classical
  rw [← Finset.sum_fiberwise s g (fun a => w (g a))]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hconst : ∀ a ∈ s.filter (fun a => g a = b), w (g a) = w b :=
    fun a ha => by rw [(Finset.mem_filter.mp ha).2]
  calc (s.filter (fun a => g a = b)).sum (fun a => w (g a))
      = (s.filter (fun a => g a = b)).sum (fun _ => w b) :=
        Finset.sum_congr rfl hconst
    _ = ((s.filter (fun a => g a = b)).card : ℂ) * w b := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- The trace hits every element of `K`: `x = u/2` does. -/
lemma tr2_surj {p n : ℕ} {E : Type*} [Field E] [Fintype E] [Fact p.Prime] [CharP E p]
    (hp2 : p ≠ 2) (u : ↥(Ksub p n E)) :
    ∃ x : E, tr2 p n x = (u : E) := by
  refine ⟨(u : E) / 2, ?_⟩
  have h2 : (2 : E) ≠ 0 := two_ne_zero_of_odd hp2
  have hu : (u : E) ^ (p ^ n) = (u : E) := mem_Ksub.mp u.2
  have hhalf : ((u : E) / 2) ^ (p ^ n) = (u : E) / 2 := by
    rw [div_pow, hu, two_pow_frob]
  simp only [tr2, hhalf]
  field_simp
  ring

end Assembly

section Main

variable {p n : ℕ} {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Fact p.Prime] [CharP E p]

/-- **Hasse--Davenport for `m = 2`**, Lemma 1.7 of the paper in the case it is used:
for a nontrivial multiplicative character `χ` of `K = F_q` and any additive character `ψ` of `K`,
`g_E(χ ∘ N, ψ ∘ Tr) = -(g_K(χ, ψ))²`, where `E = F_{q²}`. -/
theorem hasse_davenport_two (hp2 : p ≠ 2) (hcard : Nat.card E = (p ^ n) ^ 2)
    (χ : MulChar ↥(Ksub p n E) ℂ) (hχ : χ ≠ 1) (ψ : AddChar ↥(Ksub p n E) ℂ) :
    (∑ x : E, χ (normToK hcard x) * ψ (trToK hcard x))
      = - (∑ y : ↥(Ksub p n E), χ y * ψ y) ^ 2 := by
  classical
  -- the fibre of the trace over `u`
  set Fib : ↥(Ksub p n E) → Finset E :=
    fun u => (Finset.univ : Finset E).filter (fun x => trToK hcard x = u) with hFib
  -- Step 1: decompose the sum over `E` by the trace
  have hsplit : (∑ x : E, χ (normToK hcard x) * ψ (trToK hcard x))
      = ∑ u : ↥(Ksub p n E), ψ u * (Fib u).sum (fun x => χ (normToK hcard x)) := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset E) (trToK hcard)
      (fun x => χ (normToK hcard x) * ψ (trToK hcard x))]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hconst : ∀ x ∈ Fib u, χ (normToK hcard x) * ψ (trToK hcard x)
        = χ (normToK hcard x) * ψ u := by
      intro x hx
      rw [hFib] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [hx]
    calc (Fib u).sum (fun x => χ (normToK hcard x) * ψ (trToK hcard x))
        = (Fib u).sum (fun x => χ (normToK hcard x) * ψ u) := Finset.sum_congr rfl hconst
      _ = (Fib u).sum (fun x => χ (normToK hcard x)) * ψ u := by rw [Finset.sum_mul]
      _ = ψ u * (Fib u).sum (fun x => χ (normToK hcard x)) := by ring
  -- Step 2: the inner sum over a trace fibre, by level sets of the norm
  have hcardEq : ∀ (u t : ↥(Ksub p n E)),
      ((Fib u).filter (fun x => normToK hcard x = t)).card
        = ((Finset.univ : Finset E).filter
            (fun x => tr2 p n x = (u : E) ∧ norm2 p n x = (t : E))).card := by
    intro u t
    rw [hFib]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, trToK, normToK, Subtype.ext_iff]
  have hinnerE : ∀ u : ↥(Ksub p n E),
      (Fib u).sum (fun x => χ (normToK hcard x))
        = - ∑ t : ↥(Ksub p n E),
            ((quadraticChar ↥(Ksub p n E) (u ^ 2 - 4 * t) : ℤ) : ℂ) * χ t := by
    intro u
    rw [sum_comp_eq_sum_card_mul (Fib u) (normToK hcard) χ]
    have hc : ∀ t : ↥(Ksub p n E),
        (((Fib u).filter (fun x => normToK hcard x = t)).card : ℂ)
          = 1 - ((quadraticChar ↥(Ksub p n E) (u ^ 2 - 4 * t) : ℤ) : ℂ) := by
      intro t
      rw [hcardEq u t]
      have h := congrArg (fun z : ℤ => (z : ℂ))
        (card_fibre (p := p) (n := n) (E := E) hp2 hcard u t)
      push_cast at h
      exact h
    have hexp : ∀ t : ↥(Ksub p n E),
        (1 - ((quadraticChar ↥(Ksub p n E) (u ^ 2 - 4 * t) : ℤ) : ℂ)) * χ t
          = χ t - ((quadraticChar ↥(Ksub p n E) (u ^ 2 - 4 * t) : ℤ) : ℂ) * χ t := by
      intro t; ring
    calc (∑ t : ↥(Ksub p n E), (((Fib u).filter (fun x => normToK hcard x = t)).card : ℂ) * χ t)
        = ∑ t : ↥(Ksub p n E),
            (1 - ((quadraticChar ↥(Ksub p n E) (u ^ 2 - 4 * t) : ℤ) : ℂ)) * χ t :=
          Finset.sum_congr rfl (fun t _ => by rw [hc t])
      _ = ∑ t : ↥(Ksub p n E),
            (χ t - ((quadraticChar ↥(Ksub p n E) (u ^ 2 - 4 * t) : ℤ) : ℂ) * χ t) :=
          Finset.sum_congr rfl (fun t _ => hexp t)
      _ = (∑ t : ↥(Ksub p n E), χ t) - ∑ t : ↥(Ksub p n E),
            ((quadraticChar ↥(Ksub p n E) (u ^ 2 - 4 * t) : ℤ) : ℂ) * χ t :=
          (by rw [Finset.sum_sub_distrib])
      _ = - ∑ t : ↥(Ksub p n E),
            ((quadraticChar ↥(Ksub p n E) (u ^ 2 - 4 * t) : ℤ) : ℂ) * χ t := by
          rw [MulChar.sum_eq_zero_of_ne_one hχ, zero_sub]
  -- Step 3: the inner sum for `g_K²`
  have hinnerK : ∀ u : ↥(Ksub p n E), (∑ x : ↥(Ksub p n E), χ x * χ (u - x))
      = ∑ t : ↥(Ksub p n E),
          ((quadraticChar ↥(Ksub p n E) (u ^ 2 - 4 * t) : ℤ) : ℂ) * χ t := by
    intro u
    have hmul : ∀ x : ↥(Ksub p n E), χ x * χ (u - x) = χ (x * (u - x)) := by
      intro x; rw [map_mul]
    rw [Finset.sum_congr rfl (fun x _ => hmul x)]
    rw [sum_comp_eq_sum_card_mul (Finset.univ : Finset ↥(Ksub p n E))
      (fun x : ↥(Ksub p n E) => x * (u - x)) χ]
    have hc : ∀ t : ↥(Ksub p n E),
        (((Finset.univ : Finset ↥(Ksub p n E)).filter (fun x => x * (u - x) = t)).card : ℂ)
          = 1 + ((quadraticChar ↥(Ksub p n E) (u ^ 2 - 4 * t) : ℤ) : ℂ) := by
      intro t
      have h := congrArg (fun z : ℤ => (z : ℂ))
        (count_in_K (p := p) (n := n) (E := E) hp2 u t)
      push_cast at h
      rw [h, add_comm]
    have hexp : ∀ t : ↥(Ksub p n E),
        (1 + ((quadraticChar ↥(Ksub p n E) (u ^ 2 - 4 * t) : ℤ) : ℂ)) * χ t
          = χ t + ((quadraticChar ↥(Ksub p n E) (u ^ 2 - 4 * t) : ℤ) : ℂ) * χ t := by
      intro t; ring
    calc (∑ t : ↥(Ksub p n E),
          (((Finset.univ : Finset ↥(Ksub p n E)).filter (fun x => x * (u - x) = t)).card : ℂ) * χ t)
        = ∑ t : ↥(Ksub p n E),
            (1 + ((quadraticChar ↥(Ksub p n E) (u ^ 2 - 4 * t) : ℤ) : ℂ)) * χ t :=
          Finset.sum_congr rfl (fun t _ => by rw [hc t])
      _ = ∑ t : ↥(Ksub p n E),
            (χ t + ((quadraticChar ↥(Ksub p n E) (u ^ 2 - 4 * t) : ℤ) : ℂ) * χ t) :=
          Finset.sum_congr rfl (fun t _ => hexp t)
      _ = (∑ t : ↥(Ksub p n E), χ t) + ∑ t : ↥(Ksub p n E),
            ((quadraticChar ↥(Ksub p n E) (u ^ 2 - 4 * t) : ℤ) : ℂ) * χ t :=
          (by rw [Finset.sum_add_distrib])
      _ = ∑ t : ↥(Ksub p n E),
            ((quadraticChar ↥(Ksub p n E) (u ^ 2 - 4 * t) : ℤ) : ℂ) * χ t := by
          rw [MulChar.sum_eq_zero_of_ne_one hχ, zero_add]
  -- Step 4: expand the square of the Gauss sum of `K`
  have hKsq : (∑ y : ↥(Ksub p n E), χ y * ψ y) ^ 2
      = ∑ u : ↥(Ksub p n E), ψ u * ∑ t : ↥(Ksub p n E),
          ((quadraticChar ↥(Ksub p n E) (u ^ 2 - 4 * t) : ℤ) : ℂ) * χ t := by
    rw [sq, Finset.sum_mul_sum]
    have hstep : ∀ x : ↥(Ksub p n E),
        (∑ y : ↥(Ksub p n E), (χ x * ψ x) * (χ y * ψ y))
          = ∑ u : ↥(Ksub p n E), χ x * χ (u - x) * ψ u := by
      intro x
      have hpoint : ∀ y : ↥(Ksub p n E),
          (χ x * ψ x) * (χ y * ψ y) = χ x * χ y * ψ (x + y) := by
        intro y
        have h1 : ψ (x + y) = ψ x * ψ y := AddChar.map_add_eq_mul ψ x y
        calc (χ x * ψ x) * (χ y * ψ y) = (χ x * χ y) * (ψ x * ψ y) := by ring
          _ = χ x * χ y * ψ (x + y) := by rw [h1]
      rw [Finset.sum_congr rfl (fun y _ => hpoint y)]
      refine Finset.sum_bij (fun y _ => x + y) ?_ ?_ ?_ ?_
      · intro y _; exact Finset.mem_univ _
      · intro y1 _ y2 _ h; exact add_left_cancel h
      · intro u _
        refine ⟨u - x, Finset.mem_univ _, ?_⟩
        show x + (u - x) = u
        ring
      · intro y _
        show χ x * χ y * ψ (x + y) = χ x * χ ((x + y) - x) * ψ (x + y)
        rw [add_sub_cancel_left]
    rw [Finset.sum_congr rfl (fun x _ => hstep x), Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_mul, hinnerK u, mul_comm]
  -- Step 5: assemble
  calc (∑ x : E, χ (normToK hcard x) * ψ (trToK hcard x))
      = ∑ u : ↥(Ksub p n E), ψ u * (Fib u).sum (fun x => χ (normToK hcard x)) := hsplit
    _ = ∑ u : ↥(Ksub p n E), ψ u * (- ∑ t : ↥(Ksub p n E),
          ((quadraticChar ↥(Ksub p n E) (u ^ 2 - 4 * t) : ℤ) : ℂ) * χ t) :=
        Finset.sum_congr rfl (fun u _ => by rw [hinnerE u])
    _ = - ∑ u : ↥(Ksub p n E), ψ u * ∑ t : ↥(Ksub p n E),
          ((quadraticChar ↥(Ksub p n E) (u ^ 2 - 4 * t) : ℤ) : ℂ) * χ t := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun u _ => by ring)
    _ = - (∑ y : ↥(Ksub p n E), χ y * ψ y) ^ 2 := by rw [hKsq]

end Main

end SingerNorm
