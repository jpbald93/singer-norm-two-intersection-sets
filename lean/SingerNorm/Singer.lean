import SingerNorm.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Group.AddChar
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.Tactic

/-!
# Singer's lemma: the sum of a multiplicative character over a trace-zero line

This file formalises Lemma 1.6 of the paper, in the general form the proof of Theorem 1.1 needs: `E` is
a field with `q ^ 3` elements and characteristic `p`, where `q = p ^ n`, and `Kadd` is the subfield
`F_q` of fixed points of `x ↦ x ^ q`, viewed as an additive subgroup.  The relative trace `E → Kadd`
is written out as the sum of the three Frobenius conjugates, `tr3 x = x + x ^ q + x ^ (q ^ 2)`.

`singer_sum` is Lemma 1.6 in the representative form: for a nontrivial multiplicative character `χ`
of `E` that is trivial on `Kadd \ {0}` and an additive character `ψ` that factors through the trace
and is nontrivial on `Kadd`,

`∑_{x : tr3 x = 0} χ x = ((q - 1) / q) * ∑_{x} χ x * ψ x`.

Dividing by `q - 1`, the number of representatives of each point of the line, gives the form used in
the proof of Theorem 1.1: the sum of `χ` over the line `ℓ₁ = {x ∈ E* / K* : tr3 x = 0}` is `g(χ)/q`.
The paper's own use takes `E = F_{s^6}`, `K = F_{s^2}` (so `n = 2e`); the theorem is stated for an
arbitrary prime power `q`, which is what the second application (`K = F_{s^3}` over `F_s`) needs.
-/

namespace SingerNorm

open Finset

variable {p n : ℕ} {E : Type*}

section Defs

variable [Field E] [Fintype E]

/-- The relative trace `F_{p^{6e}} → F_{p^{2e}}`, written as the sum of the three Frobenius
conjugates. -/
def tr3 (p n : ℕ) (x : E) : E := x + x ^ (p ^ n) + x ^ (p ^ (2 * n))

/-- The subfield `F_{p^{2e}}` of `E`: the fixed points of `x ↦ x ^ (p ^ (2e))`. -/
def Kset (p n : ℕ) (E : Type*) [Field E] : Set E := {x | x ^ (p ^ n) = x}

lemma mem_Kset {p n : ℕ} {x : E} : x ∈ Kset p n E ↔ x ^ (p ^ n) = x := Iff.rfl

end Defs

section Field

variable [Field E] [Fintype E] [Fact p.Prime] [CharP E p]

/-- The Frobenius `x ↦ x ^ (p ^ (2e))` is additive. -/
lemma add_pow_q (x y : E) :
    (x + y) ^ (p ^ n) = x ^ (p ^ n) + y ^ (p ^ n) :=
  add_pow_char_pow x y p n

/-- The Frobenius `x ↦ x ^ (p ^ (4e))` is additive. -/
lemma add_pow_q2 (x y : E) :
    (x + y) ^ (p ^ (2 * n)) = x ^ (p ^ (2 * n)) + y ^ (p ^ (2 * n)) :=
  add_pow_char_pow x y p (2 * n)

lemma tr3_add (x y : E) : tr3 p n (x + y) = tr3 p n x + tr3 p n y := by
  simp only [tr3, add_pow_q, add_pow_q2]
  ring

lemma tr3_zero : tr3 p n (0 : E) = 0 := by
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  simp only [tr3]
  rw [zero_pow (pow_ne_zero _ hp.ne'), zero_pow (pow_ne_zero _ hp.ne')]
  ring

lemma zero_mem_Kset : (0 : E) ∈ Kset p n E := by
  simp only [Kset, Set.mem_setOf_eq]
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  rw [zero_pow (pow_ne_zero _ hp.ne')]

lemma one_mem_Kset : (1 : E) ∈ Kset p n E := by
  rw [mem_Kset, one_pow]

lemma add_mem_Kset {x y : E} (hx : x ∈ Kset p n E) (hy : y ∈ Kset p n E) :
    x + y ∈ Kset p n E := by
  rw [mem_Kset] at hx hy ⊢
  rw [add_pow_q, hx, hy]

lemma mul_mem_Kset {x y : E} (hx : x ∈ Kset p n E) (hy : y ∈ Kset p n E) :
    x * y ∈ Kset p n E := by
  rw [mem_Kset] at hx hy ⊢
  rw [mul_pow, hx, hy]

lemma inv_mem_Kset {x : E} (hx : x ∈ Kset p n E) : x⁻¹ ∈ Kset p n E := by
  rw [mem_Kset] at hx ⊢
  rw [inv_pow, hx]

lemma neg_mem_Kset {x : E} (hx : x ∈ Kset p n E) : -x ∈ Kset p n E := by
  rw [mem_Kset] at hx ⊢
  have hn : (-1 : E) ^ (p ^ n) = -1 := by
    rcases (Fact.out : Nat.Prime p).eq_two_or_odd with h2 | hmod
    · haveI : CharP E 2 := by rw [← h2]; infer_instance
      have hone : (-1 : E) = 1 := by
        have h2' : (1 : E) + 1 = 0 := by
          rw [← Nat.cast_one, ← Nat.cast_add, show (1 + 1 : ℕ) = 2 by norm_num,
            CharP.cast_eq_zero]
        linear_combination (norm := ring_nf) -h2'
      rw [hone, one_pow]
    · have hpodd : Odd p := Nat.odd_iff.mpr hmod
      exact Odd.neg_one_pow (hpodd.pow)
  calc (-x) ^ (p ^ n) = (-1 : E) ^ (p ^ n) * x ^ (p ^ n) := by
        rw [show -x = (-1 : E) * x by ring, mul_pow]
    _ = (-1) * x := by rw [hn, hx]
    _ = -x := by ring

/-- The subfield `F_{p^{2e}}` as an additive subgroup of `E`. -/
def Kadd : AddSubgroup E where
  carrier := Kset p n E
  zero_mem' := zero_mem_Kset
  add_mem' := add_mem_Kset
  neg_mem' := neg_mem_Kset

lemma mem_Kadd {x : E} : x ∈ Kadd (p := p) (n := n) (E := E) ↔ x ∈ Kset p n E := Iff.rfl

/-- `tr3` lands in the subfield, when `E` has `p ^ (6e)` elements. -/
lemma tr3_mem_Kset (hcard : Nat.card E = p ^ (3 * n)) (x : E) :
    tr3 p n x ∈ Kset p n E := by
  rw [mem_Kset]
  have hE : Fintype.card E = p ^ (3 * n) := by rw [← Nat.card_eq_fintype_card]; exact hcard
  have hx6 : x ^ (p ^ (3 * n)) = x := by
    have h := FiniteField.pow_card (K := E) x
    rwa [hE] at h
  have hq4 : (p ^ n) ^ 2 = p ^ (2 * n) := by rw [← pow_mul]; congr 1; ring
  have hexp : p ^ (2 * n) * p ^ n = p ^ (3 * n) := by
    rw [← pow_add]; congr 1; ring
  simp only [tr3]
  rw [add_pow_q, add_pow_q, ← pow_mul, ← pow_mul, hexp, hx6]
  ring

/-- `tr3` is `Kset`-linear: `tr3 (c * x) = c * tr3 x` for `c ∈ Kset`. -/
lemma tr3_mul {c : E} (hc : c ∈ Kset p n E) (x : E) :
    tr3 p n (c * x) = c * tr3 p n x := by
  have hc1 : c ^ (p ^ n) = c := hc
  have hc2 : c ^ (p ^ (2 * n)) = c := by
    have h4 : p ^ (2 * n) = p ^ n * p ^ n := by rw [← pow_add]; congr 1; ring
    rw [h4, pow_mul, hc1, hc1]
  simp only [tr3, mul_pow, hc1, hc2]
  ring

/-- The relative trace, read as a map into the additive group `Kadd` of its image. -/
def tr3K (hcard : Nat.card E = p ^ (3 * n)) (x : E) :
    ↥(Kadd (p := p) (n := n) (E := E)) :=
  ⟨tr3 p n x, tr3_mem_Kset hcard x⟩

@[simp] lemma tr3K_apply (hcard : Nat.card E = p ^ (3 * n)) (x : E) :
    (tr3K (p := p) (n := n) hcard x : E) = tr3 p n x := rfl

/-- **`ψ` factors through the relative trace**: it is a character of the subfield `F_{p^n}`
composed with `tr3`.  This is the hypothesis Singer's lemma needs; it is *not* the (stronger and
generally unsatisfiable) equation `ψ (tr3 x) = ψ x`. -/
def FactorsThroughTrace (hcard : Nat.card E = p ^ (3 * n)) (ψ : AddChar E ℂ) : Prop :=
  ∃ ψK : AddChar ↥(Kadd (p := p) (n := n) (E := E)) ℂ,
    ψK ≠ 0 ∧ ∀ x : E, ψ x = ψK (tr3K (p := p) (n := n) hcard x)

end Field

section Card

variable [Field E] [Fintype E] [Fact p.Prime] [CharP E p]

/-- **The size of the subfield**: `|F_{p^n}| = p^n` when `|E| = (p^n)^3`. -/
theorem card_Kset (hcard : Nat.card E = p ^ (3 * n)) :
    Nat.card (Kset p n E) = p ^ n := by
  classical
  have hppos : 0 < p := (Fact.out : Nat.Prime p).pos
  have hp1 : 1 ≤ p ^ n := Nat.one_le_pow n p hppos
  have heq : Nat.card (Kset p n E) = Nat.card (Option ↥(unitsPow (E := E) p n)) := by
    refine Nat.card_congr ?_
    refine
      { toFun := fun x =>
          if h : (x : E) = 0 then none
          else some ⟨Units.mk0 x.1 h, ?_⟩
        invFun := fun o =>
          match o with
          | none => ⟨0, by exact zero_mem_Kset⟩
          | some u => ⟨(u.1 : E), ?_⟩
        left_inv := ?_
        right_inv := ?_ }
    · rw [mem_unitsPow, Units.val_mk0]
      exact x.2
    · rw [mem_Kset]
      exact mem_unitsPow.mp u.2
    · intro x
      apply Subtype.ext
      dsimp only
      split_ifs with h
      · show (0 : E) = (x : E)
        exact h.symm
      · rfl
    · intro o
      cases o with
      | none => simp
      | some u =>
        have hne : (u.1 : E) ≠ 0 := Units.ne_zero u.1
        simp only [dif_neg hne]
        congr 1
        exact Subtype.ext (Units.ext rfl)
  rw [heq]
  have hopt : Nat.card (Option ↥(unitsPow (E := E) p n))
      = Nat.card ↥(unitsPow (E := E) p n) + 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]
  rw [hopt]
  have hcount : Nat.card ↥(unitsPow (E := E) p n) = p ^ n - 1 := by
    have key : ∀ x : Eˣ, x ∈ unitsPow (E := E) p n ↔ x ^ (p ^ n - 1) = 1 := by
      intro x
      rw [mem_unitsPow]
      constructor
      · intro h
        have hx : (x : E) ^ (p ^ n) = (x : E) := h
        have h1 : (x : E) ^ (p ^ n - 1) * (x : E) = 1 * (x : E) := by
          rw [pow_sub_one_mul (pow_ne_zero n (Fact.out : Nat.Prime p).ne_zero), hx, one_mul]
        exact Units.ext (mul_right_cancel₀ (Units.ne_zero x) h1)
      · intro h
        have hc : ((x ^ (p ^ n - 1) : Eˣ) : E) = 1 := by rw [h]; rfl
        rw [Units.val_pow_eq_pow_val] at hc
        show (x : E) ^ (p ^ n) = (x : E)
        rw [← pow_sub_one_mul (pow_ne_zero n (Fact.out : Nat.Prime p).ne_zero), hc, one_mul]
    have hsub : Nat.card ↥(unitsPow (E := E) p n)
        = (Finset.univ.filter (fun x : Eˣ => x ^ (p ^ n - 1) = 1)).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      exact Finset.filter_congr (fun x _ => key x)
    rw [hsub, card_pow_eq_one_eq_gcd]
    have hcardE : Fintype.card E = (p ^ n) ^ 3 := by
      rw [← Nat.card_eq_fintype_card, hcard, ← pow_mul]
      congr 1
      ring
    rw [Fintype.card_units, hcardE]
    exact Nat.gcd_eq_left (by
      have h := Nat.pow_sub_one_dvd_pow_sub_one (m := 1) (k := 3) (p ^ n) (by norm_num)
      simpa [pow_one, ← pow_mul, Nat.mul_comm] using h)
  omega

end Card

section Main

variable [Field E] [Fintype E] [DecidableEq E] [Fact p.Prime] [CharP E p]

/-- The Gauss sum of a multiplicative character against an additive one. -/
noncomputable def gauss (χ : MulChar E ℂ) (ψ : AddChar E ℂ) : ℂ := ∑ x : E, χ x * ψ x

/-- **Singer's lemma**, in the representative form used in the proof of Theorem 1.1: the sum of a
multiplicative character `χ` over the trace-zero set equals `(|K| - 1)/|K|` times its Gauss sum. -/
theorem singer_sum (hcard : Nat.card E = p ^ (3 * n))
    (χ : MulChar E ℂ) (ψ : AddChar E ℂ)
    (hψ : FactorsThroughTrace (p := p) (n := n) (E := E) hcard ψ)
    (hχ : χ ≠ 1)
    (hχK : ∀ c ∈ Kset p n E, c ≠ 0 → χ c = 1) :
    (∑ x : E, (if tr3 p n x = 0 then χ x else 0))
      = (((p ^ n : ℕ) : ℂ) - 1) / (((p ^ n : ℕ) : ℂ)) * gauss χ ψ := by
  classical
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  set K : AddSubgroup E := Kadd (p := p) (n := n) (E := E) with hKdef
  have hKc : Nat.card ↥K = p ^ n := by rw [hKdef]; exact card_Kset hcard
  -- Step 1: pointwise orthogonality over the subfield
  obtain ⟨ψK, hψKne, hψKfac⟩ := hψ
  have hstep : ∀ x : E, (∑ c : ↥K, ψ ((c : E) * x))
      = if tr3 p n x = 0 then (Nat.card ↥K : ℂ) else 0 := by
    intro x
    by_cases hx : tr3 p n x = 0
    · rw [if_pos hx]
      have h1 : ∀ c : ↥K, ψ ((c : E) * x) = 1 := by
        intro c
        rw [hψKfac ((c : E) * x)]
        have h0 : tr3K (p := p) (n := n) hcard ((c : E) * x) = 0 := by
          apply Subtype.ext
          simp [tr3K, tr3_mul (show (c : E) ∈ Kset p n E from c.2) x, hx]
        rw [h0, ψK.map_zero_eq_one]
      calc ∑ c : ↥K, ψ ((c : E) * x) = ∑ c : ↥K, (1 : ℂ) :=
            Finset.sum_congr rfl fun c _ => h1 c
        _ = (Nat.card ↥K : ℂ) := by rw [Nat.card_eq_fintype_card]; simp
    · rw [if_neg hx]
      set t := tr3 p n x with htdef
      have htK : t ∈ Kset p n E := tr3_mem_Kset hcard x
      have ht0 : t ≠ 0 := hx
      have htx : ∀ c : ↥K, ψ ((c : E) * x)
          = ψK ⟨(c : E) * t, mul_mem_Kset c.2 htK⟩ := by
        intro c
        rw [hψKfac ((c : E) * x)]
        congr 1
        exact Subtype.ext (by
          simp [tr3K, tr3_mul (show (c : E) ∈ Kset p n E from c.2) x, htdef])
      rw [Finset.sum_congr rfl fun c _ => htx c]
      let ψt : AddChar ↥K ℂ :=
        { toFun := fun c => ψK ⟨(c : E) * t, mul_mem_Kset c.2 htK⟩
          map_zero_eq_one' := by
            simp only [AddSubgroup.coe_zero, zero_mul]
            exact ψK.map_zero_eq_one
          map_add_eq_mul' := by
            intro a b
            rw [← ψK.map_add_eq_mul]
            congr 1
            exact Subtype.ext (by
              show ((a : E) + (b : E)) * t = (a : E) * t + (b : E) * t
              ring) }
      have hψt : ψt ≠ 0 := by
        intro h0
        obtain ⟨a, ha⟩ := AddChar.ne_zero_iff.mp hψKne
        have hc1 : ψK ⟨a, a.2⟩ = 1 := by
          have hz := congrArg (fun f : AddChar ↥K ℂ =>
            f ⟨(a : E) * t⁻¹, mul_mem_Kset a.2 (inv_mem_Kset htK)⟩) h0
          simpa [ψt, mul_assoc, inv_mul_cancel₀ ht0] using hz
        exact ha hc1
      exact AddChar.sum_eq_zero_iff_ne_zero.mpr hψt
  -- Step 2: multiply by |K| and swap the sums
  have hstep2 : (∑ x : E, (if tr3 p n x = 0 then χ x else 0)) * (Nat.card ↥K : ℂ)
      = ∑ x : E, χ x * (∑ c : ↥K, ψ ((c : E) * x)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hstep x]
    split_ifs with hx
    · rw [mul_comm]
    · ring
  have hswap : (∑ x : E, χ x * (∑ c : ↥K, ψ ((c : E) * x)))
      = ∑ c : ↥K, ∑ x : E, χ x * ψ ((c : E) * x) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  -- Step 3: the inner sum, term by term
  have hper : ∀ c : ↥K, (∑ x : E, χ x * ψ ((c : E) * x))
      = if (c : E) = 0 then 0 else χ ((c : E)⁻¹) * gauss χ ψ := by
    intro c
    by_cases hc : (c : E) = 0
    · rw [if_pos hc]
      have h1 : ∀ x : E, χ x * ψ ((c : E) * x) = χ x := by
        intro x; rw [hc, zero_mul, ψ.map_zero_eq_one, mul_one]
      rw [Finset.sum_congr rfl fun x _ => h1 x]
      exact MulChar.sum_eq_zero_of_ne_one hχ
    · rw [if_neg hc]
      have hbij : ∑ x : E, χ x * ψ ((c : E) * x)
          = ∑ y : E, χ ((c : E)⁻¹ * y) * ψ y := by
        have h1 : ∀ x : E, χ x * ψ ((c : E) * x)
            = χ ((c : E)⁻¹ * ((c : E) * x)) * ψ ((c : E) * x) := by
          intro x; rw [inv_mul_cancel_left₀ hc]
        rw [Finset.sum_congr rfl fun x _ => h1 x]
        exact Equiv.sum_comp (Equiv.mulLeft₀ (c : E) hc)
          (fun y => χ ((c : E)⁻¹ * y) * ψ y)
      rw [hbij]
      calc ∑ y : E, χ ((c : E)⁻¹ * y) * ψ y
          = ∑ y : E, (χ ((c : E)⁻¹) * χ y) * ψ y := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [map_mul]
        _ = χ ((c : E)⁻¹) * ∑ y : E, χ y * ψ y := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            ring
        _ = χ ((c : E)⁻¹) * gauss χ ψ := rfl
  -- Step 4: assemble
  have hrem : ∀ c : ↥K,
      (if (c : E) = 0 then (0 : ℂ) else χ ((c : E)⁻¹) * gauss χ ψ)
        = χ ((c : E)⁻¹) * gauss χ ψ := by
    intro c
    by_cases hc : (c : E) = 0
    · rw [if_pos hc, hc, inv_zero, MulChar.map_zero, zero_mul]
    · rw [if_neg hc]
  have hkey : (∑ c : ↥K, χ ((c : E)⁻¹)) = ((Nat.card ↥K : ℂ) - 1) := by
    have h0 : (fun c : ↥K => χ ((c : E)⁻¹)) (0 : ↥K) = 0 := by
      simp only [AddSubgroup.coe_zero, inv_zero, MulChar.map_zero]
    have hone : ∀ c, c ∈ (Finset.univ : Finset ↥K).erase (0 : ↥K) → χ ((c : E)⁻¹) = 1 := by
      intro c hc
      rw [Finset.mem_erase] at hc
      exact hχK _ (inv_mem_Kset c.2) (inv_ne_zero fun h => hc.1 (Subtype.ext h))
    have hsum : (∑ c : ↥K, χ ((c : E)⁻¹))
        = ((Finset.univ : Finset ↥K).erase (0 : ↥K)).sum (fun c => χ ((c : E)⁻¹)) := by
      rw [Finset.sum_erase (s := (Finset.univ : Finset ↥K)) (a := (0 : ↥K))
        (f := fun c => χ ((c : E)⁻¹)) h0]
    rw [hsum, Finset.sum_congr rfl hone, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : ↥K)), Finset.card_univ,
      Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one,
      Nat.cast_sub (Fintype.card_pos (α := ↥K)), Nat.cast_one]
  have hmain : (∑ x : E, (if tr3 p n x = 0 then χ x else 0)) * (Nat.card ↥K : ℂ)
      = ((Nat.card ↥K : ℂ) - 1) * gauss χ ψ := by
    rw [hstep2, hswap, Finset.sum_congr rfl fun c _ => hper c,
      Finset.sum_congr rfl fun c _ => hrem c, ← Finset.sum_mul, hkey]
  -- Step 5: divide
  have hKne : ((p ^ n : ℕ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℕ) < p ^ n := pow_pos hp _
    exact_mod_cast hpos.ne'
  rw [hKc] at hmain
  rw [div_mul_eq_mul_div, eq_div_iff hKne]
  exact hmain

end Main

end SingerNorm
