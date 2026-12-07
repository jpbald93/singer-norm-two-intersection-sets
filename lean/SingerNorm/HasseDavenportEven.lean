import SingerNorm.Basic
import SingerNorm.Singer
import SingerNorm.HasseDavenport
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Algebra.Group.AddChar
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.Tactic

namespace SingerNorm
open Finset

/-!
# Lemma 1.7 (Hasse--Davenport) in characteristic two

Placeholder header.
-/

section Even

variable {n : ℕ} {E : Type*} [Field E] [Fintype E] [DecidableEq E] [CharP E 2]

omit [Fintype E] [DecidableEq E] in
/-- In characteristic two, squaring is additive. -/
lemma even_add_sq (x y : E) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h := add_pow_char_pow (R := E) x y 2 1
  simpa using h

omit [Fintype E] [DecidableEq E] in
/-- In characteristic two, subtraction is addition. -/
lemma even_sub_eq_add (x y : E) : x - y = x + y := by
  rw [sub_eq_add_neg, CharTwo.neg_eq]

/-- The absolute trace `F_{2^n} → F_2`, `z ↦ z + z^2 + ⋯ + z^(2^(n-1))`, valued in `E`. -/
noncomputable def atr (n : ℕ) (z : E) : E := (Finset.range n).sum (fun i => z ^ (2 ^ i))

omit [Fintype E] [DecidableEq E] [CharP E 2] in
lemma atr_zero : atr n (0 : E) = 0 := by
  simp [atr]

omit [Fintype E] [DecidableEq E] in
lemma atr_add (x y : E) : atr n (x + y) = atr n x + atr n y := by
  simp only [atr]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => add_pow_char_pow x y 2 i

omit [Fintype E] [DecidableEq E] [CharP E 2] in
/-- `atr (z^2) = atr z` when `z^(2^n) = z`: the sum is invariant under shifting the exponents. -/
lemma atr_sq (z : E) (hz : z ^ (2 ^ n) = z) : atr n (z ^ 2) = atr n z := by
  have h1 : atr n (z ^ 2) = (Finset.range n).sum (fun i => z ^ (2 ^ (i + 1))) := by
    rw [atr]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← pow_mul, pow_succ']
  have h2 : (Finset.range n).sum (fun i => z ^ (2 ^ (i + 1))) = atr n z := by
    have hsr := Finset.sum_range_succ' (fun i : ℕ => z ^ (2 ^ i)) n
    have hlast : (Finset.range (n + 1)).sum (fun i => z ^ (2 ^ i)) = atr n z + z ^ (2 ^ n) := by
      rw [Finset.sum_range_succ, atr]
    rw [hlast] at hsr
    have h0 : z ^ (2 ^ 0) = z := by norm_num
    rw [h0, hz] at hsr
    exact (add_right_cancel hsr).symm
  rw [h1, h2]

omit [DecidableEq E]
/-- `atr (z^2 + z) = 0` for `z` in `F_{2^n}`. -/
lemma atr_quad {z : E} (hz : z ∈ Ksub 2 n E) : atr n (z ^ 2 + z) = 0 := by
  rw [atr_add, atr_sq z (mem_Ksub.mp hz)]
  exact CharTwo.add_self_eq_zero _

omit [Fintype E] [DecidableEq E]
/-- **Telescoping**: `atr (w + w^2) = w + w^(2^n)` for every `w`. -/
lemma atr_telescope (w : E) : atr n (w + w ^ 2) = w + w ^ (2 ^ n) := by
  have h1 : atr n (w + w ^ 2) = atr n w + atr n (w ^ 2) := atr_add w (w ^ 2)
  have h2 : atr n (w ^ 2) = (Finset.range n).sum (fun i => w ^ (2 ^ (i + 1))) := by
    rw [atr]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← pow_mul, pow_succ']
  have h3 : (Finset.range n).sum (fun i => w ^ (2 ^ (i + 1)))
      = atr n w + w ^ (2 ^ n) - w := by
    have hsr := Finset.sum_range_succ' (fun i : ℕ => w ^ (2 ^ i)) n
    have hlast : (Finset.range (n + 1)).sum (fun i => w ^ (2 ^ i)) = atr n w + w ^ (2 ^ n) := by
      rw [Finset.sum_range_succ, atr]
    rw [hlast] at hsr
    have h0 : w ^ (2 ^ 0) = w := by norm_num
    rw [h0] at hsr
    calc (Finset.range n).sum (fun i => w ^ (2 ^ (i + 1)))
        = ((Finset.range n).sum (fun i => w ^ (2 ^ (i + 1))) + w) - w := by ring
      _ = (atr n w + w ^ (2 ^ n)) - w := by rw [← hsr]
  calc atr n (w + w ^ 2) = atr n w + (atr n w + w ^ (2 ^ n) - w) := by rw [h1, h2, h3]
    _ = (atr n w + atr n w) + w ^ (2 ^ n) - w := by abel
    _ = 0 + w ^ (2 ^ n) - w := by rw [CharTwo.add_self_eq_zero]
    _ = w + w ^ (2 ^ n) := by
        rw [zero_add, sub_eq_add_neg, CharTwo.neg_eq, add_comm]

end Even

section EvenMore

variable {n : ℕ} {E : Type*} [Field E] [Fintype E] [DecidableEq E] [CharP E 2]

omit [DecidableEq E] in
/-- The relative trace is `K`-linear. -/
lemma tr2_mul_Ksub {c : E} (hc : c ∈ Ksub 2 n E) (x : E) :
    tr2 2 n (c * x) = c * tr2 2 n x := by
  simp only [tr2, mul_pow, mem_Ksub.mp hc]
  ring

omit [DecidableEq E]
/-- **The key computation**: for `x` with `Tr x ≠ 0`, the absolute trace of `N x / (Tr x)^2`
is `1`.  With `w = x / Tr x` the quotient is `w + w^2`, and the telescoping lemma turns its
absolute trace into `w + w^(2^n) = (x + x^q)/Tr x = 1`. -/
lemma atr_norm_div_sq (hcard : Nat.card E = (2 ^ n) ^ 2) {x : E} (hu : tr2 2 n x ≠ 0) :
    atr n (norm2 2 n x / (tr2 2 n x) ^ 2) = 1 := by
  set u := tr2 2 n x with hu_def
  have hu' : u ≠ 0 := by rw [hu_def]; exact hu
  have huK : u ∈ Ksub 2 n E := by rw [hu_def]; exact tr2_mem hcard x
  have huq : u ^ (2 ^ n) = u := mem_Ksub.mp huK
  have hxx : x + x = 0 := CharTwo.add_self_eq_zero x
  have hxq : x ^ (2 ^ n) = u + x := by
    have h : x + x ^ (2 ^ n) = u := by rw [hu_def]; rfl
    calc x ^ (2 ^ n) = (x + x ^ (2 ^ n)) + x := by
          rw [show (x + x ^ (2 ^ n)) + x = x ^ (2 ^ n) + (x + x) by abel, hxx, add_zero]
      _ = u + x := by rw [h]
  set w := x / u with hw_def
  have hkey : norm2 2 n x / u ^ 2 = w + w ^ 2 := by
    rw [hw_def, norm2, pow_succ, hxq]
    field_simp
  rw [hkey, atr_telescope, hw_def, div_pow, huq, hxq]
  have hsum : x / u + (u + x) / u = (x + (u + x)) / u := by rw [← add_div]
  rw [hsum]
  have hzero : x + (u + x) = u := by
    rw [show x + (u + x) = (x + x) + u by abel, CharTwo.add_self_eq_zero, zero_add]
  rw [hzero, div_self hu']

omit [CharP E 2] in
/-- The trace does not vanish identically: the polynomial `X^q + X` has degree `q`, smaller than
the number of elements `q^2` of `E`. -/
lemma exists_tr2_ne_zero (hcard : Nat.card E = (2 ^ n) ^ 2) : ∃ x : E, tr2 2 n x ≠ 0 := by
  classical
  set q := 2 ^ n with hq
  have hE2 : 2 ≤ Nat.card E := by
    have h : 1 < Fintype.card E := Fintype.one_lt_card
    rw [Nat.card_eq_fintype_card]; omega
  have hq2 : 2 ≤ q := by
    rw [hcard, hq] at hE2
    nlinarith
  by_contra hcon
  push_neg at hcon
  have heval : ∀ x : E, (Polynomial.X ^ q + Polynomial.X : Polynomial E).eval x = 0 := by
    intro x
    have hx : x + x ^ q = 0 := hcon x
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
    rw [add_comm]
    exact hx
  have hdeg : (Polynomial.X ^ q + Polynomial.X : Polynomial E).natDegree ≤ q := by
    have h1 : (Polynomial.X ^ q : Polynomial E).natDegree = q := Polynomial.natDegree_X_pow _
    have h2 : (Polynomial.X : Polynomial E).natDegree = 1 := Polynomial.natDegree_X
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    rw [h1, h2]
    exact max_le le_rfl (by omega)
  have hlt : (Polynomial.X ^ q + Polynomial.X : Polynomial E).natDegree < Nat.card E := by
    refine lt_of_le_of_lt hdeg ?_
    rw [hcard, hq]
    nlinarith
  have hP : (Polynomial.X ^ q + Polynomial.X : Polynomial E) = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ Finset.univ
      (fun x _ => heval x) (by simpa using hlt)
  have hcoeff : (Polynomial.X ^ q + Polynomial.X : Polynomial E).coeff q = 1 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X]
    rw [if_pos rfl]
    rw [if_neg (by omega : ¬ (1 = q))]
    ring
  rw [hP] at hcoeff
  simp at hcoeff

/-- An element of absolute trace `1`, used as the base point of the even-case proof. -/
lemma exists_tr2_eq_one (hcard : Nat.card E = (2 ^ n) ^ 2) : ∃ y : E, tr2 2 n y = 1 := by
  obtain ⟨x, hx⟩ := exists_tr2_ne_zero hcard
  set u := tr2 2 n x with hu
  have huK : u ∈ Ksub 2 n E := by rw [hu]; exact tr2_mem hcard x
  refine ⟨u⁻¹ * x, ?_⟩
  rw [tr2_mul_Ksub (inv_mem huK) x, hu]
  exact inv_mul_cancel₀ hx

section EvenMain

variable {n : ℕ} {E : Type*} [Field E] [Fintype E] [DecidableEq E] [CharP E 2]

/-- In characteristic two, squaring is additive (`p = 2` in `add_pow_char_pow`). -/
lemma add_sq_charP {R : Type*} [CommSemiring R] [CharP R 2] (x y : R) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h := add_pow_char_pow (R := R) x y 2 1
  rw [show (2 : ℕ) ^ 1 = 2 from by norm_num] at h
  exact h

omit [DecidableEq E] in
/-- In characteristic two, `z` lies in `F_q` iff its relative trace vanishes. -/
lemma mem_Ksub_iff_tr2 {z : E} : z ∈ Ksub 2 n E ↔ tr2 2 n z = 0 := by
  rw [mem_Ksub, tr2, add_comm, add_eq_zero_iff_eq_neg, CharTwo.neg_eq]

/-- The map `d ↦ d^2 + d` on `K = F_{2^n}`, as an additive homomorphism. -/
noncomputable def phiAdd : ↥(Ksub 2 n E) →+ ↥(Ksub 2 n E) where
  toFun d := d ^ 2 + d
  map_zero' := by simp
  map_add' := by
    intro a b
    show (a + b) ^ 2 + (a + b) = (a ^ 2 + a) + (b ^ 2 + b)
    rw [add_sq_charP]
    have hz : (2 : ↥(Ksub 2 n E)) = 0 := CharP.cast_eq_zero _ 2
    abel_nf

omit [Fintype E] [DecidableEq E] in
@[simp] lemma phiAdd_apply (d : ↥(Ksub 2 n E)) : phiAdd d = d ^ 2 + d := rfl

/-- The Artin--Schreier sum `T χ e = ∑_d χ (d^2 + d + e)` on `K = F_q`. -/
noncomputable def Tsum (χ : MulChar ↥(Ksub 2 n E) ℂ) (e : ↥(Ksub 2 n E)) : ℂ :=
  ∑ d : ↥(Ksub 2 n E), χ (d ^ 2 + d + e)

omit [DecidableEq E] in
/-- `T` is invariant under adding a value of `d ↦ d^2 + d`. -/
lemma Tsum_shift (χ : MulChar ↥(Ksub 2 n E) ℂ) (e δ : ↥(Ksub 2 n E)) :
    Tsum χ (e + (δ ^ 2 + δ)) = Tsum χ e := by
  have hz : (2 : ↥(Ksub 2 n E)) = 0 := CharP.cast_eq_zero _ 2
  rw [Tsum, Tsum]
  rw [show (∑ d : ↥(Ksub 2 n E), χ (d ^ 2 + d + (e + (δ ^ 2 + δ))))
      = ∑ d : ↥(Ksub 2 n E), χ ((d + δ) ^ 2 + (d + δ) + (e + (δ ^ 2 + δ)))
      from (Equiv.sum_comp (Equiv.addRight δ)
        (fun d : ↥(Ksub 2 n E) => χ (d ^ 2 + d + (e + (δ ^ 2 + δ))))).symm]
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  have hsq : (d + δ) ^ 2 = d ^ 2 + δ ^ 2 := add_sq_charP d δ
  rw [hsq]
  abel_nf
  simp [hz]

omit [DecidableEq E] in
/-- The solutions of `x^2 + x = d^2 + d` are exactly `d` and `d + 1`. -/
lemma filter_sq_add (d : ↥(Ksub 2 n E)) :
    (Finset.univ.filter (fun x : ↥(Ksub 2 n E) => x ^ 2 + x = d ^ 2 + d)) = {d, d + 1} := by
  classical
  have hz : (2 : ↥(Ksub 2 n E)) = 0 := CharP.cast_eq_zero _ 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro h
    have hy : (x + d) ^ 2 + (x + d) = 0 := by
      rw [add_sq_charP]
      rw [show x ^ 2 + d ^ 2 + (x + d) = (x ^ 2 + x) + (d ^ 2 + d) by abel]
      rw [h, CharTwo.add_self_eq_zero]
    have hfac : (x + d) * (x + d + 1) = 0 := by
      have hprod : (x + d) * (x + d + 1) = (x + d) ^ 2 + (x + d) := by ring
      rw [hprod, hy]
    rcases mul_eq_zero.mp hfac with h1 | h1
    · left
      exact (add_eq_zero_iff_eq_neg.mp h1).trans (CharTwo.neg_eq d)
    · right
      have h2 : x + d = 1 := by
        have h3 := add_eq_zero_iff_eq_neg.mp h1
        rw [CharTwo.neg_eq] at h3
        exact h3
      calc x = x + d + d := by
            abel_nf
            simp [hz]
        _ = 1 + d := by rw [h2]
        _ = d + 1 := by abel
  · rintro (rfl | rfl)
    · rfl
    · rw [add_sq_charP]
      simp only [one_pow]
      abel_nf
      simp [hz]

omit [DecidableEq E]
lemma card_filter_sq_add (d : ↥(Ksub 2 n E)) :
    (Finset.univ.filter (fun x : ↥(Ksub 2 n E) => x ^ 2 + x = d ^ 2 + d)).card = 2 := by
  classical
  rw [filter_sq_add]
  have hne : d ≠ d + 1 := by
    intro h
    have h2 : d + 0 = d + 1 := by rw [add_zero]; exact h
    have h3 : (0 : ↥(Ksub 2 n E)) = 1 := add_left_cancel h2
    exact one_ne_zero h3.symm
  rw [Finset.card_pair hne]

end EvenMain

section EvenT

variable {n : ℕ} {E : Type*} [Field E] [Fintype E] [DecidableEq E] [CharP E 2]

/-- The image of `d ↦ d^2 + d` on `K = F_q` (a subgroup of index two, the kernel of the absolute
trace). -/
noncomputable def HF : Finset ↥(Ksub 2 n E) :=
  Finset.image (fun d : ↥(Ksub 2 n E) => d ^ 2 + d) Finset.univ

omit [DecidableEq E] in
lemma mem_HF {c : ↥(Ksub 2 n E)} : c ∈ HF (n := n) (E := E) ↔ ∃ d, d ^ 2 + d = c := by
  simp [HF, eq_comm]

omit [DecidableEq E]
lemma zero_mem_HF : (0 : ↥(Ksub 2 n E)) ∈ HF (n := n) (E := E) := by
  refine mem_HF.mpr ⟨0, ?_⟩
  simp

omit [DecidableEq E]
/-- `HF` is closed under addition (it is the image of an additive map). -/
lemma add_mem_HF {x y : ↥(Ksub 2 n E)} (hx : x ∈ HF (n := n) (E := E))
    (hy : y ∈ HF (n := n) (E := E)) : x + y ∈ HF (n := n) (E := E) := by
  classical
  obtain ⟨a, ha⟩ := mem_HF.mp hx
  obtain ⟨b, hb⟩ := mem_HF.mp hy
  refine mem_HF.mpr ⟨a + b, ?_⟩
  have hsum : (a + b) ^ 2 + (a + b) = (a ^ 2 + a) + (b ^ 2 + b) := by
    rw [add_sq_charP]
    abel
  rw [hsum, ha, hb]

/-- Every element has exactly two preimages under `d ↦ d^2 + d` if it lies in `HF`, none
otherwise. -/
lemma card_fibre_phi (c : ↥(Ksub 2 n E)) :
    (Finset.univ.filter (fun x : ↥(Ksub 2 n E) => x ^ 2 + x = c)).card
      = if c ∈ HF (n := n) (E := E) then 2 else 0 := by
  classical
  by_cases hc : c ∈ HF (n := n) (E := E)
  · rw [if_pos hc]
    obtain ⟨d, hd⟩ := mem_HF.mp hc
    rw [← hd]
    exact card_filter_sq_add d
  · rw [if_neg hc, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact hc (mem_HF.mpr ⟨x, hx⟩)

/-- **The two-valued form of `T`**: `T χ e = 2 ∑_{c ∈ HF} χ (c + e)`. -/
lemma Tsum_eq (χ : MulChar ↥(Ksub 2 n E) ℂ) (e : ↥(Ksub 2 n E)) :
    Tsum χ e = 2 * ∑ c ∈ HF (n := n) (E := E), χ (c + e) := by
  classical
  rw [Tsum]
  rw [sum_comp_eq_sum_card_mul (Finset.univ)
    (fun d : ↥(Ksub 2 n E) => d ^ 2 + d) (fun c => χ (c + e))]
  have hcard : ∀ c : ↥(Ksub 2 n E),
      ((Finset.univ.filter (fun x : ↥(Ksub 2 n E) => x ^ 2 + x = c)).card : ℂ)
        = if c ∈ HF (n := n) (E := E) then 2 else 0 := by
    intro c
    rw [card_fibre_phi c]
    split_ifs <;> norm_num
  rw [Finset.sum_congr rfl (fun c _ => by rw [hcard c])]
  rw [show (∑ c : ↥(Ksub 2 n E), (if c ∈ HF (n := n) (E := E) then (2 : ℂ) else 0) * χ (c + e))
      = ∑ c ∈ HF (n := n) (E := E), 2 * χ (c + e) from by
    rw [show (∑ c : ↥(Ksub 2 n E),
        (if c ∈ HF (n := n) (E := E) then (2 : ℂ) else 0) * χ (c + e))
        = ∑ c : ↥(Ksub 2 n E),
          (if c ∈ HF (n := n) (E := E) then 2 * χ (c + e) else 0) from
      Finset.sum_congr rfl (fun c _ => by split_ifs <;> simp)]
    rw [← Finset.sum_filter]
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]]
  rw [Finset.mul_sum]

omit [DecidableEq E] in
/-- **The sum of `T` over `K` vanishes** for nontrivial `χ`: swap the two sums and reindex. -/
lemma Tsum_sum_zero (χ : MulChar ↥(Ksub 2 n E) ℂ) (hχ : χ ≠ 1) :
    ∑ e : ↥(Ksub 2 n E), Tsum χ e = 0 := by
  show (∑ e : ↥(Ksub 2 n E), ∑ d : ↥(Ksub 2 n E), χ (d ^ 2 + d + e)) = 0
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [show (∑ e : ↥(Ksub 2 n E), χ (d ^ 2 + d + e)) = ∑ e : ↥(Ksub 2 n E), χ e from ?_]
  · exact MulChar.sum_eq_zero_of_ne_one hχ
  · rw [show (fun e : ↥(Ksub 2 n E) => χ (d ^ 2 + d + e))
        = fun e => χ (e + (d ^ 2 + d)) from by funext e; rw [add_comm]]
    exact (Equiv.sum_comp (Equiv.addRight (d ^ 2 + d))
      (fun e : ↥(Ksub 2 n E) => χ e))

/-- **The index-two cardinality**: `|HF| * 2 = |K|`. -/
lemma card_HF : (HF (n := n) (E := E)).card * 2 = Fintype.card ↥(Ksub 2 n E) := by
  classical
  have h1 : Fintype.card ↥(Ksub 2 n E)
      = ∑ c ∈ HF (n := n) (E := E),
          (Finset.univ.filter (fun x : ↥(Ksub 2 n E) => x ^ 2 + x = c)).card := by
    have h := Finset.card_eq_sum_card_image (fun x : ↥(Ksub 2 n E) => x ^ 2 + x) Finset.univ
    simpa [HF] using h
  have h2 : ∀ c ∈ HF (n := n) (E := E),
      (Finset.univ.filter (fun x : ↥(Ksub 2 n E) => x ^ 2 + x = c)).card = 2 := by
    intro c hc
    rw [card_fibre_phi c, if_pos hc]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul] at h1
  exact h1.symm

/-- An element of absolute trace `1` is not in `HF`. -/
lemma not_mem_HF_of_atr {e : ↥(Ksub 2 n E)} (h : atr n (e : E) = 1) :
    e ∉ HF (n := n) (E := E) := by
  intro hc
  obtain ⟨d, hd⟩ := mem_HF.mp hc
  have h0 : atr n ((d : E) ^ 2 + (d : E)) = 0 := atr_quad d.2
  have he : (e : E) = (d : E) ^ 2 + (d : E) := by
    have hcast : ((d ^ 2 + d : ↥(Ksub 2 n E)) : E) = (e : E) := by rw [hd]
    push_cast at hcast
    exact hcast.symm
  rw [he] at h
  rw [h0] at h
  exact one_ne_zero h.symm

/-- **The index-two covering**: an element outside `HF` lies in the other coset. -/
lemma cover_HF {e₀ : ↥(Ksub 2 n E)} (he₀ : e₀ ∉ HF (n := n) (E := E)) :
    ∀ e : ↥(Ksub 2 n E), e ∈ HF (n := n) (E := E) ∨ e + e₀ ∈ HF (n := n) (E := E) := by
  classical
  have hcard := card_HF (n := n) (E := E)
  set A := HF (n := n) (E := E) with hA
  set B : Finset ↥(Ksub 2 n E) := Finset.univ.filter (fun e => e + e₀ ∈ A) with hB
  have hBcard : B.card = A.card := by
    rw [hB]
    refine Finset.card_bij (fun e _ => e + e₀) ?_ ?_ ?_
    · intro e he
      simpa using he
    · intro a _ b _ h
      exact add_right_cancel h
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      refine ⟨b + e₀, ?_, ?_⟩
      · rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [hB] at hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx'
    apply he₀
    have hsum : x + (x + e₀) = e₀ := by
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rw [← hsum]
    exact add_mem_HF hx hx'
  have hunion : A ∪ B = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_union_of_disjoint hdisj, hBcard]
    omega
  intro e
  have he : e ∈ A ∪ B := by rw [hunion]; exact Finset.mem_univ e
  rcases Finset.mem_union.mp he with h | h
  · exact Or.inl h
  · exact Or.inr (by simpa [hB] using h)

/-- **`T` at an element of absolute trace `1` is minus `T` at `0`.** -/
lemma Tsum_off (χ : MulChar ↥(Ksub 2 n E) ℂ) (hχ : χ ≠ 1) {e₀ : ↥(Ksub 2 n E)}
    (he₀ : atr n (e₀ : E) = 1) : Tsum χ e₀ = - Tsum χ 0 := by
  classical
  have hnot : e₀ ∉ HF (n := n) (E := E) := not_mem_HF_of_atr he₀
  have hcover := cover_HF hnot
  have hconstA : ∀ e ∈ HF (n := n) (E := E), Tsum χ e = Tsum χ 0 := by
    intro e he
    obtain ⟨d, hd⟩ := mem_HF.mp he
    rw [← hd]
    have h0 : (0 : ↥(Ksub 2 n E)) + (d ^ 2 + d) = d ^ 2 + d := zero_add _
    rw [← h0]
    exact Tsum_shift χ 0 d
  have hconstB : ∀ e, e ∉ HF (n := n) (E := E) → Tsum χ e = Tsum χ e₀ := by
    intro e he
    rcases hcover e with h | h
    · exact absurd h he
    · obtain ⟨d, hd⟩ := mem_HF.mp h
      have he' : e = e₀ + (d ^ 2 + d) := by
        calc e = (e + e₀) + e₀ := by
              rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
          _ = (d ^ 2 + d) + e₀ := by rw [hd]
          _ = e₀ + (d ^ 2 + d) := add_comm _ _
      rw [he']
      exact Tsum_shift χ e₀ d
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ↥(Ksub 2 n E))
    (fun e => e ∈ HF (n := n) (E := E)) (fun e => Tsum χ e)
  have hA : ∑ e ∈ Finset.univ.filter (fun e => e ∈ HF (n := n) (E := E)), Tsum χ e
      = ((HF (n := n) (E := E)).card : ℂ) * Tsum χ 0 := by
    rw [show Finset.univ.filter (fun e : ↥(Ksub 2 n E) => e ∈ HF (n := n) (E := E))
        = HF (n := n) (E := E) from by ext e; simp]
    rw [Finset.sum_congr rfl (fun e he => hconstA e he), Finset.sum_const, nsmul_eq_mul]
  have hB : ∑ e ∈ Finset.univ.filter (fun e => ¬ e ∈ HF (n := n) (E := E)), Tsum χ e
      = ((Finset.univ.filter (fun e : ↥(Ksub 2 n E) => ¬ e ∈ HF (n := n) (E := E))).card : ℂ)
        * Tsum χ e₀ := by
    have h1 : ∑ e ∈ Finset.univ.filter (fun e => ¬ e ∈ HF (n := n) (E := E)), Tsum χ e
        = ∑ e ∈ Finset.univ.filter (fun e => ¬ e ∈ HF (n := n) (E := E)), Tsum χ e₀ :=
      Finset.sum_congr rfl (fun e he => hconstB e (by simpa using he))
    rw [h1, Finset.sum_const, nsmul_eq_mul]
  have hcardB : (Finset.univ.filter (fun e : ↥(Ksub 2 n E) => ¬ e ∈ HF (n := n) (E := E))).card
      = (HF (n := n) (E := E)).card := by
    have hcard := card_HF (n := n) (E := E)
    have h1 : (Finset.univ.filter (fun e : ↥(Ksub 2 n E) => ¬ e ∈ HF (n := n) (E := E)))
        = Finset.univ \ HF (n := n) (E := E) := by
      ext e
      simp
    rw [h1, Finset.card_sdiff]
    have h2 : (HF (n := n) (E := E) ∩ Finset.univ).card = (HF (n := n) (E := E)).card := by
      rw [Finset.inter_univ]
    rw [h2, Finset.card_univ]
    omega
  have hsum0 : Tsum χ 0 + Tsum χ e₀ = 0 := by
    have h0 := Tsum_sum_zero χ hχ
    rw [← hsplit, hA, hB, hcardB] at h0
    rw [← mul_add] at h0
    have hne : ((HF (n := n) (E := E)).card : ℂ) ≠ 0 := by
      have hnz : (HF (n := n) (E := E)).card ≠ 0 := by
        exact Finset.card_ne_zero_of_mem zero_mem_HF
      exact_mod_cast hnz
    exact (mul_eq_zero.mp h0).resolve_left hne
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact hsum0

end EvenT

section EvenFinal

variable {n : ℕ} {E : Type*} [Field E] [Fintype E] [DecidableEq E] [CharP E 2]

omit [DecidableEq E] in
lemma tr2_neg (x : E) : tr2 2 n (-x) = -tr2 2 n x := by
  have h : tr2 2 n (-x) + tr2 2 n x = 0 := by
    rw [← tr2_add, neg_add_cancel]
    simp [tr2]
  rw [add_comm] at h
  exact eq_neg_of_add_eq_zero_right h

omit [DecidableEq E]
lemma tr2_sub (x y : E) : tr2 2 n (x - y) = tr2 2 n x - tr2 2 n y := by
  rw [sub_eq_add_neg, tr2_add, tr2_neg, sub_eq_add_neg]

omit [Fintype E] [DecidableEq E] [CharP E 2] in
lemma norm2_mul (a b : E) : norm2 2 n (a * b) = norm2 2 n a * norm2 2 n b := by
  simp only [norm2, mul_pow]

omit [DecidableEq E] in
/-- Expanding the norm of a translate by an element of `K`. -/
lemma norm2_add_K {t y : E} (ht : t ∈ Ksub 2 n E) :
    norm2 2 n (y + t) = norm2 2 n y + t * tr2 2 n y + t ^ 2 := by
  have hz : (2 : E) = 0 := CharP.cast_eq_zero _ 2
  have htq : t ^ (2 ^ n) = t := mem_Ksub.mp ht
  have hq : (y + t) ^ (2 ^ n) = y ^ (2 ^ n) + t := by
    rw [add_pow_char_pow, htq]
  simp only [norm2, tr2, pow_succ, hq]
  ring_nf

omit [DecidableEq E] in
/-- **The `K`-side inner sum** of the expansion of `g_K^2`. -/
lemma sum_K (χ : MulChar ↥(Ksub 2 n E) ℂ) {u : ↥(Ksub 2 n E)} (hu : u ≠ 0) :
    ∑ y : ↥(Ksub 2 n E), χ y * χ (u - y) = χ (u ^ 2) * Tsum χ 0 := by
  classical
  have h1 : ∀ y : ↥(Ksub 2 n E), χ y * χ (u - y) = χ (y * (u - y)) := by
    intro y
    rw [← map_mul]
  rw [Finset.sum_congr rfl (fun y _ => h1 y)]
  rw [show (∑ y : ↥(Ksub 2 n E), χ (y * (u - y)))
      = ∑ d : ↥(Ksub 2 n E), χ ((u * d) * (u - u * d)) from
    (Equiv.sum_comp (Equiv.mulLeft₀ u hu)
      (fun y : ↥(Ksub 2 n E) => χ (y * (u - y)))).symm]
  rw [show (∑ d : ↥(Ksub 2 n E), χ ((u * d) * (u - u * d)))
      = ∑ d : ↥(Ksub 2 n E), χ (u ^ 2) * χ (d ^ 2 + d) from by
    refine Finset.sum_congr rfl fun d _ => ?_
    have hkey : (u * d) * (u - u * d) = u ^ 2 * (d ^ 2 + d) := by
      have hsub : u - u * d = u * (1 - d) := by ring
      rw [hsub, even_sub_eq_add]
      ring
    rw [hkey, map_mul]]
  rw [Tsum]
  simp only [add_zero]
  rw [Finset.mul_sum]

/-- **The `E`-side inner sum**: over the trace fibre, against a base point `y₀` of trace `1`. -/
lemma sum_E (hcard : Nat.card E = (2 ^ n) ^ 2) (χ : MulChar ↥(Ksub 2 n E) ℂ) (hχ : χ ≠ 1)
    {y₀ : E} (hy₀ : tr2 2 n y₀ = 1) (u : ↥(Ksub 2 n E)) (hu : u ≠ 0) :
    ∑ x ∈ Finset.univ.filter (fun x : E => trToK hcard x = u), χ (normToK hcard x)
      = - (χ (u ^ 2) * Tsum χ 0) := by
  classical
  have huK : (u : E) ∈ Ksub 2 n E := u.2
  have huE : (u : E) ≠ 0 := by
    intro h
    exact hu (Subtype.coe_injective (by simpa using h))
  set t₀ : ↥(Ksub 2 n E) := ⟨norm2 2 n y₀, norm2_mem hcard y₀⟩ with ht₀
  have hatr : atr n (t₀ : E) = 1 := by
    have h := atr_norm_div_sq hcard (x := y₀) (by rw [hy₀]; exact one_ne_zero)
    rw [hy₀] at h
    simpa [ht₀] using h
  have hToff : Tsum χ t₀ = - Tsum χ 0 := Tsum_off χ hχ hatr
  have hmem_f : ∀ x : E, tr2 2 n x = (u : E) → (x / (u : E) - y₀) ∈ Ksub 2 n E := by
    intro x hx
    rw [mem_Ksub_iff_tr2, tr2_sub]
    have h1 : tr2 2 n (x / (u : E)) = 1 := by
      rw [div_eq_inv_mul, tr2_mul_Ksub (inv_mem huK) x, hx]
      exact inv_mul_cancel₀ huE
    rw [h1, hy₀, sub_self]
  set φ : E → ↥(Ksub 2 n E) :=
    fun x => if h : tr2 2 n x = (u : E) then ⟨x / (u : E) - y₀, hmem_f x h⟩ else 0 with hφ
  have hφ_apply : ∀ (x : E) (hx : tr2 2 n x = (u : E)),
      φ x = ⟨x / (u : E) - y₀, hmem_f x hx⟩ := by
    intro x hx
    rw [hφ]
    exact dif_pos hx
  have hunorm : norm2 2 n ((u : E)) = (u : E) ^ 2 := by
    rw [norm2, pow_succ, mem_Ksub.mp huK]
    ring
  have hstep : ∑ x ∈ Finset.univ.filter (fun x : E => trToK hcard x = u), χ (normToK hcard x)
      = ∑ c : ↥(Ksub 2 n E), χ (u ^ 2) * χ (t₀ + c + c ^ 2) := by
    refine Finset.sum_bij (fun x _ => φ x) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_univ _
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have ha' : tr2 2 n a = (u : E) := by rw [← Subtype.coe_inj] at ha; exact ha
      have hb' : tr2 2 n b = (u : E) := by rw [← Subtype.coe_inj] at hb; exact hb
      have hab' : φ a = φ b := hab
      rw [hφ_apply a ha', hφ_apply b hb'] at hab'
      have h2 : a / (u : E) = b / (u : E) := by
        have h := congrArg (fun z : ↥(Ksub 2 n E) => (z : E)) hab'
        simpa using h
      have h3 : a = b := by
        have h := congrArg (fun z : E => z * (u : E)) h2
        simpa [div_mul_cancel₀, huE] using h
      exact h3
    · intro c _
      refine ⟨(u : E) * (y₀ + (c : E)), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply Subtype.ext
        show tr2 2 n ((u : E) * (y₀ + (c : E))) = (u : E)
        rw [tr2_mul_Ksub huK, tr2_add, mem_Ksub_iff_tr2.mp c.2, hy₀, add_zero]
        ring
      · show φ ((u : E) * (y₀ + (c : E))) = c
        rw [hφ_apply _ ?_]
        · apply Subtype.ext
          show ((u : E) * (y₀ + (c : E))) / (u : E) - y₀ = (c : E)
          rw [mul_div_cancel_left₀ _ huE]
          abel
        · rw [tr2_mul_Ksub huK, tr2_add, mem_Ksub_iff_tr2.mp c.2, hy₀, add_zero]
          ring
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hx' : tr2 2 n x = (u : E) := by rw [← Subtype.coe_inj] at hx; exact hx
      have hcK : (x / (u : E) - y₀) ∈ Ksub 2 n E := hmem_f x hx'
      have hxsplit : x = (u : E) * (y₀ + (x / (u : E) - y₀)) := by
        rw [show y₀ + (x / (u : E) - y₀) = x / (u : E) from by abel]
        exact (mul_div_cancel₀ x huE).symm
      have key : ∀ c : E, c ∈ Ksub 2 n E → x = (u : E) * (y₀ + c) →
          norm2 2 n x = (u : E) ^ 2 * (norm2 2 n y₀ + c + c ^ 2) := by
        intro c hc' hxs
        rw [hxs, norm2_mul, hunorm, norm2_add_K hc', hy₀, mul_one]
      have hval : (⟨norm2 2 n x, norm2_mem hcard x⟩ : ↥(Ksub 2 n E))
          = u ^ 2 * (t₀ + ⟨x / (u : E) - y₀, hcK⟩ + ⟨x / (u : E) - y₀, hcK⟩ ^ 2) := by
        apply Subtype.ext
        push_cast
        rw [ht₀]
        exact key _ hcK hxsplit
      show χ (⟨norm2 2 n x, norm2_mem hcard x⟩ : ↥(Ksub 2 n E))
        = χ (u ^ 2) * χ (t₀ + φ x + φ x ^ 2)
      rw [hφ_apply x hx', hval, map_mul]
  rw [hstep]
  rw [show (∑ c : ↥(Ksub 2 n E), χ (u ^ 2) * χ (t₀ + c + c ^ 2))
      = χ (u ^ 2) * ∑ c : ↥(Ksub 2 n E), χ (t₀ + c + c ^ 2) from (Finset.mul_sum ..).symm]
  rw [show (∑ c : ↥(Ksub 2 n E), χ (t₀ + c + c ^ 2)) = Tsum χ t₀ from by
    rw [Tsum]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    abel]
  rw [hToff]
  ring

omit [DecidableEq E]
/-- **The `u = 0` case**: both inner sums collapse to `∑_c χ (c * c)`. -/
lemma sum_E_zero (hcard : Nat.card E = (2 ^ n) ^ 2) (χ : MulChar ↥(Ksub 2 n E) ℂ) :
    ∑ c : ↥(Ksub 2 n E), χ (c * c)
      = ∑ x ∈ Finset.univ.filter (fun x : E => trToK hcard x = 0), χ (normToK hcard x) := by
  classical
  refine Finset.sum_bij (fun (c : ↥(Ksub 2 n E)) _ => (c : E)) ?_ ?_ ?_ ?_
  · intro c _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, trToK]
    apply Subtype.ext
    exact mem_Ksub_iff_tr2.mp c.2
  · intro a _ b _ h
    exact Subtype.coe_injective h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hx' : tr2 2 n x = 0 := by rw [← Subtype.coe_inj] at hx; exact hx
    exact ⟨⟨x, mem_Ksub_iff_tr2.mpr hx'⟩, Finset.mem_univ _, rfl⟩
  · intro c _
    congr 1
    apply Subtype.ext
    show ((c * c : ↥(Ksub 2 n E)) : E) = norm2 2 n (c : E)
    rw [norm2, pow_succ, mem_Ksub.mp c.2]
    push_cast
    ring

omit [DecidableEq E] in
/-- **The square sum vanishes**: `∑_c χ (c * c) = 0` for nontrivial `χ`, because squaring is a
bijection of `K`. -/
lemma sum_chi_sq (χ : MulChar ↥(Ksub 2 n E) ℂ) (hχ : χ ≠ 1) :
    ∑ c : ↥(Ksub 2 n E), χ (c * c) = 0 := by
  classical
  have hinj : Function.Injective (fun c : ↥(Ksub 2 n E) => c * c) := by
    intro a b h
    have h2 : (a + b) * (a + b) = 0 := by
      have hexp : (a + b) * (a + b) = a * a + b * b := by
        rw [← pow_two, add_sq_charP, pow_two, pow_two]
      have hab : a * a = b * b := h
      rw [hexp, hab]
      exact CharTwo.add_self_eq_zero _
    rcases mul_eq_zero.mp h2 with h3 | h3
    · rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at h3
      exact h3
    · rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at h3
      exact h3
  have hsurj : Function.Surjective (fun c : ↥(Ksub 2 n E) => c * c) := by
    intro b
    have hcard : (Finset.univ.image (fun c : ↥(Ksub 2 n E) => c * c)).card
        = Fintype.card ↥(Ksub 2 n E) := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    have huniv : Finset.univ.image (fun c : ↥(Ksub 2 n E) => c * c) = Finset.univ :=
      Finset.eq_univ_of_card _ hcard
    have hb : b ∈ Finset.univ.image (fun c : ↥(Ksub 2 n E) => c * c) := by
      rw [huniv]
      exact Finset.mem_univ b
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hb
    exact hb
  rw [show (∑ c : ↥(Ksub 2 n E), χ (c * c)) = ∑ c : ↥(Ksub 2 n E), χ c from
    Equiv.sum_comp (Equiv.ofBijective _ ⟨hinj, hsurj⟩) (fun c : ↥(Ksub 2 n E) => χ c)]
  exact MulChar.sum_eq_zero_of_ne_one hχ

/-- **Lemma 1.7 (Hasse--Davenport) for `m = 2` in characteristic two**, `q = 2^n`: for a nontrivial
multiplicative character `χ` of `K = F_q` and any additive character `ψ` of `K`,
`g_E(χ ∘ N, ψ ∘ Tr) = -(g_K(χ, ψ))²`, where `E = F_{q²}`. -/
theorem hasse_davenport_two_even (hcard : Nat.card E = (2 ^ n) ^ 2)
    (χ : MulChar ↥(Ksub 2 n E) ℂ) (hχ : χ ≠ 1) (ψ : AddChar ↥(Ksub 2 n E) ℂ) :
    (∑ x : E, χ (normToK hcard x) * ψ (trToK hcard x))
      = - (∑ y : ↥(Ksub 2 n E), χ y * ψ y) ^ 2 := by
  classical
  obtain ⟨y₀, hy₀⟩ := exists_tr2_eq_one hcard
  -- the two inner sums
  set A : ↥(Ksub 2 n E) → ℂ := fun u =>
    ∑ x ∈ (Finset.univ : Finset E).filter (fun x : E => trToK hcard x = u),
      χ (normToK hcard x) with hA
  set B : ↥(Ksub 2 n E) → ℂ := fun u => ∑ y : ↥(Ksub 2 n E), χ y * χ (u - y) with hB
  -- Step 1: the `E`-side decomposed over the trace
  have hsplit : (∑ x : E, χ (normToK hcard x) * ψ (trToK hcard x))
      = ∑ u : ↥(Ksub 2 n E), ψ u * A u := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset E) (trToK hcard)
      (fun x => χ (normToK hcard x) * ψ (trToK hcard x))]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hA]
    have hconst : ∀ x ∈ (Finset.univ : Finset E).filter (fun x : E => trToK hcard x = u),
        χ (normToK hcard x) * ψ (trToK hcard x) = χ (normToK hcard x) * ψ u := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [hx]
    rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
    ring
  -- Step 2: the `K`-side: expand the square
  have hKsq : (∑ y : ↥(Ksub 2 n E), χ y * ψ y) ^ 2
      = ∑ u : ↥(Ksub 2 n E), ψ u * B u := by
    rw [sq, Finset.sum_mul_sum]
    have hstep : ∀ x : ↥(Ksub 2 n E),
        (∑ y : ↥(Ksub 2 n E), (χ x * ψ x) * (χ y * ψ y))
          = ∑ u : ↥(Ksub 2 n E), χ x * χ (u - x) * ψ u := by
      intro x
      have hpoint : ∀ y : ↥(Ksub 2 n E),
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
        exact ⟨u - x, Finset.mem_univ _, by abel⟩
      · intro y _
        show χ x * χ y * ψ (x + y) = χ x * χ ((x + y) - x) * ψ (x + y)
        rw [add_sub_cancel_left]
    rw [Finset.sum_congr rfl (fun x _ => hstep x), Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hB, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  -- Step 3: the `u ≠ 0` terms are opposite
  have hAne : ∀ u ∈ Finset.univ.filter (fun u : ↥(Ksub 2 n E) => u ≠ 0), A u = - B u := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    show (∑ x ∈ (Finset.univ : Finset E).filter (fun x : E => trToK hcard x = u),
        χ (normToK hcard x)) = - ∑ y : ↥(Ksub 2 n E), χ y * χ (u - y)
    rw [sum_E hcard χ hχ hy₀ u hu, sum_K χ hu]
  -- Step 4: both `u = 0` terms vanish
  have hA0 : A 0 = 0 := by
    show (∑ x ∈ (Finset.univ : Finset E).filter (fun x : E => trToK hcard x = 0),
        χ (normToK hcard x)) = 0
    rw [← sum_E_zero hcard χ]
    exact sum_chi_sq χ hχ
  have hB0 : B 0 = 0 := by
    show (∑ y : ↥(Ksub 2 n E), χ y * χ ((0 : ↥(Ksub 2 n E)) - y)) = 0
    rw [show (∑ y : ↥(Ksub 2 n E), χ y * χ ((0 : ↥(Ksub 2 n E)) - y))
        = ∑ c : ↥(Ksub 2 n E), χ (c * c) from by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [show (0 : ↥(Ksub 2 n E)) - y = -y from zero_sub y, CharTwo.neg_eq]
      exact (map_mul χ y y).symm]
    exact sum_chi_sq χ hχ
  -- Step 5: split both sums at `u = 0`
  have hsplitA : ∑ u : ↥(Ksub 2 n E), ψ u * A u
      = ψ 0 * A 0 + ∑ u ∈ Finset.univ.filter (fun u : ↥(Ksub 2 n E) => u ≠ 0), ψ u * A u := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ↥(Ksub 2 n E))
      (fun u : ↥(Ksub 2 n E) => u = 0) (fun u => ψ u * A u)
    rw [show (Finset.univ.filter (fun u : ↥(Ksub 2 n E) => u = 0)) = {0} from by
      ext u; simp] at h
    rw [Finset.sum_singleton] at h
    rw [← h]
  have hsplitB : ∑ u : ↥(Ksub 2 n E), ψ u * B u
      = ψ 0 * B 0 + ∑ u ∈ Finset.univ.filter (fun u : ↥(Ksub 2 n E) => u ≠ 0), ψ u * B u := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ↥(Ksub 2 n E))
      (fun u : ↥(Ksub 2 n E) => u = 0) (fun u => ψ u * B u)
    rw [show (Finset.univ.filter (fun u : ↥(Ksub 2 n E) => u = 0)) = {0} from by
      ext u; simp] at h
    rw [Finset.sum_singleton] at h
    rw [← h]
  have hneg : ∑ u ∈ Finset.univ.filter (fun u : ↥(Ksub 2 n E) => u ≠ 0), ψ u * A u
      = - ∑ u ∈ Finset.univ.filter (fun u : ↥(Ksub 2 n E) => u ≠ 0), ψ u * B u := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have h := hAne u hu
    rw [h]
    rw [mul_neg]
  -- Step 6: assemble
  have hSB : ∑ u ∈ Finset.univ.filter (fun u : ↥(Ksub 2 n E) => u ≠ 0), ψ u * B u
      = (∑ u : ↥(Ksub 2 n E), ψ u * B u) - ψ 0 * B 0 := by
    rw [hsplitB]
    ring
  rw [hsplit, hsplitA, hneg, hSB, ← hKsq, hA0, hB0]
  ring

end EvenFinal

end EvenMore

end SingerNorm
