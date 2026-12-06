import SingerNorm.Singer
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.Index

/-!
# The trace-zero counts

This file formalises item 2 of `records/THEOREM_11_SCOPE.md`: the size of the kernel of the relative
trace.  For a field `E` with `q ^ 3` elements (`q = p ^ n`) and `tr3 x = x + x ^ q + x ^ (q ^ 2)` the
three Frobenius conjugates of the trace `E → F_q`,

  `Nat.card {x : E // tr3 x = 0} = q ^ 2`.

The two uses in the paper are the instances `E = F_{s^6}`, `q = s^2` (giving `s^4` elements over
`L = F_{s^2}`) and `E = F_{s^3}`, `q = s` (giving `s^2` elements over `F_s`).

The argument is the additive form of Hilbert 90: the kernel of the trace is the image of
`z ↦ z ^ q - z`, whose kernel is the subfield `F_q`; the trace is `F_q`-linear onto `F_q`, so each
fibre is a coset of the kernel and `|ker| = |E| / q`.  Formally the size comes from an explicit
bijection `ker tr3 × F_q ≅ E`, `(k, a) ↦ k + a * w`, where `w` is any element with `tr3 w = 1`; the
existence of such a `w` is the statement that the trace does not vanish identically, i.e. that the
polynomial `X + X ^ q + X ^ (q ^ 2)` of degree `q ^ 2` cannot have all `q ^ 3` elements of `E` as
roots.
-/

namespace SingerNorm

open Finset

variable {p n : ℕ} {E : Type*}

section TraceZero

variable [Field E] [Fintype E] [Fact p.Prime] [CharP E p]

/-! ### The trace as an additive homomorphism -/

/-- The relative trace `tr3`, as an additive homomorphism `E →+ E`. -/
noncomputable def tr3Add : E →+ E where
  toFun := tr3 p n
  map_zero' := tr3_zero
  map_add' := tr3_add

@[simp] lemma tr3Add_apply (x : E) :
    tr3Add (p := p) (n := n) (E := E) x = tr3 p n x := rfl

/-- The subfield `F_q` as an additive subgroup has `q` elements. -/
theorem card_Kadd (hcard : Nat.card E = p ^ (3 * n)) :
    Nat.card ↥(Kadd (p := p) (n := n) (E := E)) = p ^ n := by
  have h : Nat.card ↥(Kadd (p := p) (n := n) (E := E)) = Nat.card (Kset p n E) :=
    Nat.card_congr
      { toFun := fun x => ⟨x.1, mem_Kset.mp (mem_Kadd.mp x.2)⟩
        invFun := fun x => ⟨x.1, mem_Kadd.mpr (mem_Kset.mpr x.2)⟩
        left_inv := fun x => by apply Subtype.ext; rfl
        right_inv := fun x => by apply Subtype.ext; rfl }
  rw [h]
  exact card_Kset hcard

/-- The base field has at least two elements: `|E| = q ^ 3` with `E` a field forces `q ≥ 2`. -/
lemma two_le_pow (hcard : Nat.card E = p ^ (3 * n)) : 2 ≤ p ^ n := by
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  have hq1 : 1 ≤ p ^ n := Nat.one_le_pow n p hp
  rcases lt_or_ge (p ^ n) 2 with h | h
  · exfalso
    have hle : p ^ n ≤ 1 := Nat.lt_succ_iff.mp (by simpa using h)
    have h1 : p ^ n = 1 := le_antisymm hle hq1
    have hq3 : Nat.card E = (p ^ n) ^ 3 := by rw [hcard, ← pow_mul]; congr 1; ring
    rw [h1] at hq3
    norm_num at hq3
    have hE2 : 2 ≤ Fintype.card E := Fintype.one_lt_card
    rw [hq3] at hE2
    norm_num at hE2
  · exact h

/-- `tr3` is not the zero map: the polynomial `X + X ^ q + X ^ (q ^ 2)` has degree `q ^ 2`, smaller
than the number of elements `q ^ 3` of `E`. -/
lemma exists_tr3_ne_zero (hcard : Nat.card E = p ^ (3 * n)) : ∃ x : E, tr3 p n x ≠ 0 := by
  classical
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  set q := p ^ n with hqdef
  have hq1 : 1 ≤ q := by rw [hqdef]; exact Nat.one_le_pow n p hp
  have hq3 : Nat.card E = q ^ 3 := by rw [hcard, hqdef, ← pow_mul]; congr 1; ring
  have hq2 : 2 ≤ q := by
    rw [hqdef]
    exact two_le_pow hcard
  have hpow : p ^ (2 * n) = q ^ 2 := by rw [hqdef, ← pow_mul]; congr 1; ring
  by_contra hcon
  push_neg at hcon
  set P : Polynomial E := Polynomial.X + Polynomial.X ^ q + Polynomial.X ^ (q ^ 2) with hPdef
  have heval : ∀ x : E, P.eval x = 0 := by
    intro x
    have hx : tr3 p n x = 0 := hcon x
    simpa [hPdef, tr3, hpow] using hx
  have hdeg : P.natDegree ≤ q ^ 2 := by
    have hX : (Polynomial.X : Polynomial E).natDegree = 1 := Polynomial.natDegree_X
    have hXq : (Polynomial.X ^ q : Polynomial E).natDegree = q := Polynomial.natDegree_X_pow _
    have hXq2 : (Polynomial.X ^ (q ^ 2) : Polynomial E).natDegree = q ^ 2 :=
      Polynomial.natDegree_X_pow _
    have h1 : (Polynomial.X + Polynomial.X ^ q : Polynomial E).natDegree ≤ q := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      rw [hX, hXq]
      exact max_le hq1 le_rfl
    have hqq : q ≤ q ^ 2 := by nlinarith
    rw [hPdef]
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    rw [hXq2]
    exact max_le (h1.trans hqq) le_rfl
  have hlt : P.natDegree < Nat.card E := by
    refine lt_of_le_of_lt hdeg ?_
    rw [hq3]
    calc q ^ 2 = q ^ 2 * 1 := (mul_one _).symm
      _ < q ^ 2 * q := by
          refine Nat.mul_lt_mul_of_pos_left ?_ (pow_pos (by omega : 0 < q) 2)
          omega
      _ = q ^ 3 := by ring
  have hPzero : P = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P Finset.univ
      (fun x _ => heval x) (by simpa using hlt)
  have hqne1 : q ^ 2 ≠ 1 := by nlinarith
  have hqne2 : q ^ 2 ≠ q := by nlinarith
  have hcoeff : P.coeff (q ^ 2) = 1 := by
    simp only [hPdef, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X]
    rw [if_neg (Ne.symm hqne1), if_neg hqne2]
    norm_num
  rw [hPzero] at hcoeff
  simp at hcoeff

/-- **The trace is onto the subfield.**  For every `a ∈ F_q` there is `x` with `tr3 x = a`. -/
theorem tr3_surjective_on_Kset (hcard : Nat.card E = p ^ (3 * n)) :
    ∀ a ∈ Kset p n E, ∃ x : E, tr3 p n x = a := by
  obtain ⟨t, ht⟩ := exists_tr3_ne_zero (p := p) (n := n) (E := E) hcard
  have htK : tr3 p n t ∈ Kset p n E := tr3_mem_Kset hcard t
  intro a ha
  refine ⟨a * (tr3 p n t)⁻¹ * t, ?_⟩
  rw [tr3_mul (mul_mem_Kset ha (inv_mem_Kset htK)) t, mul_assoc,
    inv_mul_cancel₀ ht, mul_one]

/-- An element of trace `1`, so that `ker tr3` splits off. -/
theorem exists_tr3_eq_one (hcard : Nat.card E = p ^ (3 * n)) : ∃ w : E, tr3 p n w = 1 := by
  have h1 : (1 : E) ∈ Kset p n E := one_mem_Kset
  obtain ⟨w, hw⟩ := tr3_surjective_on_Kset (p := p) (n := n) (E := E) hcard 1 h1
  exact ⟨w, hw⟩

/-- **The trace-zero count.**  A field with `q ^ 3` elements has exactly `q ^ 2` elements of relative
trace zero. -/
theorem card_ker_tr3 (hcard : Nat.card E = p ^ (3 * n)) :
    Nat.card {x : E // tr3 p n x = 0} = (p ^ n) ^ 2 := by
  classical
  obtain ⟨w, hw⟩ := exists_tr3_eq_one (p := p) (n := n) (E := E) hcard
  -- the explicit bijection `ker tr3 × F_q → E`, `(k, a) ↦ k + a * w`
  let f : {x : E // tr3 p n x = 0} × ↥(Kadd (p := p) (n := n) (E := E)) → E :=
    fun z => z.1.1 + z.2.1 * w
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨k₁, hk₁⟩, ⟨a₁, ha₁⟩⟩ ⟨⟨k₂, hk₂⟩, ⟨a₂, ha₂⟩⟩ heq
      simp only [f] at heq hk₁ hk₂ ha₁ ha₂
      have htr₁ : tr3 p n (k₁ + a₁ * w) = a₁ := by
        rw [tr3_add, hk₁, zero_add, tr3_mul ha₁ w, hw, mul_one]
      have htr₂ : tr3 p n (k₂ + a₂ * w) = a₂ := by
        rw [tr3_add, hk₂, zero_add, tr3_mul ha₂ w, hw, mul_one]
      have ha : a₁ = a₂ := by rw [← htr₁, ← htr₂, heq]
      have hk : k₁ = k₂ := by
        have h : k₁ + a₁ * w = k₂ + a₂ * w := heq
        rw [ha] at h
        exact add_right_cancel h
      exact Prod.ext (Subtype.ext hk) (Subtype.ext ha)
    · intro y
      refine ⟨⟨⟨y - tr3 p n y * w, ?_⟩, ⟨tr3 p n y, tr3_mem_Kset hcard y⟩⟩, ?_⟩
      · have hsub : tr3 p n (y - tr3 p n y * w)
            = tr3 p n y - tr3 p n (tr3 p n y * w) := by
          have h := map_sub (tr3Add (p := p) (n := n) (E := E)) y (tr3 p n y * w)
          simpa using h
        rw [hsub, tr3_mul (tr3_mem_Kset hcard y) w, hw, mul_one, sub_self]
      · simp only [f]
        abel
  have hcard' : Nat.card E
      = Nat.card ({x : E // tr3 p n x = 0} × ↥(Kadd (p := p) (n := n) (E := E))) :=
    Nat.card_congr (Equiv.ofBijective f hbij).symm
  rw [Nat.card_prod, card_Kadd hcard] at hcard'
  -- `|E| = q ^ 3` and `|ker| * q = q ^ 3`, so `|ker| = q ^ 2`
  have hq3 : Nat.card E = (p ^ n) ^ 3 := by
    rw [hcard, ← pow_mul]; congr 1; ring
  rw [hq3] at hcard'
  have hq0 : (p ^ n) ≠ 0 := pow_ne_zero n (Fact.out : Nat.Prime p).ne_zero
  have hqsq : (p ^ n) ^ 3 = (p ^ n) ^ 2 * p ^ n := by ring
  rw [hqsq] at hcard'
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq0) hcard'.symm

end TraceZero

section Levels

variable [Field E] [Fintype E] [Fact p.Prime] [CharP E p]

/-- **The `ℓ₁` level of the paper.**  For `E = F_{s^6}` (`s = p ^ m`) and the trace `E → L = F_{s^2}`
written out as `x + x ^ (s^2) + x ^ (s^4)`, exactly `s^4` elements have trace zero. -/
theorem card_trace_zero_E {m : ℕ} (hcard : Nat.card E = p ^ (6 * m)) :
    Nat.card {x : E // tr3 p (2 * m) x = 0} = (p ^ m) ^ 4 := by
  have h : Nat.card E = p ^ (3 * (2 * m)) := by rw [hcard]; congr 1; ring
  rw [card_ker_tr3 h]
  ring

/-- **The `B` level of the paper.**  For `K = F_{s^3}` (`s = p ^ m`) and the trace `K → F_s`
written out as `y + y ^ s + y ^ (s^2)`, exactly `s^2` elements have trace zero. -/
theorem card_trace_zero_K {m : ℕ} (hcard : Nat.card E = p ^ (3 * m)) :
    Nat.card {y : E // tr3 p m y = 0} = (p ^ m) ^ 2 :=
  card_ker_tr3 hcard

end Levels

section Units

variable [Field E] [Fintype E] [Fact p.Prime] [CharP E p]

/-- **The trace-zero units.**  Removing the zero element from the trace-zero set leaves `q ^ 2 - 1`
units — the `q - 1` copies of the line, before passing to `E^* / F_q^*`. -/
theorem card_traceZero_units (hcard : Nat.card E = p ^ (3 * n)) :
    Nat.card {u : Eˣ // tr3 p n (u : E) = 0} = (p ^ n) ^ 2 - 1 := by
  classical
  have hker := card_ker_tr3 (p := p) (n := n) (E := E) hcard
  have hopt : Nat.card (Option {u : Eˣ // tr3 p n (u : E) = 0})
      = Nat.card {x : E // tr3 p n x = 0} := by
    refine Nat.card_congr ?_
    let toFun : Option {u : Eˣ // tr3 p n (u : E) = 0} → {x : E // tr3 p n x = 0}
      | none => ⟨0, tr3_zero⟩
      | some u => ⟨(u.1 : E), u.2⟩
    let invFun : {x : E // tr3 p n x = 0} → Option {u : Eˣ // tr3 p n (u : E) = 0}
      | x => if h : (x : E) = 0 then none
             else some ⟨Units.mk0 x.1 h, by rw [Units.val_mk0]; exact x.2⟩
    refine ⟨toFun, invFun, ?_, ?_⟩
    · intro o
      cases o with
      | none => simp [toFun, invFun]
      | some u =>
        have hne : (u.1 : E) ≠ 0 := Units.ne_zero u.1
        show (if h : ((u.1 : E)) = 0 then none else _) = some u
        rw [dif_neg hne]
        congr 1
        exact Subtype.ext (Units.ext rfl)
    · intro x
      by_cases h : (x : E) = 0
      · show toFun (if h : (x : E) = 0 then none else _) = x
        rw [dif_pos h]
        apply Subtype.ext
        show (0 : E) = (x : E)
        exact h.symm
      · show toFun (if h : (x : E) = 0 then none else _) = x
        rw [dif_neg h]
        apply Subtype.ext
        exact Units.val_mk0 h
  have hopt2 : Nat.card (Option {u : Eˣ // tr3 p n (u : E) = 0})
      = Nat.card {u : Eˣ // tr3 p n (u : E) = 0} + 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]
  rw [hopt2] at hopt
  have hpos : 1 ≤ (p ^ n) ^ 2 := Nat.one_le_pow 2 (p ^ n)
    (pow_pos (Fact.out : Nat.Prime p).pos n)
  omega

end Units

section Orbits

variable [Field E] [Fintype E] [DecidableEq E] [Fact p.Prime] [CharP E p]

/-- The units of the subfield `F_q`, `q = p ^ n`, have `q - 1` elements. -/
theorem card_unitsPow_cube (hcard : Nat.card E = p ^ (3 * n)) :
    Nat.card ↥(unitsPow (E := E) p n) = p ^ n - 1 := by
  classical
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

/-- The type of trace-zero units. -/
abbrev TraceZeroUnits (p n : ℕ) (E : Type*) [Field E] : Type _ :=
  {u : Eˣ // tr3 p n ((u : E)) = 0}

omit [DecidableEq E] in
/-- Multiplication by an element of `F_q^*` preserves the trace-zero units. -/
def traceZeroSmul : ↥(unitsPow (E := E) p n) → TraceZeroUnits p n E → TraceZeroUnits p n E :=
  fun h u => ⟨h.1 * u.1, by
    have hK : ((h.1 : Eˣ) : E) ∈ Kset p n E := by
      rw [mem_Kset]
      exact mem_unitsPow.mp h.2
    have h1 : tr3 p n (((h.1 * u.1 : Eˣ) : E)) = ((h.1 : Eˣ) : E) * tr3 p n ((u.1 : E)) := by
      rw [Units.val_mul]
      exact tr3_mul hK ((u.1 : E))
    rw [h1, u.2, mul_zero]⟩

/-- The multiplicative action of the subfield units `F_q^*` on the trace-zero units. -/
instance traceZeroMulAction : MulAction ↥(unitsPow (E := E) p n) (TraceZeroUnits p n E) where
  smul := traceZeroSmul
  one_smul := by
    intro u
    apply Subtype.ext
    show (1 : Eˣ) * u.1 = u.1
    rw [one_mul]
  mul_smul := by
    intro h₁ h₂ u
    apply Subtype.ext
    show ((h₁.1 * h₂.1) * u.1 : Eˣ) = h₁.1 * (h₂.1 * u.1)
    rw [mul_assoc]

/-- **The trace-zero units are `q - 1` copies of the line.**  The subgroup `F_q^*` of `E^*` acts
freely on the `q ^ 2 - 1` trace-zero units, so they fall into `q + 1` orbits --- the points of the
line `ℓ₁` of the paper. -/
theorem card_traceZero_orbits (hcard : Nat.card E = p ^ (3 * n)) :
    Nat.card (MulAction.orbitRel.Quotient ↥(unitsPow (E := E) p n) (TraceZeroUnits p n E)) =
      p ^ n + 1 := by
  classical
  have hS : Nat.card (TraceZeroUnits p n E) = (p ^ n) ^ 2 - 1 := card_traceZero_units hcard
  have hH : Fintype.card ↥(unitsPow (E := E) p n) = p ^ n - 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact card_unitsPow_cube hcard
  -- only the identity fixes anything
  have hfix : ∀ g : ↥(unitsPow (E := E) p n), g ≠ 1 →
      Fintype.card (MulAction.fixedBy (TraceZeroUnits p n E) g) = 0 := by
    intro g hg
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun x => ?_⟩
    have hx : g • x.1 = x.1 := x.2
    have hx' : g.1 * x.1.1 = x.1.1 := congrArg Subtype.val hx
    have hxE : ((g.1 : Eˣ) : E) * ((x.1.1 : Eˣ) : E) = ((x.1.1 : Eˣ) : E) := by
      have := congrArg (fun u : Eˣ => (u : E)) hx'
      simpa using this
    have hg1E : ((g.1 : Eˣ) : E) = 1 := by
      have h2 : ((g.1 : Eˣ) : E) * ((x.1.1 : Eˣ) : E) = 1 * ((x.1.1 : Eˣ) : E) := by
        rw [hxE, one_mul]
      exact mul_right_cancel₀ (Units.ne_zero x.1.1) h2
    exact hg (Subtype.ext (Units.ext hg1E))
  have hburnside := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    ↥(unitsPow (E := E) p n) (TraceZeroUnits p n E)
  have hsum : (∑ g : ↥(unitsPow (E := E) p n),
      Fintype.card (MulAction.fixedBy (TraceZeroUnits p n E) g))
      = Fintype.card (MulAction.fixedBy (TraceZeroUnits p n E) (1 : ↥(unitsPow (E := E) p n))) := by
    refine Finset.sum_eq_single (1 : ↥(unitsPow (E := E) p n)) ?_ ?_
    · intro b _ hb
      exact hfix b hb
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hone : Fintype.card (MulAction.fixedBy (TraceZeroUnits p n E) (1 : ↥(unitsPow (E := E) p n)))
      = Nat.card (TraceZeroUnits p n E) := by
    have hcard : Fintype.card (MulAction.fixedBy (TraceZeroUnits p n E)
        (1 : ↥(unitsPow (E := E) p n))) = Fintype.card (TraceZeroUnits p n E) :=
      Fintype.card_congr
        { toFun := fun x => x.1
          invFun := fun x => ⟨x, by simp⟩
          left_inv := fun x => by apply Subtype.ext; rfl
          right_inv := fun x => rfl }
    rw [hcard, Nat.card_eq_fintype_card]
  rw [hsum] at hburnside
  rw [hone, hS, hH] at hburnside
  -- `(q ^ 2 - 1) = (q + 1) * (q - 1)`
  have hq1 : 1 ≤ p ^ n := Nat.one_le_pow n p (Fact.out : Nat.Prime p).pos
  have hfac : (p ^ n) ^ 2 - 1 = (p ^ n + 1) * (p ^ n - 1) := by
    have h := Nat.sq_sub_sq (p ^ n) 1
    simpa using h
  rw [hfac] at hburnside
  have hq2 := two_le_pow (n := n) (p := p) (E := E) hcard
  have hpos : 0 < p ^ n - 1 := by omega
  rw [Nat.card_eq_fintype_card]
  exact Nat.eq_of_mul_eq_mul_right hpos hburnside.symm

end Orbits

section Line

variable [Field E] [Fintype E] [DecidableEq E] [Fact p.Prime] [CharP E p]

/-- **The line of Theorem 1.1 has `s ^ 2 + 1` points.**  At the paper's parameters (`E = F_{s^6}`,
`s = p ^ m`, `q = s ^ 2`), the `F_{s^2}^*`-classes of trace-zero units number `s ^ 2 + 1`. -/
theorem card_line_E {m : ℕ} (hcard : Nat.card E = p ^ (6 * m)) [DecidableEq E] :
    Nat.card (MulAction.orbitRel.Quotient ↥(unitsPow (E := E) p (2 * m))
      (TraceZeroUnits p (2 * m) E)) = p ^ (2 * m) + 1 := by
  have h : Nat.card E = p ^ (3 * (2 * m)) := by rw [hcard]; congr 1; ring
  exact card_traceZero_orbits h

end Line
