import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-!
# The norm map `PG(2, s^2) -> PG(2, s)`: the arithmetic core of Lemma 1.5

`E` is the field `F_{s^6}`.  The points of `PG(2, s^2)` are `Eˣ / Lˣ` with `L = F_{s^2}`, and the map
`ν` is induced by `x ↦ x ^ (s^3 + 1)`, the relative norm `E -> F_{s^3}`.  The subgroups `Aunits`,
`Lunits`, `Kunits` are the units of the subfields of orders `s`, `s^2`, `s^3`, encoded as the fixed
points of `x ↦ x ^ (s^k)`.

No cardinality of `E` is assumed except where a lemma takes it as an explicit hypothesis (`hcard`).
-/

namespace SingerNorm

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]

/-- Units of `E` fixed by `x ↦ x ^ (s ^ k)`; for `k = 1, 2, 3` these are the units of the subfields
of orders `s`, `s^2`, `s^3`. -/
def unitsPow (s k : ℕ) : Subgroup Eˣ where
  carrier := {x | (x : E) ^ (s ^ k) = x}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Units.val_mul] at *
    rw [mul_pow, ha, hb]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    rw [Units.val_inv_eq_inv_val, inv_pow, ha]

omit [Fintype E] [DecidableEq E] in
@[simp] lemma mem_unitsPow {s k : ℕ} {x : Eˣ} :
    x ∈ unitsPow (E := E) s k ↔ (x : E) ^ (s ^ k) = x := Iff.rfl

/-- The scalar field `F_s`, as units of `E`. -/
abbrev Aunits (s : ℕ) : Subgroup Eˣ := unitsPow (E := E) s 1

/-- The field `F_{s^2}`, as units of `E`. -/
abbrev Lunits (s : ℕ) : Subgroup Eˣ := unitsPow (E := E) s 2

/-- The field `F_{s^3}`, as units of `E`. -/
abbrev Kunits (s : ℕ) : Subgroup Eˣ := unitsPow (E := E) s 3

omit [Fintype E] [DecidableEq E] in
/-- `F_s^* ⊆ F_{s^3}^*`. -/
lemma Aunits_le_Kunits (s : ℕ) : Aunits (E := E) s ≤ Kunits (E := E) s := by
  intro x hx
  rw [mem_unitsPow] at hx ⊢
  simp only [pow_one] at hx
  have h2 : (x : E) ^ (s ^ 2) = x := by rw [pow_two, pow_mul, hx, hx]
  rw [show s ^ 3 = s ^ 2 * s by ring, pow_mul, h2, hx]

/-- The relative norm `x ↦ x ^ (s^3 + 1)`, as an endomorphism of `Eˣ`. -/
def nu (s : ℕ) : Eˣ →* Eˣ := powMonoidHom (s ^ 3 + 1)

omit [Fintype E] [DecidableEq E] in
@[simp] lemma nu_apply {s : ℕ} (x : Eˣ) : nu (E := E) s x = x ^ (s ^ 3 + 1) := rfl

/-- The norm of a unit lies in `F_{s^3}`, when `E = F_{s^6}`. -/
lemma nu_mem_Kunits {s : ℕ} (hs : 1 ≤ s) (hcard : Nat.card E = s ^ 6) (x : Eˣ) :
    nu (E := E) s x ∈ Kunits (E := E) s := by
  rw [mem_unitsPow, nu_apply]
  push_cast
  have hcardu : Fintype.card Eˣ = s ^ 6 - 1 := by
    rw [Fintype.card_eq_nat_card, Nat.card_units, hcard]
  have hunit : (x : E) ^ (s ^ 6 - 1) = 1 := by
    have h : x ^ (s ^ 6 - 1) = 1 := by simpa [hcardu] using pow_card_eq_one (x := x)
    simpa using congrArg (fun u : Eˣ => (u : E)) h
  have hpos : 0 < s ^ 6 := by positivity
  have hx : (x : E) ^ (s ^ 6) = x := by
    rw [show s ^ 6 = s ^ 6 - 1 + 1 by omega, pow_succ, hunit, one_mul]
  calc ((x : E) ^ (s ^ 3 + 1)) ^ (s ^ 3)
      = (x : E) ^ ((s ^ 3 + 1) * s ^ 3) := by rw [pow_mul]
    _ = (x : E) ^ (s ^ 6 + s ^ 3) := by
        rw [show (s ^ 3 + 1) * s ^ 3 = s ^ 6 + s ^ 3 by ring]
    _ = (x : E) ^ (s ^ 6) * (x : E) ^ (s ^ 3) := by rw [pow_add]
    _ = (x : E) * (x : E) ^ (s ^ 3) := by rw [hx]
    _ = (x : E) ^ (s ^ 3 + 1) := (pow_succ' (x : E) (s ^ 3)).symm

omit [Fintype E] [DecidableEq E] in
/-- The norm of a unit of `F_{s^2}` lies in `F_s`. -/
lemma nu_mem_Aunits_of_mem_Lunits {s : ℕ} {x : Eˣ}
    (hx : x ∈ Lunits (E := E) s) : nu (E := E) s x ∈ Aunits (E := E) s := by
  rw [mem_unitsPow, nu_apply]
  push_cast
  simp only [pow_one]
  rw [mem_unitsPow] at hx
  have hx' : (x : E) ^ (s * s) = x := by
    rw [← pow_two]; exact hx
  have h3 : (x : E) ^ (s ^ 3) = (x : E) ^ s := by
    rw [show s ^ 3 = s ^ 2 * s by ring, pow_mul, hx]
  have h4 : (x : E) ^ (s ^ 3 + 1) = (x : E) ^ (s + 1) := by rw [pow_add, pow_add, h3]
  rw [h4]
  calc ((x : E) ^ (s + 1)) ^ s = (x : E) ^ ((s + 1) * s) := by rw [pow_mul]
    _ = (x : E) ^ (s * s + s) := by rw [show (s + 1) * s = s * s + s by ring]
    _ = (x : E) ^ (s * s) * (x : E) ^ s := by rw [pow_add]
    _ = (x : E) * (x : E) ^ s := by rw [hx']
    _ = (x : E) ^ (s + 1) := by rw [pow_succ, mul_comm]


/-- The induced map `G = E^* / L^* -> A = E^* / F^*`: the map `ν` of Lemma 1.5. -/
def nuBar (s : ℕ) : (Eˣ ⧸ Lunits (E := E) s) →* (Eˣ ⧸ Aunits (E := E) s) :=
  QuotientGroup.map _ _ (nu (E := E) s) (fun _ hx => nu_mem_Aunits_of_mem_Lunits hx)

omit [Fintype E] [DecidableEq E] in
@[simp] lemma nuBar_mk (s : ℕ) (x : Eˣ) :
    nuBar (E := E) s (QuotientGroup.mk x) = QuotientGroup.mk (nu (E := E) s x) := rfl

/-- `H`, the kernel of `ν`: the subgroup of order `s^2 - s + 1` of the paper. -/
def H (s : ℕ) : Subgroup (Eˣ ⧸ Lunits (E := E) s) := (nuBar (E := E) s).ker

omit [Fintype E] [DecidableEq E] in
/-- A class lies in `H` exactly when the norm of a representative lies in `F_s`. -/
lemma mem_H_iff {s : ℕ} {x : Eˣ} :
    QuotientGroup.mk x ∈ H (E := E) s ↔ nu (E := E) s x ∈ Aunits (E := E) s := by
  rw [H, MonoidHom.mem_ker, nuBar_mk]
  exact QuotientGroup.eq_one_iff _


omit [Fintype E] [DecidableEq E] in
/-- **The orbits of `H` are the fibres of `ν`**: a class is in the fibre over `x` exactly when it is
`x` times an element of the kernel. -/
lemma mem_fibre_iff {s : ℕ} (x : Eˣ) (y : Eˣ ⧸ Lunits (E := E) s) :
    nuBar (E := E) s y = nuBar (E := E) s (QuotientGroup.mk x) ↔
      ∃ h ∈ H (E := E) s, y = QuotientGroup.mk x * h := by
  constructor
  · intro hy
    induction y using QuotientGroup.induction_on with
    | _ z =>
      refine ⟨QuotientGroup.mk (x⁻¹ * z), ?_, ?_⟩
      · rw [mem_H_iff]
        have h1 : (nu (E := E) s x)⁻¹ * nu (E := E) s z ∈ Aunits (E := E) s := by
          rw [← QuotientGroup.eq]
          simpa [eq_comm] using hy
        simpa [map_mul, map_inv] using h1
      · rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_cancel_left]
  · rintro ⟨h, hh, rfl⟩
    induction h using QuotientGroup.induction_on with
    | _ w =>
      have hw : nu (E := E) s w ∈ Aunits (E := E) s := mem_H_iff.mp hh
      rw [← QuotientGroup.mk_mul, nuBar_mk, nuBar_mk]
      rw [QuotientGroup.eq, map_mul]
      have key : ((nu (E := E) s x * nu (E := E) s w)⁻¹ * nu (E := E) s x)
          = (nu (E := E) s w)⁻¹ := by group
      rw [key]
      exact (Aunits (E := E) s).inv_mem hw


section Counting

variable {G : Type*} [CommGroup G] [Fintype G] [IsCyclic G] [DecidableEq G]

/-- **The number of `n`-th roots of unity in a cyclic group.** Mathlib has only the inequality
`IsCyclic.card_pow_eq_one_le`; the exact count is the gcd, because an element satisfies `x ^ n = 1`
exactly when its order divides `n`, and a cyclic group has `φ d` elements of each order `d`. -/
theorem card_pow_eq_one_eq_gcd (n : ℕ) :
    (Finset.univ.filter (fun x : G => x ^ n = 1)).card = Nat.gcd n (Fintype.card G) := by
  classical
  set g := Nat.gcd n (Fintype.card G) with hg
  have hg0 : g ≠ 0 := (Nat.gcd_pos_of_pos_right n Fintype.card_pos).ne'
  have h1 : (Finset.univ.filter (fun x : G => x ^ n = 1))
      = Finset.univ.filter (fun x : G => orderOf x ∣ g) := by
    refine Finset.filter_congr ?_
    intro x _
    rw [hg, Nat.dvd_gcd_iff, orderOf_dvd_iff_pow_eq_one]
    exact ⟨fun h => ⟨h, orderOf_dvd_card⟩, fun h => h.1⟩
  have h2 : (Finset.univ.filter (fun x : G => orderOf x ∣ g))
      = g.divisors.biUnion (fun d => Finset.univ.filter (fun x : G => orderOf x = d)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Nat.mem_divisors]
    exact ⟨fun h => ⟨orderOf x, ⟨h, hg0⟩, rfl⟩, by rintro ⟨d, ⟨hd, _⟩, rfl⟩; exact hd⟩
  rw [h1, h2, Finset.card_biUnion]
  · trans ∑ d ∈ g.divisors, d.totient
    · refine Finset.sum_congr rfl ?_
      intro d hd
      rw [Nat.mem_divisors] at hd
      exact IsCyclic.card_orderOf_eq_totient (Nat.dvd_trans hd.1 (Nat.gcd_dvd_right n _))
    · exact Nat.sum_totient g
  · intro d hd d' hd' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter] at hx hx'
    exact hne (hx.2.symm.trans hx'.2)

end Counting


section Cardinality

/-- `|E^*| = s^6 - 1`. -/
theorem card_units (s : ℕ) (hcard : Nat.card E = s ^ 6) :
    Fintype.card Eˣ = s ^ 6 - 1 := by
  rw [Fintype.card_eq_nat_card, Nat.card_units, hcard]

/-- The `n`-th roots of unity in `E^*` number `gcd n (s^6-1)`. -/
theorem card_roots (s : ℕ) (hcard : Nat.card E = s ^ 6) (n : ℕ) :
    (Finset.univ.filter (fun x : Eˣ => x ^ n = 1)).card = Nat.gcd n (s ^ 6 - 1) := by
  rw [card_pow_eq_one_eq_gcd (G := Eˣ), card_units s hcard]

omit [DecidableEq E] in
/-- **The three field cardinalities**: the units fixed by `x ↦ x ^ (s^k)` number `s^k - 1`. -/
theorem card_unitsPow (s : ℕ) (hs : 1 ≤ s) (hcard : Nat.card E = s ^ 6) {k : ℕ} (hk : k ∣ 6) :
    Nat.card (unitsPow (E := E) s k) = s ^ k - 1 := by
  classical
  have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hk (by norm_num)
  have hpos : 0 < s ^ k := pow_pos (by omega) k
  have key : ∀ x : Eˣ, x ∈ unitsPow (E := E) s k ↔ x ^ (s ^ k - 1) = 1 := by
    intro x
    rw [mem_unitsPow]
    constructor
    · intro h
      have hx : x ^ (s ^ k) = x := by ext; simpa using h
      have h1 : x ^ (s ^ k - 1) * x = 1 * x := by
        rw [pow_sub_one_mul hpos.ne', hx, one_mul]
      exact mul_right_cancel h1
    · intro h
      have hx : x ^ (s ^ k) = 1 * x := by
        rw [← pow_sub_one_mul hpos.ne', h, one_mul]
      calc (x : E) ^ (s ^ k) = ((x ^ (s ^ k) : Eˣ) : E) := by
            rw [Units.val_pow_eq_pow_val]
        _ = ((1 * x : Eˣ) : E) := by rw [hx]
        _ = (x : E) := by simp
  have hsub : Nat.card (unitsPow (E := E) s k)
      = (Finset.univ.filter (fun x : Eˣ => x ^ (s ^ k - 1) = 1)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    exact Finset.filter_congr (fun x _ => key x)
  rw [hsub, card_roots s hcard]
  exact Nat.gcd_eq_left (Nat.pow_sub_one_dvd_pow_sub_one s hk)

end Cardinality


/-- The preimage of `F_s^*` under the norm: the units whose norm lands in the scalar field. -/
def P (s : ℕ) : Subgroup Eˣ := (Aunits (E := E) s).comap (nu (E := E) s)

omit [Fintype E] [DecidableEq E] in
@[simp] lemma mem_P {s : ℕ} {x : Eˣ} :
    x ∈ P (E := E) s ↔ nu (E := E) s x ∈ Aunits (E := E) s := Iff.rfl

omit [Fintype E] [DecidableEq E] in
lemma Lunits_le_P (s : ℕ) : Lunits (E := E) s ≤ P (E := E) s :=
  fun _ hx => nu_mem_Aunits_of_mem_Lunits hx

section Kernel

lemma arith_mul (s : ℕ) (hs : 1 ≤ s) :
    (s ^ 3 + 1) * (s - 1) * (s ^ 2 + s + 1) = s ^ 6 - 1 := by
  have hs3 : 1 ≤ s ^ 3 := one_le_pow₀ hs
  have hs6 : 1 ≤ s ^ 6 := one_le_pow₀ hs
  have key : (((s ^ 3 + 1) * (s - 1) * (s ^ 2 + s + 1) : ℕ) : ℤ) = ((s ^ 6 - 1 : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hs3, Nat.cast_sub hs, Nat.cast_sub hs6]
    ring
  exact_mod_cast key

lemma arith_two (s : ℕ) (hs : 1 ≤ s) :
    (s ^ 2 - 1) * (s ^ 2 - s + 1) = (s ^ 3 + 1) * (s - 1) := by
  have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ hs
  have hs3 : 1 ≤ s ^ 3 := one_le_pow₀ hs
  have hle : s ≤ s ^ 2 := by nlinarith
  have key : (((s ^ 2 - 1) * (s ^ 2 - s + 1) : ℕ) : ℤ) = (((s ^ 3 + 1) * (s - 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hs2, Nat.cast_sub hle, Nat.cast_sub hs3, Nat.cast_sub hs]
    ring
  exact_mod_cast key

omit [DecidableEq E] in
/-- **`|P| = (s^3+1)(s-1)`**: the preimage of the scalar field under the norm is the set of roots of
`x ^ ((s^3+1)(s-1)) = 1`. -/
theorem card_P (s : ℕ) (hs : 1 ≤ s) (hcard : Nat.card E = s ^ 6) :
    Nat.card (P (E := E) s) = (s ^ 3 + 1) * (s - 1) := by
  classical
  have hsp : (s - 1) + 1 = s := Nat.sub_add_cancel hs
  have hidx : (s ^ 3 + 1) * s = (s ^ 3 + 1) * (s - 1) + (s ^ 3 + 1) := by
    calc (s ^ 3 + 1) * s = (s ^ 3 + 1) * ((s - 1) + 1) := by rw [hsp]
      _ = (s ^ 3 + 1) * (s - 1) + (s ^ 3 + 1) * 1 := by rw [Nat.mul_add]
      _ = (s ^ 3 + 1) * (s - 1) + (s ^ 3 + 1) := by rw [mul_one]
  have key : ∀ x : Eˣ, x ∈ P (E := E) s ↔ (x : E) ^ ((s ^ 3 + 1) * (s - 1)) = 1 := by
    intro x
    rw [mem_P, mem_unitsPow, pow_one, nu_apply, Units.val_pow_eq_pow_val]
    constructor
    · intro h
      have h2 : (x : E) ^ ((s ^ 3 + 1) * (s - 1)) * (x : E) ^ (s ^ 3 + 1)
          = (x : E) ^ (s ^ 3 + 1) := by
        rw [← pow_add, ← hidx, pow_mul]
        exact h
      exact mul_right_cancel₀ (pow_ne_zero (s ^ 3 + 1) x.ne_zero) (by simpa using h2)
    · intro h
      rw [← pow_mul, hidx, pow_add, h, one_mul]
  have hsub : Nat.card (P (E := E) s)
      = (Finset.univ.filter (fun x : Eˣ => x ^ ((s ^ 3 + 1) * (s - 1)) = 1)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    refine Finset.filter_congr (fun x _ => ?_)
    rw [key x, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
  rw [hsub, card_roots s hcard]
  exact Nat.gcd_eq_left ⟨s ^ 2 + s + 1, (arith_mul s hs).symm⟩

omit [DecidableEq E] in
/-- `H` is the image of `P` in `G`, so `|P| = |H| · |F_{s^2}^*|`. -/
theorem card_H_mul (s : ℕ) :
    Nat.card (H (E := E) s) * Nat.card (Lunits (E := E) s) = Nat.card (P (E := E) s) := by
  classical
  have hH : H (E := E) s = (P (E := E) s).map (QuotientGroup.mk' (Lunits (E := E) s)) := by
    ext q
    induction q using QuotientGroup.induction_on with
    | _ x =>
      rw [H, MonoidHom.mem_ker, nuBar_mk, QuotientGroup.eq_one_iff, Subgroup.mem_map]
      constructor
      · intro hx
        exact ⟨x, hx, rfl⟩
      · rintro ⟨y, hy, hyx⟩
        have hmem : y⁻¹ * x ∈ Lunits (E := E) s := by
          rw [← QuotientGroup.eq]; exact hyx
        have hnu : nu (E := E) s (y⁻¹ * x) ∈ Aunits (E := E) s :=
          nu_mem_Aunits_of_mem_Lunits hmem
        have heq : x = y * (y⁻¹ * x) := by group
        rw [heq, map_mul]
        exact (Aunits (E := E) s).mul_mem hy hnu
  set φ : P (E := E) s →* (Eˣ ⧸ Lunits (E := E) s) :=
    (QuotientGroup.mk' (Lunits (E := E) s)).comp (P (E := E) s).subtype with hφ
  have hker : φ.ker = (Lunits (E := E) s).subgroupOf (P (E := E) s) := by
    ext x
    simp [hφ, MonoidHom.mem_ker, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  have hrange : φ.range = H (E := E) s := by
    rw [hH]
    ext y
    rw [MonoidHom.mem_range, Subgroup.mem_map]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  have hsubcard : Nat.card ((Lunits (E := E) s).subgroupOf (P (E := E) s))
      = Nat.card (Lunits (E := E) s) := by
    refine Nat.card_congr ?_
    exact
      { toFun := fun x => ⟨(x : P (E := E) s).1, x.2⟩
        invFun := fun y => ⟨⟨y.1, Lunits_le_P s y.2⟩, y.2⟩
        left_inv := by intro x; ext; rfl
        right_inv := by intro y; ext; rfl }
  calc Nat.card (H (E := E) s) * Nat.card (Lunits (E := E) s)
      = Nat.card φ.range * Nat.card φ.ker := by rw [hrange, hker, hsubcard]
    _ = Nat.card (P (E := E) s ⧸ φ.ker) * Nat.card φ.ker := by
          rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv]
    _ = Nat.card (P (E := E) s) := (Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker).symm

omit [DecidableEq E] in
/-- **`|H| = s^2 - s + 1`** — the order of the Singer subgroup acting on `PG(2, s)`. -/
theorem card_H (s : ℕ) (hs : 2 ≤ s) (hcard : Nat.card E = s ^ 6) :
    Nat.card (H (E := E) s) = s ^ 2 - s + 1 := by
  have hs1 : 1 ≤ s := le_trans (by norm_num) hs
  have hL : Nat.card (Lunits (E := E) s) = s ^ 2 - 1 :=
    card_unitsPow s hs1 hcard (k := 2) (by norm_num)
  have h1 : Nat.card (H (E := E) s) * (s ^ 2 - 1) = (s ^ 2 - 1) * (s ^ 2 - s + 1) := by
    calc Nat.card (H (E := E) s) * (s ^ 2 - 1)
        = Nat.card (H (E := E) s) * Nat.card (Lunits (E := E) s) := by rw [hL]
      _ = Nat.card (P (E := E) s) := card_H_mul s
      _ = (s ^ 3 + 1) * (s - 1) := card_P s hs1 hcard
      _ = (s ^ 2 - 1) * (s ^ 2 - s + 1) := (arith_two s hs1).symm
  have hpos : 0 < s ^ 2 - 1 := by
    have h2 : 2 ≤ s ^ 2 := le_trans hs (Nat.le_self_pow (by norm_num) s)
    omega
  exact Nat.mul_right_cancel (m := s ^ 2 - 1) hpos (by rw [h1, mul_comm])

end Kernel

end SingerNorm
