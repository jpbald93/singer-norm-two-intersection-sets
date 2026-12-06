import SingerNorm.Coefficients
import SingerNorm.HasseDavenport

/-!
# The Gauss-sum identity of Theorem 1.1

`ℓ₁` is the trace-zero line of `PG(2,s²)`, `B` the trace-zero line of `PG(2,s)`, and both carry a
character of the scalar field; the proof of Theorem 1.1 ends with

  `ψ(ν(ℓ₁)) = Σ_{x ∈ ℓ₁} χ(x) = g_E/s² = −g_K²/s² = −ψ(B)²`.

This file proves that chain.  The two divisions by `q − 1` are `sum_orbits_eq_card_mul` (the sum over
a line of a character trivial on the scalar field is the sum over the trace-zero units divided by
`q − 1`), the Gauss sums come from `Singer.lean`, and the middle link is `HasseDavenport.lean`'s
`hasse_davenport_two` applied to the quadratic extension `E/K`.
-/

namespace SingerNorm

open scoped Classical

section KsubCard

variable {p m : ℕ} {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Fact p.Prime] [CharP E p]

/-- `(p ^ m) ^ 3 = p ^ (3 * m)`. -/
theorem pow_three {p m : ℕ} : (p ^ m) ^ 3 = p ^ (3 * m) := by
  rw [← pow_mul, Nat.mul_comm]

/-- The units of `K = F_{s^3}` inside `E = F_{s^6}`, seen as the `F_s`-fixed units of `E`. -/
def ksubUnitsEquiv (p m : ℕ) (E : Type*) [Field E] [Fintype E] [DecidableEq E]
    [Fact p.Prime] [CharP E p] :
    (Ksub p (3 * m) E)ˣ ≃ ↥(unitsPow (E := E) (p ^ m) 3) where
  toFun u := ⟨Units.map (Subfield.subtype (Ksub p (3 * m) E)).toMonoidHom u, by
    rw [mem_unitsPow, pow_three]
    exact u.1.2⟩
  invFun v := by
    refine Units.mk0 (⟨(v.1 : E), ?_⟩ : Ksub p (3 * m) E) ?_
    · rw [mem_Ksub, ← pow_three]
      exact mem_unitsPow.mp v.2
    · intro h
      exact Units.ne_zero v.1 (congrArg Subtype.val h)
  left_inv u := by
    ext
    rfl
  right_inv v := by
    ext
    rfl

/-- **The fixed field `F_{s^3}` inside `E = F_{s^6}` has `s^3` elements.** -/
theorem card_Ksub_cubic (hcard : Nat.card E = p ^ (6 * m)) :
    Nat.card (Ksub p (3 * m) E) = p ^ (3 * m) := by
  classical
  have hcard' : Nat.card E = (p ^ m) ^ 6 := by
    rw [hcard, ← pow_mul, Nat.mul_comm m 6]
  have hs : 1 ≤ p ^ m := Nat.one_le_pow m p (Fact.out : Nat.Prime p).pos
  have hU : Nat.card ↥(unitsPow (E := E) (p ^ m) 3) = (p ^ m) ^ 3 - 1 :=
    card_unitsPow (E := E) (p ^ m) hs hcard' (k := 3) (by norm_num)
  have hucard : Nat.card (Ksub p (3 * m) E)ˣ = (p ^ m) ^ 3 - 1 := by
    rw [Nat.card_congr (ksubUnitsEquiv p m E), hU]
  have h := Nat.card_eq_card_units_add_one (α := (Ksub p (3 * m) E))
  rw [hucard] at h
  rw [h, pow_three]
  have hpos : 1 ≤ p ^ (3 * m) := Nat.one_le_pow (3 * m) p (Fact.out : Nat.Prime p).pos
  omega

end KsubCard


section Free
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p n : ℕ} [Fact p.Prime] [CharP F p]

omit [DecidableEq F] in
/-- **The action of `F_q^*` on the trace-zero units is free.** -/
theorem smul_eq_self_imp_one {g : ↥(unitsPow (E := F) p n)} {x : TraceZeroUnits p n F}
    (h : g • x = x) : g = 1 := by
  have hx : g.1 * x.1 = x.1 := congrArg Subtype.val h
  have h1 : g.1 = 1 := mul_right_cancel (show g.1 * x.1 = 1 * x.1 by rw [hx, one_mul])
  exact Subtype.ext h1

/-- **An orbit has `q − 1` elements.** -/
theorem card_orbit (hcard : Nat.card F = p ^ (3 * n)) (x : TraceZeroUnits p n F) :
    (Finset.univ.filter (fun y : TraceZeroUnits p n F =>
      MulAction.orbitRel ↥(unitsPow (E := F) p n) (TraceZeroUnits p n F) y x)).card = p ^ n - 1 := by
  classical
  have hcardU : Nat.card ↥(unitsPow (E := F) p n) = p ^ n - 1 := card_unitsPow_cube hcard
  have hset : (Finset.univ.filter (fun y : TraceZeroUnits p n F =>
      MulAction.orbitRel ↥(unitsPow (E := F) p n) (TraceZeroUnits p n F) y x))
      = Finset.univ.image (fun g : ↥(unitsPow (E := F) p n) => g • x) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      rw [MulAction.orbitRel_apply] at h
      obtain ⟨c, hc⟩ := h
      exact ⟨c, hc.symm ▸ rfl⟩
    · rintro ⟨g, -, rfl⟩
      exact ⟨g, rfl⟩
  rw [hset, Finset.card_image_of_injective]
  · rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hcardU
  · intro g₁ g₂ hg
    have : g₁ • x = g₂ • x := hg
    have h2 : (g₁⁻¹ * g₂) • x = x := by
      rw [mul_smul, ← this, inv_smul_smul]
    have h3 : g₁⁻¹ * g₂ = 1 := smul_eq_self_imp_one h2
    calc g₁ = g₁ * (g₁⁻¹ * g₂) := by rw [h3, mul_one]
      _ = g₂ := by group

end Free

section Division
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p n : ℕ} [Fact p.Prime] [CharP F p]

/-- **Division by `q − 1`.**  A function on the trace-zero units that is constant on the orbits of
`F_q^*` sums to `q − 1` times its sum over the `q + 1` classes of the line. -/
theorem sum_traceZero_eq_card_mul (hcard : Nat.card F = p ^ (3 * n))
    (f : TraceZeroUnits p n F → ℂ)
    (hinv : ∀ (g : ↥(unitsPow (E := F) p n)) (x : TraceZeroUnits p n F), f (g • x) = f x) :
    ∑ x, f x = ((p ^ n - 1 : ℕ) : ℂ) *
      ∑ q : MulAction.orbitRel.Quotient ↥(unitsPow (E := F) p n) (TraceZeroUnits p n F),
        f (Quotient.out q) := by
  classical
  set Q := MulAction.orbitRel.Quotient ↥(unitsPow (E := F) p n) (TraceZeroUnits p n F) with hQ
  have hmaps : ∀ x ∈ (Finset.univ : Finset (TraceZeroUnits p n F)),
      (⟦x⟧ : Q) ∈ (Finset.univ : Finset Q) := fun _ _ => Finset.mem_univ _
  have hfib : ∀ q : Q, (Finset.univ.filter (fun x : TraceZeroUnits p n F => (⟦x⟧ : Q) = q)).card
      = p ^ n - 1 := by
    intro q
    have hset : (Finset.univ.filter (fun x : TraceZeroUnits p n F => (⟦x⟧ : Q) = q))
        = (Finset.univ.filter (fun y : TraceZeroUnits p n F =>
            MulAction.orbitRel ↥(unitsPow (E := F) p n) (TraceZeroUnits p n F) y
              (Quotient.out q))) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Quotient.mk_eq_iff_out
    rw [hset]
    exact card_orbit hcard _
  have hinner : ∀ q : Q,
      ∑ x ∈ Finset.univ.filter (fun x : TraceZeroUnits p n F => (⟦x⟧ : Q) = q), f x
        = ((p ^ n - 1 : ℕ) : ℂ) * f (Quotient.out q) := by
    intro q
    have hconst : ∀ x ∈ Finset.univ.filter (fun x : TraceZeroUnits p n F => (⟦x⟧ : Q) = q),
        f x = f (Quotient.out q) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hrel : MulAction.orbitRel ↥(unitsPow (E := F) p n) (TraceZeroUnits p n F) x
          (Quotient.out q) := Quotient.mk_eq_iff_out.mp hx
      rw [MulAction.orbitRel_apply] at hrel
      obtain ⟨c, hc⟩ := hrel
      rw [← hc, hinv]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfib q, nsmul_eq_mul]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun x => f x), Finset.mul_sum]
  exact Finset.sum_congr rfl (fun q _ => hinner q)

end Division

section GaussDiv
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p n : ℕ} [Fact p.Prime] [CharP F p]

/-- **The sum over the trace-zero elements of `F` is the sum over the trace-zero units.** -/
theorem sum_traceZero_indicator (χ : MulChar F ℂ) :
    (∑ x : F, (if tr3 p n x = 0 then χ x else 0)) = ∑ u : TraceZeroUnits p n F, χ (u.1 : F) := by
  classical
  have hfilter : (∑ x : F, (if tr3 p n x = 0 then χ x else 0))
      = ∑ x ∈ Finset.univ.filter (fun x : F => tr3 p n x = 0), χ x := by
    rw [Finset.sum_filter]
  rw [hfilter]
  have hmem0 : (0 : F) ∈ Finset.univ.filter (fun x : F => tr3 p n x = 0) := by
    simp [tr3_zero]
  rw [← Finset.sum_erase_add (Finset.univ.filter (fun x : F => tr3 p n x = 0))
    (fun x => χ x) hmem0, MulChar.map_zero, add_zero]
  refine Finset.sum_bij'
    (fun x hx => ⟨Units.mk0 x (by
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hx.1), by
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Units.val_mk0]
      exact hx.2⟩)
    (fun u _ => (u.1 : F))
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_univ]
  · intro u _
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Units.ne_zero u.1, u.2⟩
  · intro x hx
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Units.val_mk0 hx.1
  · intro u _
    exact Subtype.ext (Units.ext rfl)
  · intro x hx
    rfl

/-- **The sum over the line is the Gauss sum divided by `q`.**  Lemma 1.6 with the division by
`q − 1`: the sum of a nontrivial character of `F^*`, trivial on `F_q^*`, over the `q + 1` classes of
the trace-zero line is `g_F(χ,ψ)/q`. -/
theorem sum_orbits_eq_gauss_div (hcard : Nat.card F = p ^ (3 * n))
    (χ : MulChar F ℂ) (ψ : AddChar F ℂ)
    (hψfac : ∀ y : F, ψ (tr3 p n y) = ψ y)
    (hψK : ∃ d ∈ Kset p n F, ψ d ≠ 1)
    (hχ : χ ≠ 1)
    (hχK : ∀ c ∈ Kset p n F, c ≠ 0 → χ c = 1) :
    ∑ q : MulAction.orbitRel.Quotient ↥(unitsPow (E := F) p n) (TraceZeroUnits p n F),
        χ ((Quotient.out q : TraceZeroUnits p n F).1 : F)
      = gauss χ ψ / ((p ^ n : ℕ) : ℂ) := by
  classical
  have hsing := singer_sum (p := p) (n := n) (E := F) hcard χ ψ hψfac hψK hχ hχK
  -- the singer sum is over the trace-zero elements
  rw [sum_traceZero_indicator (p := p) (n := n) (F := F) χ] at hsing
  -- the division by `q - 1`
  have hinv : ∀ (g : ↥(unitsPow (E := F) p n)) (x : TraceZeroUnits p n F),
      χ (((g • x : TraceZeroUnits p n F).1 : F)) = χ (x.1 : F) := by
    intro g x
    have hval : ((g • x : TraceZeroUnits p n F).1 : F) = (g.1 : F) * (x.1 : F) := rfl
    rw [hval, map_mul, hχK (g.1 : F) g.2 (Units.ne_zero g.1), one_mul]
  have hdiv := sum_traceZero_eq_card_mul (p := p) (n := n) (F := F) hcard
    (fun x : TraceZeroUnits p n F => χ (x.1 : F)) hinv
  -- combine
  have hq : ((p ^ n : ℕ) : ℂ) ≠ 0 := by
    have hp : 0 < p ^ n := pow_pos (Fact.out : Nat.Prime p).pos n
    exact_mod_cast hp.ne'
  have hcast : (((p ^ n - 1 : ℕ)) : ℂ) = ((p ^ n : ℕ) : ℂ) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow n p (Fact.out : Nat.Prime p).pos), Nat.cast_one]
  have hqm1 : (((p ^ n : ℕ) : ℂ) - 1) ≠ 0 := by
    rw [← hcast]
    have h2 : 2 ≤ p ^ n := two_le_pow (n := n) (p := p) (E := F) hcard
    have h0 : 0 < p ^ n - 1 := by omega
    exact_mod_cast h0.ne'
  have h1 : (((p ^ n : ℕ) : ℂ) - 1)
      * ∑ q : MulAction.orbitRel.Quotient ↥(unitsPow (E := F) p n) (TraceZeroUnits p n F),
          χ ((Quotient.out q : TraceZeroUnits p n F).1 : F)
      = ∑ x : TraceZeroUnits p n F, χ (x.1 : F) := by
    rw [← hcast, ← hdiv]
  have hmain : (((p ^ n : ℕ) : ℂ) - 1)
      * ∑ q : MulAction.orbitRel.Quotient ↥(unitsPow (E := F) p n) (TraceZeroUnits p n F),
          χ ((Quotient.out q : TraceZeroUnits p n F).1 : F)
      = (((p ^ n : ℕ) : ℂ) - 1) * (gauss χ ψ / ((p ^ n : ℕ) : ℂ)) := by
    rw [h1, hsing]
    ring
  exact mul_left_cancel₀ hqm1 hmain

end GaussDiv

section Paper
variable {E : Type*} [Field E] [Fintype E] [DecidableEq E] {p m : ℕ} [Fact p.Prime] [CharP E p]

/-- **The `B` level.**  `K = F_{s^3}` inside `E = F_{s^6}`, `s = p^m`: the sum of a nontrivial
character of `K^*`, trivial on `F_s^*`, over the `s + 1` classes of the line `B` is `g_K/s`. -/
theorem sum_line_K (hcard : Nat.card E = p ^ (6 * m))
    (χ : MulChar ↥(Ksub p (3 * m) E) ℂ) (ψ : AddChar ↥(Ksub p (3 * m) E) ℂ)
    (hψfac : ∀ y : ↥(Ksub p (3 * m) E), ψ (tr3 p m y) = ψ y)
    (hψK : ∃ d ∈ Kset p m ↥(Ksub p (3 * m) E), ψ d ≠ 1)
    (hχ : χ ≠ 1)
    (hχK : ∀ c ∈ Kset p m ↥(Ksub p (3 * m) E), c ≠ 0 → χ c = 1) :
    ∑ q : MulAction.orbitRel.Quotient
        ↥(unitsPow (E := ↥(Ksub p (3 * m) E)) p m)
        (TraceZeroUnits p m ↥(Ksub p (3 * m) E)),
        χ ((Quotient.out q : TraceZeroUnits p m ↥(Ksub p (3 * m) E)).1 : ↥(Ksub p (3 * m) E))
      = gauss χ ψ / ((p ^ m : ℕ) : ℂ) :=
  sum_orbits_eq_gauss_div (card_Ksub_cubic hcard) χ ψ hψfac hψK hχ hχK

/-- **The `ℓ₁` level.**  The sum of a nontrivial character of `E^*`, trivial on `F_{s^2}^*`, over the
`s^2 + 1` classes of the line `ℓ₁` is `g_E/s^2`. -/
theorem sum_line_E (hcard : Nat.card E = p ^ (6 * m))
    (χ : MulChar E ℂ) (ψ : AddChar E ℂ)
    (hψfac : ∀ y : E, ψ (tr3 p (2 * m) y) = ψ y)
    (hψK : ∃ d ∈ Kset p (2 * m) E, ψ d ≠ 1)
    (hχ : χ ≠ 1)
    (hχK : ∀ c ∈ Kset p (2 * m) E, c ≠ 0 → χ c = 1) :
    ∑ q : MulAction.orbitRel.Quotient ↥(unitsPow (E := E) p (2 * m))
        (TraceZeroUnits p (2 * m) E),
        χ ((Quotient.out q : TraceZeroUnits p (2 * m) E).1 : E)
      = gauss χ ψ / ((p ^ (2 * m) : ℕ) : ℂ) := by
  have hc : Nat.card E = p ^ (3 * (2 * m)) := by rw [hcard]; congr 1; ring
  exact sum_orbits_eq_gauss_div hc χ ψ hψfac hψK hχ hχK

/-- **The identity of the proof of Theorem 1.1, assembled.**  The sum over the line `ℓ₁` of a
character of `E^*` equals minus the square of the sum over the line `B` of a character of `K^*`,
once the two are the two ends of the Gauss-sum chain: the two divisions by `q − 1`
(`sum_line_E`, `sum_line_K`) and Hasse--Davenport `g_E = −g_K²` between the matched characters. -/
theorem line_sum_identity (hcard : Nat.card E = p ^ (6 * m))
    (χE : MulChar E ℂ) (ψE : AddChar E ℂ)
    (χ : MulChar ↥(Ksub p (3 * m) E) ℂ) (ψ : AddChar ↥(Ksub p (3 * m) E) ℂ)
    (hψfacE : ∀ y : E, ψE (tr3 p (2 * m) y) = ψE y)
    (hψKE : ∃ d ∈ Kset p (2 * m) E, ψE d ≠ 1)
    (hχE : χE ≠ 1)
    (hχKE : ∀ c ∈ Kset p (2 * m) E, c ≠ 0 → χE c = 1)
    (hψfac : ∀ y : ↥(Ksub p (3 * m) E), ψ (tr3 p m y) = ψ y)
    (hψK : ∃ d ∈ Kset p m ↥(Ksub p (3 * m) E), ψ d ≠ 1)
    (hχ : χ ≠ 1)
    (hχK : ∀ c ∈ Kset p m ↥(Ksub p (3 * m) E), c ≠ 0 → χ c = 1)
    (hdh : gauss χE ψE = - (gauss χ ψ) ^ 2) :
    (∑ q : MulAction.orbitRel.Quotient ↥(unitsPow (E := E) p (2 * m))
        (TraceZeroUnits p (2 * m) E),
        χE ((Quotient.out q : TraceZeroUnits p (2 * m) E).1 : E))
      = - (∑ q : MulAction.orbitRel.Quotient
          ↥(unitsPow (E := ↥(Ksub p (3 * m) E)) p m)
          (TraceZeroUnits p m ↥(Ksub p (3 * m) E)),
          χ ((Quotient.out q : TraceZeroUnits p m ↥(Ksub p (3 * m) E)).1
            : ↥(Ksub p (3 * m) E))) ^ 2 := by
  have hE := sum_line_E (p := p) (m := m) (E := E) hcard χE ψE hψfacE hψKE hχE hχKE
  have hK := sum_line_K (p := p) (m := m) (E := E) hcard χ ψ hψfac hψK hχ hχK
  rw [hE, hK, hdh]
  have hs : ((p ^ m : ℕ) : ℂ) ≠ 0 := by
    have hp : 0 < p ^ m := pow_pos (Fact.out : Nat.Prime p).pos m
    exact_mod_cast hp.ne'
  have hss : ((p ^ (2 * m) : ℕ) : ℂ) ≠ 0 := by
    have hp : 0 < p ^ (2 * m) := pow_pos (Fact.out : Nat.Prime p).pos (2 * m)
    exact_mod_cast hp.ne'
  have h2 : ((p ^ (2 * m) : ℕ) : ℂ) = (((p ^ m : ℕ)) : ℂ) * ((p ^ m : ℕ) : ℂ) := by
    have hnat : p ^ (2 * m) = p ^ m * p ^ m := by
      rw [← pow_two, ← pow_mul, Nat.mul_comm]
    rw [hnat]
    push_cast
    ring
  rw [h2, div_pow, pow_two, pow_two]
  ring

end Paper

end SingerNorm
