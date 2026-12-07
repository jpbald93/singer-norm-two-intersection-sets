import SingerNorm.Transport
import SingerNorm.Coefficients
import SingerNorm.Instantiation

/-!
# The transport of `ν(ℓ₁)` from `Z[E^*/F_s^*]` to `Z[K^*/F_s^*]`

The norm image of a line lives on the `E`-side group `E^*/F_s^*`; Theorem 1.1 states it in the group
ring of `K^*/F_s^*`, where `B·B` and `2A − B·B` live.  This file carries the coefficient function
across.

For a character `ψ` of `K^*/F_s^*`, `chiField ψ` is the multiplicative character of `K` that is
trivial on `F_s^*` (`chiField_apply_unit`: the value on a unit is `ψ` of its class).  `normClass` is
the class of the norm of a unit, in `K^*/F_s^*`, and `transCoeff` is the fibre-count function of the
norm classes of the `s² + 1` points of `ℓ₁`.  Its character sums are the line sums of
`chiTransport (chiField ψ)`, which `line_sum_identity_transport` computes as `−(ψ(B))²`; the
augmentation is `s² + 1 = 2|A| − |B|²`.  Fourier inversion at `K^*/F_s^*` (`eq_twoAminusBB`) then
identifies `transCoeff` with `2A − B·B`: the group-ring identity of Theorem 1.1 for `ℓ₁`.
-/

namespace SingerNorm

open scoped Classical

section TransportLine

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E] {p m : ℕ} [Fact p.Prime] [CharP E p]

/-! ## The character of `K` attached to a character of `K^*/F_s^*` -/

/-- **A character of `K^*/F_s^*` read on `K`**: the value at `y ≠ 0` is `ψ` of the class of `y`. -/
noncomputable def chiField
    (ψ : MulChar ((↥(Ksub p (3 * m) E))ˣ ⧸ unitsPow (E := ↥(Ksub p (3 * m) E)) p m) ℂ) :
    MulChar ↥(Ksub p (3 * m) E) ℂ where
  toFun y := if h : y = 0 then 0 else ψ (QuotientGroup.mk (Units.mk0 y h))
  map_one' := by
    have h1 : (1 : ↥(Ksub p (3 * m) E)) ≠ 0 := one_ne_zero
    rw [dif_neg h1]
    have hu : Units.mk0 (1 : ↥(Ksub p (3 * m) E)) h1 = 1 := Units.ext rfl
    rw [hu]
    simpa using map_one ψ
  map_mul' y z := by
    by_cases hy : y = 0
    · rw [hy, zero_mul, dif_pos rfl]
      simp
    by_cases hz : z = 0
    · rw [hz, mul_zero, dif_pos rfl]
      simp
    have hyz : y * z ≠ 0 := mul_ne_zero hy hz
    rw [dif_neg hy, dif_neg hz, dif_neg hyz]
    have hu : Units.mk0 (y * z) hyz = Units.mk0 y hy * Units.mk0 z hz := Units.ext rfl
    rw [hu]
    simpa using map_mul ψ ((Units.mk0 y hy : (↥(Ksub p (3 * m) E))ˣ) : ↥(Ksub p (3 * m) E))
      ((Units.mk0 z hz : (↥(Ksub p (3 * m) E))ˣ) : ↥(Ksub p (3 * m) E))
  map_nonunit' y hy := by
    have h0 : y = 0 := by
      by_contra h
      exact hy (isUnit_iff_ne_zero.mpr h)
    rw [dif_pos h0]

lemma chiField_apply_unit
    (ψ : MulChar ((↥(Ksub p (3 * m) E))ˣ ⧸ unitsPow (E := ↥(Ksub p (3 * m) E)) p m) ℂ)
    (u : (↥(Ksub p (3 * m) E))ˣ) :
    chiField (p := p) (m := m) (E := E) ψ (u : ↥(Ksub p (3 * m) E))
      = ψ (QuotientGroup.mk u) := by
  have hu : (u : ↥(Ksub p (3 * m) E)) ≠ 0 := Units.ne_zero u
  show (if h : (u : ↥(Ksub p (3 * m) E)) = 0 then 0
      else ψ (QuotientGroup.mk (Units.mk0 (u : ↥(Ksub p (3 * m) E)) h)))
    = ψ (QuotientGroup.mk u)
  rw [dif_neg hu]
  have h : Units.mk0 (u : ↥(Ksub p (3 * m) E)) hu = u := Units.ext rfl
  rw [h]

lemma chiField_trivial
    (ψ : MulChar ((↥(Ksub p (3 * m) E))ˣ ⧸ unitsPow (E := ↥(Ksub p (3 * m) E)) p m) ℂ)
    {c : ↥(Ksub p (3 * m) E)} (hc : c ∈ Kset p m ↥(Ksub p (3 * m) E)) (hc0 : c ≠ 0) :
    chiField (p := p) (m := m) (E := E) ψ c = 1 := by
  have hmem : (Units.mk0 c hc0 : (↥(Ksub p (3 * m) E))ˣ)
      ∈ unitsPow (E := ↥(Ksub p (3 * m) E)) p m := by
    rw [mem_unitsPow]
    simpa using mem_Kset.mp hc
  have hv := chiField_apply_unit (p := p) (m := m) (E := E) ψ (Units.mk0 c hc0)
  have h1 : (QuotientGroup.mk (Units.mk0 c hc0)
      : (↥(Ksub p (3 * m) E))ˣ ⧸ unitsPow (E := ↥(Ksub p (3 * m) E)) p m) = 1 :=
    (QuotientGroup.eq_one_iff (Units.mk0 c hc0)).mpr hmem
  rw [Units.val_mk0, h1, map_one] at hv
  exact hv

lemma chiField_ne_one
    (ψ : MulChar ((↥(Ksub p (3 * m) E))ˣ ⧸ unitsPow (E := ↥(Ksub p (3 * m) E)) p m) ℂ)
    (hψ : ψ ≠ 1) : chiField (p := p) (m := m) (E := E) ψ ≠ 1 := by
  intro h
  obtain ⟨a, ha⟩ := MulChar.ne_one_iff.mp hψ
  obtain ⟨u, hu⟩ := Quotient.exists_rep (a : (↥(Ksub p (3 * m) E))ˣ
    ⧸ unitsPow (E := ↥(Ksub p (3 * m) E)) p m)
  have hv : chiField (p := p) (m := m) (E := E) ψ (u : ↥(Ksub p (3 * m) E)) = 1 := by
    rw [h]
    exact MulChar.one_apply (isUnit_iff_ne_zero.mpr (Units.ne_zero u))
  rw [chiField_apply_unit] at hv
  have hv' : ψ (a : (↥(Ksub p (3 * m) E))ˣ
      ⧸ unitsPow (E := ↥(Ksub p (3 * m) E)) p m) = 1 := by
    rw [← hu]
    exact hv
  exact ha hv'

/-! ## The norm class and the transported coefficient function -/

/-- `N x` as an element of `K = F_{s^3}`. -/
def normElement (hcard : Nat.card E = p ^ (6 * m)) (x : Eˣ) : ↥(Ksub p (3 * m) E) :=
  ⟨(nu (E := E) (p ^ m) x : E), by
    rw [mem_Ksub, nu_apply]
    have hs : 1 ≤ p ^ m := Nat.one_le_pow _ _ (Fact.out : Nat.Prime p).pos
    have h6 : Nat.card E = (p ^ m) ^ 6 := by
      rw [hcard, show 6 * m = m * 6 by ring, pow_mul]
    have hmem := nu_mem_Kunits (E := E) hs h6 x
    rw [mem_unitsPow] at hmem
    rw [show p ^ (3 * m) = (p ^ m) ^ 3 by rw [← pow_mul]; congr 1; ring]
    exact hmem⟩

/-- **The class of the norm, in `K^*/F_s^*`.** -/
noncomputable def normClass (hcard : Nat.card E = p ^ (6 * m)) (x : Eˣ) :
    (↥(Ksub p (3 * m) E))ˣ ⧸ unitsPow (E := ↥(Ksub p (3 * m) E)) p m :=
  QuotientGroup.mk (Units.mk0 (normElement (p := p) (m := m) hcard x) (by
    intro h
    exact Units.ne_zero (nu (E := E) (p ^ m) x) (congrArg Subtype.val h)))

lemma chiField_normClass
    (ψ : MulChar ((↥(Ksub p (3 * m) E))ˣ ⧸ unitsPow (E := ↥(Ksub p (3 * m) E)) p m) ℂ)
    (hcard : Nat.card E = p ^ (6 * m)) (x : Eˣ) :
    ψ (normClass (p := p) (m := m) hcard x)
      = chiField (p := p) (m := m) (E := E) ψ (normElement (p := p) (m := m) hcard x) := by
  have hne : normElement (p := p) (m := m) hcard x ≠ 0 := by
    intro h
    exact Units.ne_zero (nu (E := E) (p ^ m) x) (congrArg Subtype.val h)
  have hval : chiField (p := p) (m := m) (E := E) ψ (normElement (p := p) (m := m) hcard x)
      = ψ (QuotientGroup.mk (Units.mk0 (normElement (p := p) (m := m) hcard x) hne)) := by
    have h := chiField_apply_unit (p := p) (m := m) (E := E) ψ
      (Units.mk0 (normElement (p := p) (m := m) hcard x) hne)
    rwa [Units.val_mk0] at h
  rw [hval, normClass]

/-- The value of the norm element is `normE` on the ambient field. -/
lemma normElement_val (hcard : Nat.card E = p ^ (6 * m)) (x : Eˣ) :
    ((normElement (p := p) (m := m) hcard x : ↥(Ksub p (3 * m) E)) : E)
      = normE (p := p) (m := m) (x : E) := by
  show (nu (E := E) (p ^ m) x : E) = normE (p := p) (m := m) (x : E)
  simp only [nu_apply, normE, Units.val_pow_eq_pow_val]
  rw [show (p ^ m) ^ 3 = p ^ (3 * m) by rw [← pow_mul]; congr 1; ring]

/-- **The transported coefficient function**: the number of points of `ℓ₁` whose norm class is `a`. -/
noncomputable def transCoeff (hcard : Nat.card E = p ^ (6 * m)) :
    ((↥(Ksub p (3 * m) E))ˣ ⧸ unitsPow (E := ↥(Ksub p (3 * m) E)) p m) → ℤ :=
  fun a => (((Finset.univ : Finset (MulAction.orbitRel.Quotient ↥(unitsPow (E := E) p (2 * m)) (TraceZeroUnits p (2 * m) E))).filter
    (fun q => normClass (p := p) (m := m) hcard (Quotient.out q).1 = a)).card : ℤ)

/-! ## Its character sums -/

lemma transCoeff_char (hcard : Nat.card E = p ^ (6 * m))
    (ψ : MulChar ((↥(Ksub p (3 * m) E))ˣ ⧸ unitsPow (E := ↥(Ksub p (3 * m) E)) p m) ℂ) :
    ∑ a, ((transCoeff (p := p) (m := m) hcard a : ℤ) : ℂ) * ψ a
      = ∑ q : MulAction.orbitRel.Quotient ↥(unitsPow (E := E) p (2 * m)) (TraceZeroUnits p (2 * m) E),
          ψ (normClass (p := p) (m := m) hcard (Quotient.out q).1) := by
  classical
  have hstep : ∀ a, ((transCoeff (p := p) (m := m) hcard a : ℤ) : ℂ) * ψ a
      = ∑ q ∈ (Finset.univ : Finset (MulAction.orbitRel.Quotient ↥(unitsPow (E := E) p (2 * m)) (TraceZeroUnits p (2 * m) E))).filter
          (fun q => normClass (p := p) (m := m) hcard (Quotient.out q).1 = a),
          ψ (normClass (p := p) (m := m) hcard (Quotient.out q).1) := by
    intro a
    have hcard' : ((transCoeff (p := p) (m := m) hcard a : ℤ) : ℂ)
        = (((Finset.univ : Finset (MulAction.orbitRel.Quotient ↥(unitsPow (E := E) p (2 * m)) (TraceZeroUnits p (2 * m) E))).filter
            (fun q => normClass (p := p) (m := m) hcard (Quotient.out q).1 = a)).card : ℂ) := rfl
    rw [hcard',
      Finset.sum_congr rfl (fun q hq => by rw [(Finset.mem_filter.mp hq).2]),
      Finset.sum_const, nsmul_eq_mul]
  calc ∑ a, ((transCoeff (p := p) (m := m) hcard a : ℤ) : ℂ) * ψ a
      = ∑ a ∈ (Finset.univ : Finset (MulAction.orbitRel.Quotient ↥(unitsPow (E := E) p (2 * m)) (TraceZeroUnits p (2 * m) E))).image
          (fun q => normClass (p := p) (m := m) hcard (Quotient.out q).1),
          ((transCoeff (p := p) (m := m) hcard a : ℤ) : ℂ) * ψ a := by
        refine Eq.symm (Finset.sum_subset (Finset.subset_univ _) ?_)
        intro a _ ha
        have hempty : (Finset.univ : Finset (MulAction.orbitRel.Quotient ↥(unitsPow (E := E) p (2 * m)) (TraceZeroUnits p (2 * m) E))).filter
            (fun q => normClass (p := p) (m := m) hcard (Quotient.out q).1 = a) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro q _ hqa
          exact ha (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, hqa⟩)
        have hzero : transCoeff (p := p) (m := m) hcard a = 0 := by
          unfold transCoeff
          simp [hempty]
        rw [hzero]
        simp
    _ = ∑ a ∈ (Finset.univ : Finset (MulAction.orbitRel.Quotient ↥(unitsPow (E := E) p (2 * m)) (TraceZeroUnits p (2 * m) E))).image
          (fun q => normClass (p := p) (m := m) hcard (Quotient.out q).1),
          ∑ q ∈ (Finset.univ : Finset (MulAction.orbitRel.Quotient ↥(unitsPow (E := E) p (2 * m)) (TraceZeroUnits p (2 * m) E))).filter
            (fun q => normClass (p := p) (m := m) hcard (Quotient.out q).1 = a),
            ψ (normClass (p := p) (m := m) hcard (Quotient.out q).1) :=
        Finset.sum_congr rfl (fun a _ => hstep a)
    _ = ∑ q : MulAction.orbitRel.Quotient ↥(unitsPow (E := E) p (2 * m)) (TraceZeroUnits p (2 * m) E), ψ (normClass (p := p) (m := m) hcard (Quotient.out q).1) :=
        Finset.sum_fiberwise_of_maps_to
          (t := (Finset.univ : Finset (MulAction.orbitRel.Quotient ↥(unitsPow (E := E) p (2 * m)) (TraceZeroUnits p (2 * m) E))).image
            (fun q => normClass (p := p) (m := m) hcard (Quotient.out q).1))
          (fun q _ => Finset.mem_image_of_mem _ (Finset.mem_univ q))
          (fun q => ψ (normClass (p := p) (m := m) hcard (Quotient.out q).1))

/-! ## The character sums of the transported coefficient function -/

/-- The pointwise matching: the value of `ψ` on the norm class of `x` is the transported character
`chiTransport (chiField ψ)` at `x`. -/
lemma normClass_chiTransport
    (ψ : MulChar ((↥(Ksub p (3 * m) E))ˣ ⧸ unitsPow (E := ↥(Ksub p (3 * m) E)) p m) ℂ)
    (hcard : Nat.card E = p ^ (6 * m)) (x : Eˣ) :
    ψ (normClass (p := p) (m := m) hcard x)
      = chiTransport (p := p) (m := m) hcard
          (chiField (p := p) (m := m) (E := E) ψ) (x : E) := by
  rw [chiField_normClass, chiTransport_apply]
  congr 1
  exact Subtype.ext (normElement_val (p := p) (m := m) hcard x)

/-- **The sum over `B`**: the sum of `ψ` over the classes of `B` is the sum of `chiField ψ` over the
`s + 1` trace-zero orbits of `K`. -/
lemma lineB_sum (hcard : Nat.card E = p ^ (6 * m))
    (ψ : MulChar ((↥(Ksub p (3 * m) E))ˣ ⧸ unitsPow (E := ↥(Ksub p (3 * m) E)) p m) ℂ) :
    ∑ y ∈ lineB p m ↥(Ksub p (3 * m) E), ψ y
      = ∑ q : MulAction.orbitRel.Quotient
          ↥(unitsPow (E := ↥(Ksub p (3 * m) E)) p m)
          (TraceZeroUnits p m ↥(Ksub p (3 * m) E)),
          chiField (p := p) (m := m) (E := E) ψ
            ((Quotient.out q : TraceZeroUnits p m ↥(Ksub p (3 * m) E)).1
              : ↥(Ksub p (3 * m) E)) := by
  classical
  have hinj : Set.InjOn (fun q : MulAction.orbitRel.Quotient
        ↥(unitsPow (E := ↥(Ksub p (3 * m) E)) p m)
        (TraceZeroUnits p m ↥(Ksub p (3 * m) E)) =>
      (QuotientGroup.mk' (unitsPow (E := ↥(Ksub p (3 * m) E)) p m))
        ((Quotient.out q : TraceZeroUnits p m ↥(Ksub p (3 * m) E)).1))
      ↑(Finset.univ : Finset (MulAction.orbitRel.Quotient
        ↥(unitsPow (E := ↥(Ksub p (3 * m) E)) p m)
        (TraceZeroUnits p m ↥(Ksub p (3 * m) E)))) := by
    intro q₁ _ q₂ _ hq
    have hrel := orbit_eq_of_mk_eq (p := p) (m := m) (K := ↥(Ksub p (3 * m) E)) hq
    have hthis : (⟦Quotient.out q₁⟧ : MulAction.orbitRel.Quotient
        ↥(unitsPow (E := ↥(Ksub p (3 * m) E)) p m)
        (TraceZeroUnits p m ↥(Ksub p (3 * m) E))) = ⟦Quotient.out q₂⟧ := Quotient.sound hrel
    exact (Quotient.out_eq q₁).symm.trans (hthis.trans (Quotient.out_eq q₂))
  rw [lineB, Finset.sum_image (f := ψ) (g := fun q : MulAction.orbitRel.Quotient
        ↥(unitsPow (E := ↥(Ksub p (3 * m) E)) p m)
        (TraceZeroUnits p m ↥(Ksub p (3 * m) E)) =>
      (QuotientGroup.mk' (unitsPow (E := ↥(Ksub p (3 * m) E)) p m))
        ((Quotient.out q : TraceZeroUnits p m ↥(Ksub p (3 * m) E)).1)) hinj]
  refine Finset.sum_congr rfl fun q _ => ?_
  exact (chiField_apply_unit (p := p) (m := m) (E := E) ψ
    ((Quotient.out q : TraceZeroUnits p m ↥(Ksub p (3 * m) E)).1)).symm

/-- **The character sums of the transported coefficient function.**  At every nontrivial character
`ψ` of `K^*/F_s^*` they are `−(ψ(B))²` — the character values of `2A − B·B`. -/
theorem transCoeff_char_twoAminusBB (hcard : Nat.card E = p ^ (6 * m)) (hp2 : p ≠ 2)
    (ψ : MulChar ((↥(Ksub p (3 * m) E))ˣ ⧸ unitsPow (E := ↥(Ksub p (3 * m) E)) p m) ℂ)
    (hψ : ψ ≠ 1)
    (ψa : AddChar ↥(Ksub p (3 * m) E) ℂ) (hψa : ψa ≠ 0)
    (hψf : FactorsThroughTrace (p := p) (n := m) (E := ↥(Ksub p (3 * m) E))
      (card_Ksub_cubic hcard) ψa) :
    ∑ a, ((transCoeff (p := p) (m := m) hcard a : ℤ) : ℂ) * ψ a
      = - (∑ y ∈ lineB p m ↥(Ksub p (3 * m) E), ψ y) ^ 2 := by
  have hχ : chiField (p := p) (m := m) (E := E) ψ ≠ 1 := chiField_ne_one ψ hψ
  have hχK : ∀ c ∈ Kset p m ↥(Ksub p (3 * m) E), c ≠ 0 →
      chiField (p := p) (m := m) (E := E) ψ c = 1 :=
    fun c hc hc0 => chiField_trivial ψ hc hc0
  have hline := line_sum_identity_transport (p := p) (m := m) (E := E) hcard hp2
    (chiField (p := p) (m := m) (E := E) ψ) hχ hχK ψa hψa hψf
  rw [transCoeff_char, lineB_sum hcard ψ, ← hline]
  exact Finset.sum_congr rfl fun q _ =>
    normClass_chiTransport (p := p) (m := m) ψ hcard (Quotient.out q).1

/-- **The augmentation of the transported coefficient function** is `s² + 1`, the number of points of
a line of `PG(2,s²)` — the same augmentation as `2A − B·B`. -/
lemma transCoeff_aug (hcard : Nat.card E = p ^ (6 * m)) :
    ∑ a, transCoeff (p := p) (m := m) hcard a = ((p ^ (2 * m) : ℕ) : ℤ) + 1 := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (MulAction.orbitRel.Quotient
      ↥(unitsPow (E := E) p (2 * m)) (TraceZeroUnits p (2 * m) E))))
    (t := (Finset.univ : Finset ((↥(Ksub p (3 * m) E))ˣ
      ⧸ unitsPow (E := ↥(Ksub p (3 * m) E)) p m)))
    (f := fun q => normClass (p := p) (m := m) hcard (Quotient.out q).1)
    (fun x _ => Finset.mem_univ _)
  rw [Finset.card_univ] at h
  have h1 : ∑ a, transCoeff (p := p) (m := m) hcard a
      = (Fintype.card (MulAction.orbitRel.Quotient
          ↥(unitsPow (E := E) p (2 * m)) (TraceZeroUnits p (2 * m) E)) : ℤ) := by
    rw [h]
    push_cast
    rfl
  rw [h1, ← Nat.card_eq_fintype_card, card_line_E hcard]
  push_cast
  ring

/-- **The transport of `ν(ℓ₁)` is complete**: the fibre-count function of the norm image of `ℓ₁`, as a
function on `K^*/F_s^*`, *is* `2A − B·B`.  This is Theorem 1.1 for the line `ℓ₁` (with `a = 1`): the
character sums are `−(ψ(B))²` at every nontrivial character and the augmentation is `s² + 1`, so
Fourier inversion identifies the two. -/
theorem transCoeff_eq_twoAminusBB (hcard : Nat.card E = p ^ (6 * m)) (hp2 : p ≠ 2)
    (ψa : AddChar ↥(Ksub p (3 * m) E) ℂ) (hψa : ψa ≠ 0)
    (hψf : FactorsThroughTrace (p := p) (n := m) (E := ↥(Ksub p (3 * m) E))
      (card_Ksub_cubic hcard) ψa) :
    transCoeff (p := p) (m := m) hcard
      = twoAminusBB (lineB p m ↥(Ksub p (3 * m) E)) := by
  refine eq_twoAminusBB (lineB p m ↥(Ksub p (3 * m) E))
    (transCoeff (p := p) (m := m) hcard) ?_ ?_
  · rw [transCoeff_aug,
      card_quotient (p := p) (m := m) (K := ↥(Ksub p (3 * m) E)) (card_Ksub_cubic hcard),
      card_lineB (p := p) (m := m) (K := ↥(Ksub p (3 * m) E)) (card_Ksub_cubic hcard)]
    push_cast
    ring
  · intro ψ hψ
    exact transCoeff_char_twoAminusBB (p := p) (m := m) (E := E) hcard hp2 ψ hψ ψa hψa hψf

end TransportLine

end SingerNorm


