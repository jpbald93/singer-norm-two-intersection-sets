import SingerNorm.TransportLine

/-!
# The general line: `ν(c ℓ₁) = ν(c) · ν(ℓ₁)`

`TransportLine.lean` proves Theorem 1.1 for the line `ℓ₁` with `a = 1`.  Every other line of
`PG(2,s²)` is `c ℓ₁` for some `c ∈ E^*`, and the paper's identity is `ν(c ℓ₁) = ν(c) ν(ℓ₁)`, where
`ν(c)` is the class of the norm of `c` in `A = K^*/F_s^*`.

This file carries that multiplication across.

* `mulShift g f` is the coefficient function of `g · X` in `ℤ[A]` when `f` is the coefficient
  function of `X`: the coefficient of `g · X` at `a` is `f (g⁻¹ a)`.  `sum_mulShift` and
  `mulShift_char` record its augmentation and its character sums, `ψ (g · X) = ψ g · ψ (X)`.
* `normClass_mul`: the norm class is multiplicative, `ν (c x) = ν c · ν x` on units.
* `transCoeffMul c a` is the genuine fibre count of the norm image of `c ℓ₁`: the number of points
  of `c ℓ₁` whose norm class is `a`.
* `transCoeffMul_eq`: that fibre count is `mulShift (ν c) transCoeff` --- the two sides count the
  points of `ℓ₁` by the class of `ν c · ν y`, so the translation by `ν c` is exactly the group-ring
  multiplication by `[ν c]`.
* `transCoeffMul_eq_mulShift_twoAminusBB` and `exists_transCoeffMul`: with the `ℓ₁` case of
  `TransportLine.lean`, `ν(c ℓ₁) = ν(c) (2A − B·B)`.  Since the lines of `PG(2,s²)` are by
  definition the `c ℓ₁`, this is Theorem 1.1 for every line.
-/

namespace SingerNorm

open scoped Classical

section TransportGeneral

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E] {p m : ℕ} [Fact p.Prime] [CharP E p]

/-! ## Multiplication in the group ring: the shift by a group element -/

/-- **The coefficient function of `g · X`.**  If `f` is the coefficient function of an element `X`
of `ℤ[A]`, then `g · X = ∑_a f a · [g a]` has coefficient `f (g⁻¹ a)` at `a`; `mulShift g f` is
that function.  This is the translation of `ν(ℓ₁)` by the class of `ν(c)` that the general line
needs. -/
noncomputable def mulShift {A : Type*} [CommGroup A] (g : A) (f : A → ℤ) : A → ℤ :=
  fun a => f (g⁻¹ * a)

/-- `mulShift` unfolds pointwise. -/
lemma mulShift_apply {A : Type*} [CommGroup A] (g : A) (f : A → ℤ) (a : A) :
    mulShift g f a = f (g⁻¹ * a) := rfl

/-- **The augmentation is translation-invariant**: multiplying by a group element permutes the
terms. -/
theorem sum_mulShift {A : Type*} [CommGroup A] [Fintype A] (g : A) (f : A → ℤ) :
    ∑ a, mulShift g f a = ∑ a, f a := by
  classical
  refine Finset.sum_bij (fun a _ => g⁻¹ * a) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a₁ _ a₂ _ h
    exact mul_left_cancel h
  · intro b _
    exact ⟨g * b, Finset.mem_univ _, by simp⟩
  · intro a _
    rfl

/-- **The character sums of `g · X`**: `ψ (g · X) = ψ g · ψ (X)`.  Multiplying the element of the
group ring by `[g]` multiplies every character sum by `ψ g`. -/
theorem mulShift_char {A : Type*} [CommGroup A] [Fintype A] (g : A) (f : A → ℤ)
    (ψ : MulChar A ℂ) :
    ∑ a, ((mulShift g f a : ℤ) : ℂ) * ψ a = ψ g * ∑ a, (f a : ℂ) * ψ a := by
  classical
  have key : ∑ a, ((f (g⁻¹ * a) : ℤ) : ℂ) * ψ a
      = ∑ b, (f b : ℂ) * ψ (g * b) := by
    refine Finset.sum_bij (fun a _ => g⁻¹ * a) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a₁ _ a₂ _ h
      exact mul_left_cancel h
    · intro b _
      exact ⟨g * b, Finset.mem_univ _, by simp⟩
    · intro a _
      simp
  rw [show (∑ a, ((mulShift g f a : ℤ) : ℂ) * ψ a)
      = ∑ a, ((f (g⁻¹ * a) : ℤ) : ℂ) * ψ a from rfl, key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul]
  ring

/-! ## The norm class is multiplicative -/

/-- `N (x y) = N x · N y`, read in `K = F_{s^3}`. -/
lemma normElement_mul (hcard : Nat.card E = p ^ (6 * m)) (x y : Eˣ) :
    normElement (p := p) (m := m) hcard (x * y)
      = normElement (p := p) (m := m) hcard x
        * normElement (p := p) (m := m) hcard y := by
  apply Subtype.ext
  show ((nu (E := E) (p ^ m) (x * y) : E)) = ((nu (E := E) (p ^ m) x : E) * (nu (E := E) (p ^ m) y : E))
  rw [map_mul]
  rfl

/-- **`ν` is multiplicative on `E^*`**: the class of `N (x y)` is the product of the classes. -/
lemma normClass_mul (hcard : Nat.card E = p ^ (6 * m)) (x y : Eˣ) :
    normClass (p := p) (m := m) hcard (x * y)
      = normClass (p := p) (m := m) hcard x * normClass (p := p) (m := m) hcard y := by
  show QuotientGroup.mk (Units.mk0 (normElement (p := p) (m := m) hcard (x * y)) _)
      = QuotientGroup.mk (Units.mk0 (normElement (p := p) (m := m) hcard x) _)
        * QuotientGroup.mk (Units.mk0 (normElement (p := p) (m := m) hcard y) _)
  rw [← QuotientGroup.mk_mul]
  congr 1
  simp [normElement_mul]

/-! ## The coefficient function of the image of a general line -/

/-- **The coefficient function of `ν(c ℓ₁)`**: the number of points of `c ℓ₁` whose norm class is
`a`.  The points of `ℓ₁` are the orbits of the trace-zero units of `E` under `F_{s^2}^*`, and
multiplying by `c` moves them to the points of `c ℓ₁`. -/
noncomputable def transCoeffMul (hcard : Nat.card E = p ^ (6 * m)) (c : Eˣ) :
    ((↥(Ksub p (3 * m) E))ˣ ⧸ unitsPow (E := ↥(Ksub p (3 * m) E)) p m) → ℤ :=
  fun a => (((Finset.univ : Finset (MulAction.orbitRel.Quotient
    ↥(unitsPow (E := E) p (2 * m)) (TraceZeroUnits p (2 * m) E))).filter
    (fun q => normClass (p := p) (m := m) hcard (c * (Quotient.out q).1) = a)).card : ℤ)

/-- **The fibre count of `c ℓ₁` is the shift of the fibre count of `ℓ₁`**: a point `c y` has norm
class `ν c · ν y`, so counting the points of `c ℓ₁` of class `a` is counting the points `y` of `ℓ₁`
of class `(ν c)⁻¹ a`.  This is `ν(c ℓ₁) = ν(c) · ν(ℓ₁)` at the level of coefficient functions. -/
theorem transCoeffMul_eq (hcard : Nat.card E = p ^ (6 * m)) (c : Eˣ) :
    transCoeffMul (p := p) (m := m) hcard c
      = mulShift (normClass (p := p) (m := m) hcard c)
          (transCoeff (p := p) (m := m) hcard) := by
  funext a
  simp only [transCoeffMul, mulShift, transCoeff]
  have hf : ((Finset.univ : Finset (MulAction.orbitRel.Quotient
        ↥(unitsPow (E := E) p (2 * m)) (TraceZeroUnits p (2 * m) E))).filter
        (fun q => normClass (p := p) (m := m) hcard (c * (Quotient.out q).1) = a))
      = ((Finset.univ : Finset (MulAction.orbitRel.Quotient
        ↥(unitsPow (E := E) p (2 * m)) (TraceZeroUnits p (2 * m) E))).filter
        (fun q => normClass (p := p) (m := m) hcard ((Quotient.out q).1)
          = (normClass (p := p) (m := m) hcard c)⁻¹ * a)) := by
    refine Finset.filter_congr (fun q _ => ?_)
    rw [normClass_mul]
    constructor
    · intro h
      rw [← h]
      simp
    · intro h
      rw [h]
      simp
  rw [hf]

/-- **Theorem 1.1 for a general line.**  For every `c ∈ E^*`, the fibre-count function of the norm
image of `c ℓ₁` on `K^*/F_s^*` is the translate by `ν(c)` of `2A − B·B`: in the group ring,
`ν(c ℓ₁) = ν(c)(2A − B·B)`.  With `transCoeff_eq_twoAminusBB` this extends the `ℓ₁` case to every
line of `PG(2,s²)`, the lines being by definition the sets `c ℓ₁`. -/
theorem transCoeffMul_eq_mulShift_twoAminusBB (hcard : Nat.card E = p ^ (6 * m)) (hp2 : p ≠ 2)
    (c : Eˣ)
    (ψa : AddChar ↥(Ksub p (3 * m) E) ℂ) (hψa : ψa ≠ 0)
    (hψf : FactorsThroughTrace (p := p) (n := m) (E := ↥(Ksub p (3 * m) E))
      (card_Ksub_cubic hcard) ψa) :
    transCoeffMul (p := p) (m := m) hcard c
      = mulShift (normClass (p := p) (m := m) hcard c)
          (twoAminusBB (lineB p m ↥(Ksub p (3 * m) E))) := by
  rw [transCoeffMul_eq,
    transCoeff_eq_twoAminusBB (p := p) (m := m) (E := E) hcard hp2 ψa hψa hψf]

/-- **There is an `a` for every line**: Theorem 1.1's existential form, `ν(ℓ) = a(2A − B·B)` with
`a = ν(c)` for the line `ℓ = c ℓ₁`. -/
theorem exists_transCoeffMul (hcard : Nat.card E = p ^ (6 * m)) (hp2 : p ≠ 2) (c : Eˣ)
    (ψa : AddChar ↥(Ksub p (3 * m) E) ℂ) (hψa : ψa ≠ 0)
    (hψf : FactorsThroughTrace (p := p) (n := m) (E := ↥(Ksub p (3 * m) E))
      (card_Ksub_cubic hcard) ψa) :
    ∃ a : (↥(Ksub p (3 * m) E))ˣ ⧸ unitsPow (E := ↥(Ksub p (3 * m) E)) p m,
      transCoeffMul (p := p) (m := m) hcard c
        = mulShift a (twoAminusBB (lineB p m ↥(Ksub p (3 * m) E))) :=
  ⟨normClass (p := p) (m := m) hcard c,
    transCoeffMul_eq_mulShift_twoAminusBB (p := p) (m := m) (E := E) hcard hp2 c ψa hψa hψf⟩

end TransportGeneral

end SingerNorm
