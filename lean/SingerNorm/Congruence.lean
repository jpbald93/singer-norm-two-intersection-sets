import SingerNorm.TransportGeneral

/-!
# Theorem 1.3: the group-ring layer of the congruence

The paper's proof of Theorem 1.3 works with two elements of `Z[A]`, `A = K^*/F_s^*`:

* `F = S · ν(ℓ₁)^{(-1)}`, whose coefficient at `a` is the number of points of the line `c ℓ₁` with
  `ν(c) = a` lying over `S` — the line-intersection numbers of `K = ν^{-1}(S)`;
* `T = S · B^{(-1)}`, whose coefficient at `a` is `|S ∩ aB|`.

Both need the product in the group ring, which is convolution of coefficient functions.  This file
builds that product (`conv`), its augmentation and its character law, identifies `F` with the line
counts (`lineCount`, `lineCount_eq_count`), reads the paper's `ψ(F) = -ψ(S) ψ̄(B)²` off Theorem 1.1
(`char_lineCount`), and formalises two further pieces of the proof that do not involve `Z[ζ_N]`:

* `exists_zeroOne_of_two_values`: an integer-valued function whose values are `m` and `m + p^j` is
  `m A + p^j X` with `X` a `0/1` function — the paper's writing `F = mA + p^j X`;
* `congruence_final`: the last step of the proof, `N T(a) ≡ |T| (mod p^f)` with `N ≡ s+1 (mod p^f)`
  and `p ∤ N` gives `T(a) ≡ |S| (mod p^f)`;
* `valuation_arithmetic`: the `max {0, j - 2e + 2v} + (e - v) ≥ ⌈j/2⌉` computation of the proof.

What is **not** here is the `𝔭`-adic step: `ψ(T) ∈ p^f O` for every prime `𝔭` of `O = Z[ζ_N]` above
`p`, which uses that `p` is unramified in `Z[ζ_N]` because `p ∤ N`, and Lemma 1.4's `n - m ∣ q`.
-/

namespace SingerNorm

open scoped Classical

section Conv

variable {A : Type*} [CommGroup A] [Fintype A]

/-- **The product in `Z[A]`, as a coefficient function**: the coefficient of `f · g` at `a` is
`∑_b f b · g (b⁻¹ a)`, the pairs whose product is `a`. -/
noncomputable def conv (f g : A → ℤ) : A → ℤ :=
  fun a => ∑ b, f b * g (b⁻¹ * a)

/-- `conv` unfolds pointwise. -/
lemma conv_apply (f g : A → ℤ) (a : A) :
    conv f g a = ∑ b, f b * g (b⁻¹ * a) := rfl

/-- **The augmentation is multiplicative**: `|f · g| = |f| · |g|`. -/
theorem sum_conv (f g : A → ℤ) :
    ∑ a, conv f g a = (∑ a, f a) * (∑ a, g a) := by
  classical
  have h : ∑ a, conv f g a = ∑ a, ∑ b, f b * g (b⁻¹ * a) := rfl
  rw [h, Finset.sum_comm]
  calc ∑ b, ∑ a, f b * g (b⁻¹ * a) = ∑ b, f b * ∑ a, g (b⁻¹ * a) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ b, f b * ∑ a, g a := by
        refine Finset.sum_congr rfl fun b _ => ?_
        have hb : ∑ a, g (b⁻¹ * a) = ∑ a, mulShift (A := A) b g a := rfl
        rw [hb, sum_mulShift]
    _ = (∑ a, f a) * (∑ a, g a) := by rw [Finset.sum_mul]

/-- **The character law**: `ψ (f · g) = ψ (f) · ψ (g)`, the multiplicative character of a product
being the product of the characters. -/
theorem conv_char (f g : A → ℤ) (ψ : MulChar A ℂ) :
    ∑ a, ((conv f g a : ℤ) : ℂ) * ψ a
      = (∑ a, (f a : ℂ) * ψ a) * (∑ a, (g a : ℂ) * ψ a) := by
  classical
  have hpoint : ∀ a, ((conv f g a : ℤ) : ℂ) * ψ a
      = ∑ b, (f b : ℂ) * (((mulShift (A := A) b g a : ℤ) : ℂ) * ψ a) := by
    intro a
    rw [conv_apply, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [mulShift, mul_assoc]
  calc ∑ a, ((conv f g a : ℤ) : ℂ) * ψ a
      = ∑ a, ∑ b, (f b : ℂ) * (((mulShift (A := A) b g a : ℤ) : ℂ) * ψ a) :=
        Finset.sum_congr rfl fun a _ => hpoint a
    _ = ∑ b, ∑ a, (f b : ℂ) * (((mulShift (A := A) b g a : ℤ) : ℂ) * ψ a) :=
        Finset.sum_comm
    _ = ∑ b, (f b : ℂ) * ∑ a, ((mulShift (A := A) b g a : ℤ) : ℂ) * ψ a := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ b, (f b : ℂ) * (ψ b * ∑ a, (g a : ℂ) * ψ a) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [mulShift_char]
    _ = (∑ a, (f a : ℂ) * ψ a) * (∑ a, (g a : ℂ) * ψ a) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring

omit [CommGroup A] [Fintype A] in
/-- **Writing `F = m A + p^j X`**: an integer-valued function whose values are `m` and `m + p^j` is
`m` plus `p^j` times a `0/1` function.  This is the paper's step `F = mA + p^j X`, which makes
`ψ(F) = p^j ψ(X)` at every nontrivial character. -/
theorem exists_zeroOne_of_two_values (F : A → ℤ) (m pj : ℤ)
    (h : ∀ a, F a = m ∨ F a = m + pj) :
    ∃ X : A → ℤ, (∀ a, F a = m + pj * X a) ∧ (∀ a, X a = 0 ∨ X a = 1) := by
  refine ⟨fun a => if F a = m then 0 else 1, ?_, ?_⟩
  · intro a
    by_cases ha : F a = m
    · simp [ha]
    · simp only [ha, if_false, mul_one]
      exact (h a).resolve_left ha
  · intro a
    by_cases ha : F a = m <;> simp [ha]

/-- **The valuation arithmetic of the proof.**  The lower bound `max {0, j - 2e + 2v} + (e - v)` that
the proof derives is at least `j/2`, i.e. twice it is at least `j`: if the maximum is positive it is
`j - e + v`, twice which is `j + (j - 2e + 2v) >= j`; otherwise it is `e - v > j/2`. -/
theorem valuation_arithmetic (j e v : ℤ) :
    2 * (max 0 (j - 2 * e + 2 * v) + (e - v)) ≥ j := by
  by_cases h : 0 ≤ j - 2 * e + 2 * v
  · rw [max_eq_right h]; omega
  · rw [max_eq_left (by omega)]; omega

end Conv

section LineCount

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E] {p m : ℕ} [Fact p.Prime] [CharP E p]

/-- `ν(ℓ₁)` read backwards: the coefficient function of `ν(ℓ₁)^{(-1)}` in `Z[A]`. -/
noncomputable def transCoeffInv (hcard : Nat.card E = p ^ (6 * m)) :
    ((↥(Ksub p (3 * m) E))ˣ ⧸ unitsPow (E := ↥(Ksub p (3 * m) E)) p m) → ℤ :=
  fun a => transCoeff (p := p) (m := m) hcard (a⁻¹)

/-- **The paper's `F = S · ν(ℓ₁)^{(-1)}`**: the coefficient function of the product of the indicator
of `S` with `ν(ℓ₁)^{(-1)}`. -/
noncomputable def lineCount (hcard : Nat.card E = p ^ (6 * m))
    (S : ((↥(Ksub p (3 * m) E))ˣ ⧸ unitsPow (E := ↥(Ksub p (3 * m) E)) p m) → ℤ) :
    ((↥(Ksub p (3 * m) E))ˣ ⧸ unitsPow (E := ↥(Ksub p (3 * m) E)) p m) → ℤ :=
  conv S (transCoeffInv (p := p) (m := m) (E := E) hcard)

/-- **`F` counts the points of the line**: at the class `ν(c)`, the coefficient of `F` is the number
of points of `c ℓ₁` whose norm class lies in `S`, i.e. `|K ∩ c ℓ₁|`. -/
theorem lineCount_eq_count (hcard : Nat.card E = p ^ (6 * m))
    (S : ((↥(Ksub p (3 * m) E))ˣ ⧸ unitsPow (E := ↥(Ksub p (3 * m) E)) p m) → ℤ) (c : Eˣ) :
    lineCount (p := p) (m := m) (E := E) hcard S (normClass (p := p) (m := m) hcard c)
      = ∑ d, transCoeffMul (p := p) (m := m) hcard c d * S d := by
  classical
  rw [lineCount, conv_apply]
  have hpt : ∀ b : (↥(Ksub p (3 * m) E))ˣ ⧸ unitsPow (E := ↥(Ksub p (3 * m) E)) p m,
      transCoeffInv (p := p) (m := m) (E := E) hcard
          (b⁻¹ * normClass (p := p) (m := m) hcard c)
        = transCoeff (p := p) (m := m) hcard
            ((normClass (p := p) (m := m) hcard c)⁻¹ * b) := by
    intro b
    show transCoeff (p := p) (m := m) hcard ((b⁻¹ * normClass (p := p) (m := m) hcard c)⁻¹)
      = transCoeff (p := p) (m := m) hcard ((normClass (p := p) (m := m) hcard c)⁻¹ * b)
    exact congrArg (transCoeff (p := p) (m := m) hcard) (by
      rw [mul_inv_rev (b⁻¹) (normClass (p := p) (m := m) hcard c)]
      exact congrArg (fun x => (normClass (p := p) (m := m) hcard c)⁻¹ * x) (inv_inv b))
  simp only [hpt]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb : transCoeffMul (p := p) (m := m) hcard c b
      = transCoeff (p := p) (m := m) hcard ((normClass (p := p) (m := m) hcard c)⁻¹ * b) := by
    rw [transCoeffMul_eq, mulShift]
  rw [hb, mul_comm]

/-- **The paper's equation (2) for `F`**: `ψ(F) = -ψ(S) \overline{ψ(B)}²` at every nontrivial
character — Theorem 1.1's character sums, multiplied by those of `S`.  The conjugate character is
written `ψ⁻¹`, since `\overline{ψ(y)} = ψ(y)⁻¹` for roots of unity. -/
theorem char_lineCount (hcard : Nat.card E = p ^ (6 * m)) (hp2 : p ≠ 2)
    (S : ((↥(Ksub p (3 * m) E))ˣ ⧸ unitsPow (E := ↥(Ksub p (3 * m) E)) p m) → ℤ)
    (ψ : MulChar ((↥(Ksub p (3 * m) E))ˣ ⧸ unitsPow (E := ↥(Ksub p (3 * m) E)) p m) ℂ) (hψ : ψ ≠ 1)
    (ψa : AddChar ↥(Ksub p (3 * m) E) ℂ) (hψa : ψa ≠ 0)
    (hψf : FactorsThroughTrace (p := p) (n := m) (E := ↥(Ksub p (3 * m) E))
      (card_Ksub_cubic hcard) ψa) :
    ∑ a, ((lineCount (p := p) (m := m) (E := E) hcard S a : ℤ) : ℂ) * ψ a
      = - (∑ b, (S b : ℂ) * ψ b)
          * (∑ y ∈ lineB p m ↥(Ksub p (3 * m) E), ψ⁻¹ y) ^ 2 := by
  classical
  have hψinv : ψ⁻¹ ≠ 1 := by
    intro h
    have h2 : ψ = 1 := by
      have h3 := congrArg (fun χ : MulChar ((↥(Ksub p (3 * m) E))ˣ
        ⧸ unitsPow (E := ↥(Ksub p (3 * m) E)) p m) ℂ => χ⁻¹) h
      simpa using h3
    exact hψ h2
  have hB := transCoeff_char_twoAminusBB (p := p) (m := m) (E := E) hcard hp2 ψ⁻¹ hψinv ψa hψa hψf
  have hstep : ∑ a, ((transCoeffInv (p := p) (m := m) (E := E) hcard a : ℤ) : ℂ) * ψ a
      = - (∑ y ∈ lineB p m ↥(Ksub p (3 * m) E), ψ⁻¹ y) ^ 2 := by
    have hre : ∑ a, ((transCoeff (p := p) (m := m) hcard (a⁻¹) : ℤ) : ℂ) * ψ a
        = ∑ b, ((transCoeff (p := p) (m := m) hcard b : ℤ) : ℂ) * ψ⁻¹ b := by
      refine Finset.sum_bij (fun a _ => a⁻¹) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro a₁ _ a₂ _ hh
        exact inv_injective hh
      · intro b _
        exact ⟨b⁻¹, Finset.mem_univ _, inv_inv b⟩
      · intro a _
        congr 1
        rw [show ψ⁻¹ a⁻¹ = ψ (a⁻¹)⁻¹ from by rw [MulChar.inv_apply_eq_inv]; simp]
        simp
    have hunfold : ∑ a, ((transCoeffInv (p := p) (m := m) (E := E) hcard a : ℤ) : ℂ) * ψ a
        = ∑ a, ((transCoeff (p := p) (m := m) hcard (a⁻¹) : ℤ) : ℂ) * ψ a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [transCoeffInv]
    calc ∑ a, ((transCoeffInv (p := p) (m := m) (E := E) hcard a : ℤ) : ℂ) * ψ a
        = ∑ a, ((transCoeff (p := p) (m := m) hcard (a⁻¹) : ℤ) : ℂ) * ψ a := hunfold
      _ = ∑ b, ((transCoeff (p := p) (m := m) hcard b : ℤ) : ℂ) * ψ⁻¹ b := hre
      _ = - (∑ y ∈ lineB p m ↥(Ksub p (3 * m) E), ψ⁻¹ y) ^ 2 := hB
  rw [lineCount, conv_char S (transCoeffInv (p := p) (m := m) (E := E) hcard) ψ, hstep]
  ring

omit [DecidableEq E] in
/-- **The last step of the proof of Theorem 1.3.**  With `s = p^m`, `N = s² + s + 1`: if the line
counts `T` satisfy `N T(a) ≡ |T| (mod p^f)` and `|T| = |S|(s+1)`, with `1 ≤ f ≤ m`, then every line
count is congruent to `|S|` modulo `p^f` — `N ≡ s+1` because `p^f ∣ s²`, and `s + 1` is a unit. -/
theorem congruence_final (f : ℕ) (hm : 1 ≤ m) (hf1 : 1 ≤ f) (hfm : f ≤ m)
    (S T : ((↥(Ksub p (3 * m) E))ˣ ⧸ unitsPow (E := ↥(Ksub p (3 * m) E)) p m) → ℤ)
    (hT : ∑ a, T a = (∑ b, S b) * (((p : ℤ) ^ m) + 1))
    (hcon : ∀ a, ((((p : ℤ) ^ (2 * m) + (p : ℤ) ^ m + 1 : ℤ)) : ZMod (p ^ f))
        * ((T a : ℤ) : ZMod (p ^ f)) = (((∑ b, T b : ℤ)) : ZMod (p ^ f))) :
    ∀ a, ((T a : ℤ) : ZMod (p ^ f)) = (((∑ b, S b : ℤ)) : ZMod (p ^ f)) := by
  have hfpos : 0 < f := hf1
  -- `s² = p^(2m)` vanishes modulo `p^f`
  have hsq : ((((p : ℤ) ^ (2 * m) : ℤ)) : ZMod (p ^ f)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
    exact pow_dvd_pow (p : ℤ) (by omega)
  have hNint : ((p : ℤ) ^ (2 * m) + (p : ℤ) ^ m + 1 : ℤ)
      = ((p : ℤ) ^ m + 1 : ℤ) + (p : ℤ) ^ (2 * m) := by ring
  have hN : ((((p : ℤ) ^ (2 * m) + (p : ℤ) ^ m + 1 : ℤ)) : ZMod (p ^ f))
      = ((((p : ℤ) ^ m + 1 : ℤ)) : ZMod (p ^ f)) := by
    rw [hNint, Int.cast_add, hsq, add_zero]
  -- `p ∤ s + 1`, so `s + 1` is a unit modulo `p^f`
  have hcop1 : Nat.Coprime (p ^ m + 1) p := by
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime) (n := p ^ m + 1)).mpr ?_)
    intro hd
    have hp_dvd : p ∣ p ^ m := dvd_pow_self p (by omega)
    have hone : p ∣ 1 := by
      have hsub : p ∣ (p ^ m + 1) - p ^ m := Nat.dvd_sub hd hp_dvd
      simpa using hsub
    exact (Fact.out : p.Prime).not_dvd_one hone
  have hcop : Nat.Coprime (p ^ m + 1) (p ^ f) := hcop1.pow_right f
  have hunit : IsUnit (((p ^ m + 1 : ℕ)) : ZMod (p ^ f)) :=
    (ZMod.isUnit_iff_coprime (p ^ m + 1) (p ^ f)).mpr hcop
  have hcast : ((((p : ℤ) ^ m + 1 : ℤ)) : ZMod (p ^ f)) = (((p ^ m + 1 : ℕ)) : ZMod (p ^ f)) := by
    push_cast
    ring
  have hT' : (((∑ a, T a : ℤ)) : ZMod (p ^ f))
      = (((∑ b, S b : ℤ)) : ZMod (p ^ f)) * (((p ^ m + 1 : ℕ)) : ZMod (p ^ f)) := by
    rw [hT, Int.cast_mul]
    congr 1
  intro a
  have h1 : (((p ^ m + 1 : ℕ)) : ZMod (p ^ f)) * ((T a : ℤ) : ZMod (p ^ f))
      = (((p ^ m + 1 : ℕ)) : ZMod (p ^ f)) * (((∑ b, S b : ℤ)) : ZMod (p ^ f)) := by
    have step1 : ((((p : ℤ) ^ (2 * m) + (p : ℤ) ^ m + 1 : ℤ)) : ZMod (p ^ f))
        * ((T a : ℤ) : ZMod (p ^ f))
        = (((∑ b, S b : ℤ)) : ZMod (p ^ f)) * (((p ^ m + 1 : ℕ)) : ZMod (p ^ f)) := by
      rw [hcon a, hT']
    rw [hN, hcast] at step1
    rw [step1, mul_comm]
  obtain ⟨u, hu⟩ := hunit
  have h2 : (u : ZMod (p ^ f)) * ((T a : ℤ) : ZMod (p ^ f))
      = (u : ZMod (p ^ f)) * (((∑ b, S b : ℤ)) : ZMod (p ^ f)) := by
    rw [hu]
    exact h1
  have h3 := congrArg (fun z => (↑u⁻¹ : ZMod (p ^ f)) * z) h2
  simpa [← mul_assoc, Units.inv_mul] using h3

end LineCount

end SingerNorm
