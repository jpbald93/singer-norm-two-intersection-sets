import SingerNorm.ValuationZN
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.RamificationInertia.Basic

/-!
# Dedekind's factorisation step: `Φ_N` separable mod `p` makes `p` unramified

`ValuationZN.lean` builds the valuation at a height-one prime and proves `Φ_N` separable modulo `p`
when `p ∤ N`, and leaves open one passage: from that separability to the statement that a prime over
`p` has ramification index `1`, which is what makes the valuation of `p` equal to `1`.  This file
formalises that passage.  It is Dedekind's factorisation theorem in the form Mathlib proves it
(Kummer–Dedekind): the prime ideals over `p` correspond to the monic irreducible factors of the
minimal polynomial of a generator of the ring of integers modulo `p`, and the ramification index of
such a prime is the multiplicity of its factor.  A polynomial whose reduction modulo `p` is
squarefree has every factor with multiplicity one.

**The chain.**  `multiplicity_eq_one_of_mem_normalizedFactors_squarefree` is the factor-count step.
`ramificationIdx_eq_one_of_separable_minpoly` is Kummer–Dedekind together with that step: at a prime
over `p` corresponding to a factor of the separable reduction, the ramification index is `1`.
`count_coe_eq_count_normalizedFactors` and `heightOneVal_eq_ramificationIdx` identify the abstract
valuation with the ramification index, so that `heightOneVal_algebraMap_eq_one_of_separable_minpoly`
gives the value `1` of `p` at every prime over `p`, and `heightOneVal_eq_one_of_adjoin_eq_top` states
it when the generator hypothesis is the only input.

For a cyclotomic field the generator hypothesis is the classical theorem `𝓞 K = ℤ[ζ_N]`, which
Mathlib has for prime-power levels only; that identification is the one input this file does not
supply, and it is outside the factorisation argument.
-/

namespace SingerNorm

open UniqueFactorizationMonoid Polynomial

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [DecidableEq (Ideal R)]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- **The valuation counts the prime in the factorisation of the ideal.**  At a height-one prime `v`
of a Dedekind domain, `FractionalIdeal.count` of the ideal `I` is the multiplicity of `v` in the
multiset of prime factors of `I`. -/
theorem count_coe_eq_count_normalizedFactors
    (v : IsDedekindDomain.HeightOneSpectrum R) {I : Ideal R} (hI : I ≠ 0) :
    FractionalIdeal.count K v I = ((normalizedFactors I).count v.asIdeal : ℤ) := by
  classical
  rw [FractionalIdeal.count_coe K v hI]
  have hf : (Associates.mk I).factors = ↑(Associates.factors' I) := Associates.factors_mk I hI
  rw [hf, Associates.count_some (Associates.irreducible_mk.mpr v.irreducible)]
  rw [← Multiset.count_map_eq_count' Subtype.val (Associates.factors' I) Subtype.val_injective]
  rw [Associates.map_subtype_coe_factors']
  rw [Multiset.count_map_eq_count' Associates.mk (UniqueFactorizationMonoid.factors I)
    (Associates.mk_injective (M := Ideal R)) v.asIdeal]
  rw [UniqueFactorizationMonoid.factors_eq_normalizedFactors I]

variable {A : Type*} [CommRing A] (f : A →+* R) {a : A}

/-- **The valuation is the ramification index.**  For an algebra map `f : A → R` and `a : A`, the
exponent of `v` in the principal ideal `(f a)` is the ramification index of `v` over the prime
`(a)` of `A`: `ramificationIdx` is defined as the largest `n` with `(f a) ≤ v^n`, i.e. as the
multiplicity of `v` in `(f a)`. -/
theorem heightOneVal_eq_ramificationIdx (v : IsDedekindDomain.HeightOneSpectrum R)
    (ha : f a ≠ 0) :
    heightOneVal K v (f a) = (Ideal.ramificationIdx f (Ideal.span {a}) v.asIdeal : ℤ) := by
  classical
  have hmap : Ideal.map f (Ideal.span {a}) = Ideal.span {f a} := by
    rw [Ideal.map_span]; simp
  have hp0 : Ideal.map f (Ideal.span {a}) ≠ ⊥ := by
    simpa [hmap, Ideal.span_singleton_eq_bot] using ha
  have hI : (Ideal.span {f a} : Ideal R) ≠ 0 := by
    simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using ha
  have hmain : Ideal.ramificationIdx f (Ideal.span {a}) v.asIdeal
      = (normalizedFactors (Ideal.span {f a})).count v.asIdeal := by
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count (f := f)
      (p := Ideal.span {a}) (P := v.asIdeal) hp0 v.isPrime v.ne_bot, hmap]
  rw [hmain, ← count_coe_eq_count_normalizedFactors (K := K) v hI]
  rfl

section Multiplicity

variable {F : Type*} [Field F] [NormalizationMonoid F]

/-- **A factor of a squarefree polynomial has multiplicity one.** -/
theorem multiplicity_eq_one_of_mem_normalizedFactors_squarefree {g : F[X]} (hg0 : g ≠ 0)
    (hsq : Squarefree g) {Q : F[X]} (hQ : Q ∈ normalizedFactors g) : multiplicity Q g = 1 := by
  classical
  have hnod := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hg0).mp hsq
  have hcount : (normalizedFactors g).count Q = 1 := Multiset.count_eq_one_of_mem hnod hQ
  obtain ⟨hirr, hnorm, -⟩ := (UniqueFactorizationMonoid.mem_normalizedFactors_iff' hg0).mp hQ
  have he := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hirr hg0
  rw [hnorm, hcount] at he
  exact multiplicity_eq_of_emultiplicity_eq_some he

end Multiplicity

section Dedekind

open NumberField

variable [NumberField K]

/-- **Dedekind's step.**  If `p` does not divide the exponent of `θ` and the reduction of the
minimal polynomial of `θ` modulo `p` is separable, then the prime over `p` corresponding to a factor
`Q` of that reduction has ramification index `1`. -/
theorem ramificationIdx_eq_one_of_separable_minpoly (θ : 𝓞 K) {p : ℕ} [Fact p.Prime]
    (hp : ¬ p ∣ RingOfIntegers.exponent θ)
    (hsep : ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))).Separable)
    {Q : (ZMod p)[X]} (hQ : Q ∈ RingOfIntegers.monicFactorsMod θ p) :
    Ideal.ramificationIdx (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)})
      ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K) (θ := θ) hp).symm
        ⟨Q, hQ⟩ : Ideal (𝓞 K)) = 1 := by
  classical
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply' (K := K) hp hQ]
  have hg0 : (minpoly ℤ θ).map (Int.castRingHom (ZMod p)) ≠ 0 :=
    map_monic_ne_zero (minpoly.monic θ.isIntegral)
  have hsq : Squarefree ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))) :=
    (PerfectField.separable_iff_squarefree).mp hsep
  have hQ' : Q ∈ normalizedFactors ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))) := by
    simpa [RingOfIntegers.monicFactorsMod] using hQ
  exact multiplicity_eq_one_of_mem_normalizedFactors_squarefree hg0 hsq hQ'

/-- **`p` has valuation `1` at every prime over `p`.**  The passage from separability of the
cyclotomic polynomial modulo `p` to the value of the valuation at a prime over `p`, for `p` outside
the exponent of the generator. -/
theorem heightOneVal_algebraMap_eq_one_of_separable_minpoly (θ : 𝓞 K) {p : ℕ} [Fact p.Prime]
    (hp : ¬ p ∣ RingOfIntegers.exponent θ)
    (hsep : ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))).Separable)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hv : v.asIdeal ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :
    heightOneVal K v (algebraMap ℤ (𝓞 K) (p : ℤ)) = 1 := by
  classical
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K) (θ := θ) hp
  have hram : Ideal.ramificationIdx (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) v.asIdeal = 1 := by
    have h := ramificationIdx_eq_one_of_separable_minpoly (K := K) θ hp hsep
      (Q := (e ⟨v.asIdeal, hv⟩).1) (e ⟨v.asIdeal, hv⟩).2
    have hfix : e.symm ⟨(e ⟨v.asIdeal, hv⟩).1, (e ⟨v.asIdeal, hv⟩).2⟩ = ⟨v.asIdeal, hv⟩ :=
      Equiv.symm_apply_apply e ⟨v.asIdeal, hv⟩
    rw [hfix] at h
    exact h
  have ha : (algebraMap ℤ (𝓞 K)) (p : ℤ) ≠ 0 := by
    intro h0
    have hinj : Function.Injective (algebraMap ℤ (𝓞 K)) := FaithfulSMul.algebraMap_injective ..
    have hpz : ((p : ℤ)) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    exact hpz (hinj (by rw [h0, map_zero]))
  rw [heightOneVal_eq_ramificationIdx (K := K) (algebraMap ℤ (𝓞 K)) (a := (p : ℤ)) v ha, hram]
  norm_num

/-- **The step in the paper's shape.**  If `θ` generates `𝓞 K` over `ℤ` and its minimal polynomial is
separable modulo `p`, then `p` has valuation `1` at every prime over `p`.  This is the form in which
the cyclotomic instance `𝓞 K = ℤ[ζ_N]` is used. -/
theorem heightOneVal_eq_one_of_adjoin_eq_top (θ : 𝓞 K)
    (hgen : Algebra.adjoin ℤ {θ} = ⊤) {p : ℕ} [Fact p.Prime]
    (hsep : ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))).Separable)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hv : v.asIdeal ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :
    heightOneVal K v (algebraMap ℤ (𝓞 K) (p : ℤ)) = 1 := by
  classical
  have hexp : RingOfIntegers.exponent θ = 1 := RingOfIntegers.exponent_eq_one_iff.mpr hgen
  exact heightOneVal_algebraMap_eq_one_of_separable_minpoly (K := K) θ
    (by rw [hexp]; exact (Fact.out : p.Prime).not_dvd_one) hsep v hv

end Dedekind

end SingerNorm
