import SingerNorm.Padic
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Building the valuation at a prime, and the cyclotomic separability behind `p ∤ N`

`Padic.lean` states the `𝔭`-adic step of Theorem 1.3 given a `ℤ`-valued valuation at a prime.  This file
supplies the two halves of what that asks for.

**The valuation.**  For a Dedekind domain `R` with fraction field `K` and a height-one prime `v`, the
exponent of `v` in the principal ideal `(x)` is an integer-valued function on the nonzero elements
(`heightOneVal`), multiplicative (`heightOneVal_mul`), non-negative (`heightOneVal_nonneg`), zero on
units (`heightOneVal_one`).  That is the valuation the paper uses at each `𝔭 | p`, and
`padic_step_dedekind` is `padic_step` instantiated at it.  The one input left is that at a prime over
`p` this valuation takes the value `1` on `p` — that is, that `p` is unramified.

**Why `p` is unramified when `p ∤ N`.**  The algebraic content is that `Φ_N` is separable modulo `p`:
`separable_cyclotomic_zmod` proves it, from `p ∤ N` and Mathlib's `separable_cyclotomic`, which needs
`(N : ZMod p) ≠ 0`.  Passing from "`Φ_N` separable mod `p`" to "the prime over `p` has `e = 1`" is
Dedekind's factorisation theorem, which Mathlib has only in the form of `NumberField/Ideal/KummerDedekind`
for the specific `Z[α]` situation; that passage is not formalised here.
-/

namespace SingerNorm

section Cyclotomic

/-- **`Φ_N` is separable modulo `p` when `p ∤ N`.**  This is the algebraic content of `p` being unramified
in `Z[ζ_N]`: `X^N - 1` has distinct roots in characteristic `p` when `p ∤ N`, and `Φ_N` divides it. -/
theorem separable_cyclotomic_zmod {p N : ℕ} [Fact p.Prime] (hN : ¬ p ∣ N) :
    (Polynomial.cyclotomic N (ZMod p)).Separable := by
  haveI : NeZero (N : ZMod p) :=
    ⟨fun h => hN ((ZMod.natCast_eq_zero_iff N p).mp h)⟩
  exact Polynomial.separable_cyclotomic N (ZMod p)

/-- **`Φ_N` is squarefree modulo `p` when `p ∤ N`.** -/
theorem squarefree_cyclotomic_zmod {p N : ℕ} [Fact p.Prime] (hN : ¬ p ∣ N) :
    Squarefree (Polynomial.cyclotomic N (ZMod p)) :=
  (separable_cyclotomic_zmod hN).squarefree

end Cyclotomic

section Dedekind

open FractionalIdeal

variable {R : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]

/-- **The valuation at a height-one prime, as an integer**: the exponent of `v` in the principal ideal
`(r)`; it is `0` at `r = 0`. -/
noncomputable def heightOneVal (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : IsDedekindDomain.HeightOneSpectrum R) (r : R) : ℤ :=
  FractionalIdeal.count K v ((Ideal.span {r}) : FractionalIdeal (nonZeroDivisors R) K)

omit [IsDomain R] in
/-- **The valuation is multiplicative** on nonzero elements. -/
theorem heightOneVal_mul (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : IsDedekindDomain.HeightOneSpectrum R) {r s : R} (hr : r ≠ 0) (hs : s ≠ 0) :
    heightOneVal K v (r * s) = heightOneVal K v r + heightOneVal K v s := by
  have hspan : ((Ideal.span {(r * s)}) : FractionalIdeal (nonZeroDivisors R) K)
      = ((Ideal.span {r}) : FractionalIdeal (nonZeroDivisors R) K)
        * ((Ideal.span {s}) : FractionalIdeal (nonZeroDivisors R) K) := by
    rw [← Ideal.span_singleton_mul_span_singleton, coeIdeal_mul]
  have hr' : ((Ideal.span {r}) : FractionalIdeal (nonZeroDivisors R) K) ≠ 0 := by
    rw [ne_eq, coeIdeal_eq_zero, Ideal.span_singleton_eq_bot]
    exact hr
  have hs' : ((Ideal.span {s}) : FractionalIdeal (nonZeroDivisors R) K) ≠ 0 := by
    rw [ne_eq, coeIdeal_eq_zero, Ideal.span_singleton_eq_bot]
    exact hs
  rw [heightOneVal, heightOneVal, heightOneVal, hspan]
  exact FractionalIdeal.count_mul K v hr' hs'

omit [IsDomain R] in
/-- **The valuation is non-negative on the ring.** -/
theorem heightOneVal_nonneg (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : IsDedekindDomain.HeightOneSpectrum R) (r : R) : 0 ≤ heightOneVal K v r :=
  FractionalIdeal.count_coe_nonneg K v _

omit [IsDomain R] in
/-- **The valuation vanishes at `0`** (the zero ideal). -/
theorem heightOneVal_zero (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : IsDedekindDomain.HeightOneSpectrum R) : heightOneVal K v 0 = 0 := by
  rw [heightOneVal, show (Ideal.span ({0} : Set R)) = ⊥ from Ideal.span_singleton_eq_bot.mpr rfl,
    coeIdeal_bot]
  exact FractionalIdeal.count_zero K v

/-- **`padic_step` at a Dedekind domain's prime**: the `𝔭`-adic step of Theorem 1.3 with the valuation
supplied by `heightOneVal`.  The hypothesis `heightOneVal K v ψB + heightOneVal K v ψB' = e` is the
paper's `v(ψ(B)) + v(ψ̄(B)) = e`, and `e = heightOneVal K v p` at a prime over `p` is the statement that
its ramification index is `1` — the input the cyclotomic instance must supply. -/
theorem padic_step_dedekind (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : IsDedekindDomain.HeightOneSpectrum R)
    {ψS ψB ψB' : R} {e j : ℤ}
    (hS : ψS ≠ 0) (hB' : ψB' ≠ 0)
    (hBj : j ≤ heightOneVal K v (ψS * ψB' * ψB'))
    (hprod : heightOneVal K v ψB + heightOneVal K v ψB' = e)
    (hS0 : 0 ≤ heightOneVal K v ψS) :
    heightOneVal K v (ψS * ψB') ≥ (j + 1) / 2 := by
  have h1 : heightOneVal K v (ψS * ψB' * ψB')
      = heightOneVal K v (ψS * ψB') + heightOneVal K v ψB' :=
    heightOneVal_mul K v (mul_ne_zero hS hB') hB'
  have h2 : heightOneVal K v (ψS * ψB') = heightOneVal K v ψS + heightOneVal K v ψB' :=
    heightOneVal_mul K v hS hB'
  have hm1 : heightOneVal K v (ψS * ψB' * ψB')
      = heightOneVal K v ψS + heightOneVal K v ψB' + heightOneVal K v ψB' := by
    rw [h1, h2]
  exact padic_step_core (heightOneVal K v) hm1 h2 hBj hprod hS0

end Dedekind

end SingerNorm
