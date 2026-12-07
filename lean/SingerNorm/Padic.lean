import SingerNorm.Congruence

/-!
# The `𝔭`-adic step of the proof of Theorem 1.3

The congruence `p^f | ψ(T)` in `O = Z[ζ_N]` is proved at every prime `𝔭 | p` of `O` and then read back
globally.  The two halves are different in kind:

* the **arithmetic** half is the valuation bookkeeping: at `𝔭`, with `v = v_𝔭`, `v(p) = 1` (so `v(s) = e`,
  `s = p^m`), `ψ(B)ψ̄(B) = s` gives `v(ψ(B)) + v(ψ̄(B)) = e`, and `p^j | ψ(S)ψ̄(B)²` gives
  `v(ψ(S)) ≥ j - 2v(ψ̄(B))`; then `v(ψ(T)) = v(ψ(S)ψ̄(B)) ≥ ⌈j/2⌉`.  That is `padic_step` below, and it is
  the argument the paper carries out in the last paragraph of its proof;
* the **existence** half is that `O` has such a valuation at each `𝔭 | p`, i.e. that `p` is unramified in
  `Z[ζ_N]`, which holds because `p ∤ N` — `not_p_dvd_card` and `card_coprime_p` record that arithmetic
  fact.  Mathlib's ramification theory for cyclotomic fields covers the totally ramified case `p | n`
  (`IsCyclotomicExtension.Rat`, `NumberField.Cyclotomic.Ideal`); the unramified case needed here is not
  in it, so the passage from "`Z[ζ_N]` with `p ∤ N`" to "a `ℤ`-valued valuation at each `𝔭 | p`" is stated
  here as the interface `padic_step` takes, not constructed.
-/

namespace SingerNorm

open scoped Classical

section Card

/-- **`p ∤ N`** for `N = p^{2m} + p^m + 1` and `m ≥ 1`: `N ≡ 1 (mod p)`.  This is the paper's reason for
`p` being unramified in `Z[ζ_N]`. -/
theorem not_p_dvd_card {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    ¬ p ∣ p ^ (2 * m) + p ^ m + 1 := by
  intro hd
  have hd1 : p ∣ p ^ (2 * m) := dvd_pow_self p (by omega)
  have hd2 : p ∣ p ^ m := dvd_pow_self p (by omega)
  have hA : p ∣ p ^ m + 1 := by
    have hsub := Nat.dvd_sub hd hd1
    have heq : p ^ (2 * m) + p ^ m + 1 - p ^ (2 * m) = p ^ m + 1 := by omega
    rwa [heq] at hsub
  have hone : p ∣ 1 := by
    have hsub := Nat.dvd_sub hA hd2
    have heq : p ^ m + 1 - p ^ m = 1 := by omega
    rwa [heq] at hsub
  exact hp.not_dvd_one hone

/-- **`p` and `N` are coprime**, hence `p` is unramified in `Z[ζ_N]`. -/
theorem card_coprime_p {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    Nat.Coprime (p ^ (2 * m) + p ^ m + 1) p :=
  ((Nat.Prime.coprime_iff_not_dvd hp).mpr (not_p_dvd_card hp hm)).symm

end Card

section PadicStep

/-- **The `𝔭`-adic step of Theorem 1.3.**  Let `v` be the valuation of the fraction field at a prime
`𝔭 | p` of `O = Z[ζ_N]`, written with values in `ℤ` (`𝔭` is unramified, `p ∤ N`).  Suppose

* `p^j` divides `ψ(S) ψ̄(B)²`, i.e. `j ≤ v (ψ(S) ψ̄(B) ψ̄(B))`;
* `ψ(B) ψ̄(B) = s` with `v s = e` (`v(p) = 1` and `s = p^m`), so `v(ψ(B)) + v(ψ̄(B)) = e`;
* `ψ(B)` and `ψ̄(B)` are integral at `𝔭`, so their valuations are non-negative.

Then `v(ψ(T)) ≥ ⌈j/2⌉` for `ψ(T) = ψ(S) ψ̄(B)`: `v(ψ(S)) ≥ j - 2v(ψ̄(B))` and `v(ψ(S)) ≥ 0`, so
`v(ψ(T)) ≥ max{0, j - 2e + 2v(ψ(B))} + (e - v(ψ(B)))`, which is at least `j/2` by
`valuation_arithmetic`. -/
theorem padic_step {L : Type*} [Field L] (v : L → ℤ)
    (hmul : ∀ x y, v (x * y) = v x + v y)
    {ψS ψB ψB' : L} {e j : ℤ}
    (hj0 : 0 ≤ j)
    (hBj : j ≤ v (ψS * ψB' * ψB'))
    (hprod : v ψB + v ψB' = e)
    (hB0 : 0 ≤ v ψB)
    (hB'0 : 0 ≤ v ψB')
    (hS0 : 0 ≤ v ψS) :
    v (ψS * ψB') ≥ (j + 1) / 2 := by
  have hexp : v (ψS * ψB' * ψB') = v ψS + v ψB' + v ψB' := by
    rw [hmul, hmul]
  have hlow : j - 2 * v ψB' ≤ v ψS := by
    have : j ≤ v ψS + v ψB' + v ψB' := by rw [← hexp]; exact hBj
    linarith
  have hval : v (ψS * ψB') = v ψS + v ψB' := hmul ψS ψB'
  by_cases hmax : 0 ≤ j - 2 * e + 2 * v ψB
  · have hm : j - 2 * e + 2 * v ψB ≤ v ψS := by linarith
    have hkey := valuation_arithmetic j e (v ψB)
    rw [max_eq_right hmax] at hkey
    rw [hval]
    have hu : v ψB' = e - v ψB := by linarith
    rw [hu]
    omega
  · have hm : e - v ψB > j / 2 := by omega
    have hkey := valuation_arithmetic j e (v ψB)
    rw [max_eq_left (by omega : j - 2 * e + 2 * v ψB ≤ 0)] at hkey
    rw [hval]
    have hu : v ψB' = e - v ψB := by linarith
    rw [hu]
    omega

/-- **The `𝔭`-adic step, in the divisibility form of the paper**: `p^j | ψ(S) ψ̄(B)²` is read as the
valuation inequality `j ≤ v(ψ(S)) + 2 v(ψ̄(B))`. -/
theorem padic_step_div {L : Type*} [Field L] (v : L → ℤ)
    (hmul : ∀ x y, v (x * y) = v x + v y)
    {ψS ψB ψB' : L} {e j : ℤ}
    (hj0 : 0 ≤ j)
    (hj : j ≤ v ψS + 2 * v ψB')
    (hprod : v ψB + v ψB' = e)
    (hB0 : 0 ≤ v ψB)
    (hB'0 : 0 ≤ v ψB')
    (hS0 : 0 ≤ v ψS) :
    v (ψS * ψB') ≥ (j + 1) / 2 := by
  refine padic_step v hmul hj0 ?_ hprod hB0 hB'0 hS0
  rw [hmul, hmul]
  linarith

/-- **The exponent `f = ⌈j/2⌉` is at most `m`**: Lemma 1.4 bounds `n - m = p^j` by `q = p^{2m}`, so
`j ≤ 2m`, and then `⌈j/2⌉ ≤ m` — the bound on the modulus that `congruence_final` needs. -/
theorem ceil_half_le {j m : ℤ} (hj0 : 0 ≤ j) (hj : j ≤ 2 * m) : (j + 1) / 2 ≤ m := by
  omega

end PadicStep

end SingerNorm
