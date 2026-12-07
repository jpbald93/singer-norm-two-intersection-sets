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

/-- A small arithmetic lemma: `2k ≥ j` gives `k ≥ ⌈j/2⌉`, which is `(j+1)/2` with integer division. -/
theorem half_le_of_two_mul {j k : ℤ} (h : 2 * k ≥ j) : k ≥ (j + 1) / 2 := by
  omega

/-- **The `𝔭`-adic step of Theorem 1.3.**  Let `v` be the valuation at a prime `𝔭 | p` of `O = Z[ζ_N]`,
written with values in `ℤ` (as it is at an unramified prime).  Suppose

* `p^j` divides `ψ(S) ψ̄(B)²`, i.e. `j ≤ v (ψ(S) ψ̄(B) ψ̄(B))`;
* `ψ(B) ψ̄(B) = s` with `v s = e` (`v(p) = 1` and `s = p^m`), so `v(ψ(B)) + v(ψ̄(B)) = e`;
* `ψ(S)` is integral at `𝔭`, so `v(ψ(S)) ≥ 0`.

Then `v(ψ(T)) ≥ ⌈j/2⌉` for `ψ(T) = ψ(S) ψ̄(B)`: `v(ψ(S)) ≥ j - 2v(ψ̄(B))` and `v(ψ(S)) ≥ 0`, so
`v(ψ(T)) ≥ max{0, j - 2e + 2v(ψ(B))} + (e - v(ψ(B)))`, which is at least `j/2` by
`valuation_arithmetic`.  The integrality of `ψ(B)` is not needed for this inequality. -/
theorem padic_step_core {L : Type*} [CommMonoid L] (v : L → ℤ)
    {ψS ψB ψB' : L} {e j : ℤ}
    (hm1 : v (ψS * ψB' * ψB') = v ψS + v ψB' + v ψB')
    (hm2 : v (ψS * ψB') = v ψS + v ψB')
    (hBj : j ≤ v (ψS * ψB' * ψB'))
    (hprod : v ψB + v ψB' = e)
    (hS0 : 0 ≤ v ψS) :
    v (ψS * ψB') ≥ (j + 1) / 2 := by
  have hu : v ψB' = e - v ψB := by linarith [hprod]
  -- the paper's lower bound `max{0, j - 2e + 2v} + (e - v)` for `v(ψ(S)) + v(ψ̄(B))`
  have hcore : max 0 (j - 2 * e + 2 * v ψB) ≤ v ψS := by
    refine max_le hS0 ?_
    linarith [hprod, hBj, hm1]
  have hkey := valuation_arithmetic j e (v ψB)
  rw [hm2, hu]
  refine half_le_of_two_mul ?_
  rcases le_or_gt 0 (j - 2 * e + 2 * v ψB) with h | h
  · rw [max_eq_right h] at hkey
    linarith [hkey, hcore]
  · rw [max_eq_left (by omega : j - 2 * e + 2 * v ψB ≤ 0)] at hkey
    linarith [hkey, hcore]

/-- **The `𝔭`-adic step of Theorem 1.3.**  Let `v` be the valuation at a prime `𝔭 | p` of `O = Z[ζ_N]`,
written with values in `ℤ` (as it is at an unramified prime).  Suppose

* `p^j` divides `ψ(S) ψ̄(B)²`, i.e. `j ≤ v (ψ(S) ψ̄(B) ψ̄(B))`;
* `ψ(B) ψ̄(B) = s` with `v s = e` (`v(p) = 1` and `s = p^m`), so `v(ψ(B)) + v(ψ̄(B)) = e`;
* `ψ(S)` is integral at `𝔭`, so `v(ψ(S)) ≥ 0`.

Then `v(ψ(T)) ≥ ⌈j/2⌉` for `ψ(T) = ψ(S) ψ̄(B)`: `v(ψ(S)) ≥ j - 2v(ψ̄(B))` and `v(ψ(S)) ≥ 0`, so
`v(ψ(T)) ≥ max{0, j - 2e + 2v(ψ(B))} + (e - v(ψ(B)))`, which is at least `j/2` by
`valuation_arithmetic`.  The integrality of `ψ(B)` is not needed for this inequality. -/
theorem padic_step {L : Type*} [CommMonoid L] (v : L → ℤ)
    (hmul : ∀ x y, v (x * y) = v x + v y)
    {ψS ψB ψB' : L} {e j : ℤ}
    (hBj : j ≤ v (ψS * ψB' * ψB'))
    (hprod : v ψB + v ψB' = e)
    (hS0 : 0 ≤ v ψS) :
    v (ψS * ψB') ≥ (j + 1) / 2 :=
  padic_step_core v (by rw [hmul, hmul]) (hmul _ _) hBj hprod hS0

/-- **The `𝔭`-adic step, in the divisibility form of the paper**: `p^j | ψ(S) ψ̄(B)²` is read as the
valuation inequality `j ≤ v(ψ(S)) + 2 v(ψ̄(B))`. -/
theorem padic_step_div {L : Type*} [CommMonoid L] (v : L → ℤ)
    (hmul : ∀ x y, v (x * y) = v x + v y)
    {ψS ψB ψB' : L} {e j : ℤ}
    (hj : j ≤ v ψS + 2 * v ψB')
    (hprod : v ψB + v ψB' = e)
    (hS0 : 0 ≤ v ψS) :
    v (ψS * ψB') ≥ (j + 1) / 2 := by
  refine padic_step v hmul ?_ hprod hS0
  rw [hmul, hmul]
  linarith

/-- **The exponent `f = ⌈j/2⌉` is at most `m`**: Lemma 1.4 bounds `n - m = p^j` by `q = p^{2m}`, so
`j ≤ 2m`, and then `⌈j/2⌉ ≤ m` — the bound on the modulus that `congruence_final` needs. -/
theorem ceil_half_le {j m : ℤ} (hj : j ≤ 2 * m) : (j + 1) / 2 ≤ m := by
  omega

end PadicStep

end SingerNorm
