# PIN — the Singer-norm Lean tree (partial)

| | |
|---|---|
| repository | https://github.com/jpbald93/singer-norm-two-intersection-sets --- public; the tag of record is the release that carries `Paper-Singer-deposit.zip`, and `lean/` is the tree inside the deposit, and `lean/PIN.md` pins it |
| toolchain | `leanprover/lean4:v4.25.0` |
| Mathlib | commit `1ccd71f89cbbd82ae7d097723ce1722ca7b01c33` (tag `v4.25.0`) |
| build | `lake build SingerNorm`: **3291 jobs, exit 0** (`BUILD.log` records the build at v1.10.0, 3236 jobs; the extra jobs are `TransportGeneral.lean`, `Congruence.lean`, `Padic.lean`, `ValuationZN.lean`, `DedekindStep.lean`, `Lemma14.lean` and `HasseDavenportEven.lean`, the third to last importing `Mathlib.RingTheory.DedekindDomain.Factorization`, `Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind` and `Mathlib.Algebra.BigOperators.Group.Finset.Basic`) |
| warnings | 32 linter notices, all Lean's unused-section-variable and unused-simp-argument lint and none an error: 1 in `Basic.lean`, 10 in `Singer.lean`, 4 in `HasseDavenport.lean`, 3 in `Trace.lean`, 9 in `Transport.lean`, 4 in `TransportLine.lean`, 1 in `Instantiation.lean`; `Coefficients.lean`, `GaussIdentity.lean`, `TransportGeneral.lean`, `Congruence.lean`, `Padic.lean`, `ValuationZN.lean`, `DedekindStep.lean`, `Lemma14.lean` and `HasseDavenportEven.lean` add none |
| axioms | 264 `REQUIRED` declarations, every one on a subset of `[propext, Classical.choice, Quot.sound]` (`AXIOMS.log`) |
| sorries | none; the gate fails on `sorry`, `admit`, `native_decide` and on the `#print axioms` escapes |
| tamper | 53/53 planted defects rejected, real tree byte-identical (`tests/tamper.sh`) |

## Scope

This tree is **partial**: it proves Lemma 1.5 in full; Lemma 1.6 in the representative form, for `E` of
order `q^3` with `q = p^n` an arbitrary prime power; Lemma 1.7 in the case `m = 2` at every `q` (odd `q` in `HasseDavenport.lean`, `q = 2^n` in `HasseDavenportEven.lean`: the absolute trace, the telescoping identity `atr (N x/(Tr x)²) = 1`, the index-two structure of `{d² + d}` and the two inner sums, with no Artin–Schreier theory); the
counting step of Theorem 1.1 (the trace-zero counts and the line `ℓ₁`); the Fourier inversion on a finite
abelian group and its instantiation at `A = E^*/F_s^*`; the coefficient side `2A − B·B` with the line `B` of
`PG(2,s)`; and, since 6 December, the Gauss sums of the chain — the division by `q − 1` in the two
applications of Lemma 1.6, the count `|F_{s^3}| = s^3` inside `F_{s^6}`, the two line sums `g_E/s²` and
`g_K/s`, and the assembled identity `∑_{ℓ₁} χ = −(∑_B ψ)²`; and the character transport itself
(`Transport.lean`): `χ_E = χ_K ∘ N`, nontrivial because the norm is onto `K` and trivial on `F_{s²}^*`;
`ψ_E = ψ ∘ Tr_{E/K}` with the additive matching through the trace chain; `g_E = −g_K²` at `E/K`; and
`line_sum_identity_transport`, the line-sum identity with no character hypotheses left; and the transport of
`ν(ℓ₁)` into `Z[K^*/F_s^*]` (`TransportLine.lean`): `transCoeff_eq_twoAminusBB` identifies the coefficient
function of `ν(ℓ₁)` with `2A − B·B` — Theorem 1.1 for the line `ℓ₁`, with `a = 1`; and, since
7 December, the general line (`TransportGeneral.lean`): `mulShift` (the coefficient function of `g·X` on
`ℤ[A]`), `sum_mulShift` and `mulShift_char` (its augmentation and its character law `ψ(gX) = ψ(g)ψ(X)`),
`normClass_mul` (the class of the norm is multiplicative on units), `transCoeffMul` (the fibre-count
function of `ν(cℓ₁)` itself) and `transCoeffMul_eq` (it is `mulShift (ν c) transCoeff`), so
`transCoeffMul_eq_mulShift_twoAminusBB` gives `ν(cℓ₁) = ν(c)(2A − B·B)`: Theorem 1.1 for every line of
`PG(2,s²)`, the lines being by definition the sets `cℓ₁`, with `exists_transCoeffMul` its existential
form. Theorem 1.3 is **partial**, and `Congruence.lean` holds the group-ring layer of its proof: the product
`conv` in `Z[A]` with `sum_conv` and `conv_char`, `lineCount` (= `F = S·ν(ℓ₁)^{(-1)}`) with
`lineCount_eq_count` and `char_lineCount`, `exists_zeroOne_of_two_values` (`F = mA + p^j X`),
`valuation_arithmetic`, and `congruence_final`, the last step `N T(a) ≡ |T|`, `N ≡ s+1` giving
`T(a) ≡ |S| (mod p^f)`; and `Padic.lean` holds the `𝔭`-adic step at a prime (`padic_step`:
`v(ψ(T)) ≥ ⌈j/2⌉`, `padic_step_div`, `ceil_half_le`) and `p ∤ N` (`not_p_dvd_card`, `card_coprime_p`); and `ValuationZN.lean` builds the valuation at a
height-one prime of any Dedekind domain (`heightOneVal`, multiplicative and non-negative), runs the step on
it (`padic_step_dedekind`), and proves `Φ_N` separable mod `p` when `p ∤ N` (`separable_cyclotomic_zmod`).
`Lemma14.lean` carries the divisibility of Lemma 1.4: a finite projective plane as a structure (`Plane`,
with `q+1` points on a line, `q+1` lines through a point and the two uniqueness axioms), the counting
identities `sum_hit_eq_card` (`x(n-m)=|K|-(q+1)m` for `P ∉ K`) and `sum_hit_eq_card_add`
(`y(n-m)=|K|+q-(q+1)m` for `P ∈ K`), and `lemma14_divisibility`: `n-m ∣ q` when every line meets `K` in
`m` or in `n>m` points and both occur. The proof needs no Desarguesian input, so it is the lemma for every
plane of order `q`; the instantiation at `PG(2,q)` and the lemma's second sentence (`n-m=1` forces `K` or
its complement to be a single point) are not formalised. And `DedekindStep.lean` carries the Dedekind step itself: Kummer–Dedekind gives ramification
index `1` at each prime over `p` when the reduction is separable
(`ramificationIdx_eq_one_of_separable_minpoly`, with `multiplicity_eq_one_of_mem_normalizedFactors_squarefree`),
`count_coe_eq_count_normalizedFactors` and `heightOneVal_eq_ramificationIdx` identify the valuation with
that index, and `heightOneVal_algebraMap_eq_one_of_separable_minpoly` /
`heightOneVal_eq_one_of_adjoin_eq_top` give `v_𝔭(p) = 1` at every prime over `p`. What is missing is the
cyclotomic identification `𝓞 K = ℤ[ζ_N]` for general `N` (the tree states the step for a generator `θ` of
the ring of integers, which Mathlib identifies as `ℤ[ζ_N]` for prime-power levels only), and Lemma 1.4's
`n-m ∣ q`. The `m = 2` case of Lemma 1.7 is proved at every `q`. See
`COVERAGE.md` and `THEOREM_11_SCOPE.md`.
