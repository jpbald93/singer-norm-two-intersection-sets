# Theorem 1.1: what Lean would need, and what blocks it today

*Scope note, 6 December 2026. Nothing here is formalised beyond what the tree already had. This note
exists because "Formalise Theorem 1.1" cannot be done in one step, and the reasons are specific.*

## The statement and the proof as written

Theorem 1.1: for every line $\ell$ of $\PG(2,s^2)$ there is $a\in\F_{s^3}^*/\F_s^*$ with
$\nu(\ell)=a(2\PG(2,s)-B\cdot B)$ in $\Z[\F_{s^3}^*/\F_s^*]$.

The proof has four steps:

1. reduce to the line $\ell_1=\{x\in E^*/L^*:\Tr_{E/L}(x)=0\}$, $E=\F_{s^6}$, $L=\F_{s^2}$, since
   $\nu(c\ell_1)=\nu(c)\nu(\ell_1)$;
2. check both sides have augmentation $s^2+1=2(s^2+s+1)-(s+1)^2$;
3. for every nontrivial character $\psi$ of $A=K^*/F^*$, $K=\F_{s^3}$, show
   $\psi(\nu(\ell_1))=\sum_{x\in\ell_1}\chi(x)=g_E(\psi\circ N)/s^2=-g_K(\psi)^2/s^2=-\psi(B)^2=\psi(2A-B\cdot B)$
   by Lemmas 1.6 and 1.7 (with $m=2$);
4. Fourier inversion on $\Z[A]$.

## What the tree already proves

`SingerNorm.singer_sum` — Lemma 1.6 in the representative form, i.e. step 3's first equality, but stated
for $|E|=p^{6e}$ with $K=\F_{p^{2e}}$, so its **base field is a square of a prime power**.
`SingerNorm.hasse_davenport_two` — Lemma 1.7 for $m=2$ and odd $q$, i.e. step 3's second equality.
`SingerNorm.nuBar`, `mem_fibre_iff`, `card_H` — the map $\nu$ and its kernel.

## A numerical check of the whole chain (and of the theorem)

Both were re-computed here, in the field model of the paper, for $s=3,5,7$.

* The coefficient identity $\nu(\ell_1)=2A-B\cdot B$ holds exactly at $s=3$ and $s=5$ (all classes).
* With the trace-canonical additive character $\psi_1(x)=e^{2\pi i\Tr_{E/\F_p}(x)/p}$,
  $S=\sum_{x\in\ell_1}\chi(x)$, $g_E/s^2$, $-g_K^2/s^2$ and $-\psi(B)^2$ agree to machine precision at
  $s=3,5,7$; and $|g_K|^2=s^3$, $|\psi(B)|^2=s$ as they must be.

**The subtlety this exposes.** The three Gauss sums in step 3 live over three different fields
($E$, $K$, and the line in $A$), and each needs an additive character. The chain is only valid when the
additive character is indexed by an element of $\F_s$: the characters of $E$ that factor through
$\Tr_{E/L}$ are those with index in $L=\F_{s^2}$, the characters of $K$ are those with index in $K=\F_{s^3}$,
and the two sets meet in $\F_s$. With index $1$ the chain holds (checked); with an index outside $\F_s$ it
does not (checked: at $s=3$ the index $324$ gives a different value). So the paper's chain is correct for
the trace-canonical character, and a Lean proof has to say so — the paper's sentence is true but does not
name the character.

## The four things a Lean proof needs

1. ~~**The Singer lemma at an arbitrary prime-power base.**~~ **DONE, 6 December.** `singer_sum` is now
   stated for $|E|=q^3$ with $K=\F_q$, $q=p^n$ arbitrary, so it applies at both levels of Theorem 1.1.
   The re-parametrisation touched the whole of `Singer.lean`; the only real work was `card_Kset`, which
   now counts the fixed points through the $(q-1)$-th roots of unity in $E^*$ and the gcd, instead of the
   `card_unitsPow` argument that needed a sixth power.
2. ~~**The trace-zero counts.**~~ **DONE, 6 December.** In `lean/SingerNorm/Trace.lean`:
   `card_ker_tr3` proves that for a field with $q^3$ elements ($q=p^n$) the trace $x+x^q+x^{q^2}$ has
   exactly $q^2$ zeros, and the two instances are named: `card_trace_zero_E` ($E=\F_{s^6}$, $q=s^2$,
   so $s^4$ zeros over $L=\F_{s^2}$) and `card_trace_zero_K` ($K=\F_{s^3}$, $q=s$, so $s^2$ zeros over
   $\F_s$). The route is the additive Hilbert 90 the note asked for, in a form that does not degenerate
   at $p=3$: the trace is additive, lands in $\F_q$ and is $\F_q$-homogeneous, so it is onto $\F_q$
   as soon as it is not identically zero — and it is not, because $X+X^q+X^{q^2}$ has degree $q^2<q^3$
   and cannot vanish on all of $E$ (`exists_tr3_ne_zero`; the usual resolvent $z=(2x+x^q)/3$ is not
   used). Fixing $w$ with $\tr3 w=1$ gives a bijection $\ker\tr3\times\F_q\to E$, $(k,a)\mapsto
   k+a\,w$, hence $|\ker|=q^2$. The "$q-1$ copies of the line" is then proved too: the trace-zero
   units number $q^2-1$ (`card_traceZero_units`), the units of $\F_q^*$ act on them freely by
   multiplication (`traceZeroSmul`, `traceZeroMulAction`), Burnside's lemma gives $q+1$ orbits
   (`card_traceZero_orbits`), and `card_line_E` reads that at $q=s^2$ as the line $\ell_1$ of $s^2+1$
   points. So both $\#\ell_1=s^2+1$ and $\#B=s+1$ are consequences of proved theorems, not missing
   pieces.
3. ~~**Fourier inversion over $A=K^*/\F_s^*$.**~~ **DONE, 6 December, in the abstract form.** The note's estimate
   was wrong about Mathlib, and the correction belongs in the record: Mathlib *does* have the machinery —
   `MulChar.sum_eq_zero_of_ne_one` (the first orthogonality), the duality file `MulChar/Duality.lean`
   (finiteness of the character group, `exists_apply_ne_one_of_hasEnoughRootsOfUnity`, and the count
   `Nat.card (MulChar A ℂ) = Nat.card A`) and `DirichletCharacter/Orthogonality.lean`, which proves the
   second orthogonality for `ZMod n`. So the work was not building a dual group: `lean/SingerNorm/Fourier.lean`
   proves, for a finite abelian group $A$, that two integer-valued functions with the same character sums at
   every nontrivial character and the same augmentation are equal (`eq_of_fourier_eq_int`), through
   `sum_char_eq_zero` (the $\psi\ne1$ trick), `sum_char_one`, and a double sum that collapses the kernel.
   **The instantiation is done too** (`Instantiation.lean`): `fourier_at_A` is the inversion at
   $A=E^*/\F_s^*$; `char_sum_fibre` says that for any homomorphism $\varphi:G\to A$ the weighted sum of the
   fibre-count function is the sum of $\psi\circ\varphi$ over the set; and `char_sum_normImage` reads that at
   $\varphi=\bar\nu$, i.e. $\psi(\nu(\ell_1))=\sum_{x\in\ell_1}\chi(x)$ with $\chi=\psi\circ N$. What is *not*
   done is the coefficient side — $2A-B\cdot B$ as a function on $A$ — and the division by $|K^*|=q-1$.
4. ~~**The coefficient side.**~~ **DONE, 6 December.** `lean/SingerNorm/Coefficients.lean` builds the product
   `B·B` and the element `2A − B·B` as coefficient functions on any finite abelian group `A` (`prodCoeff`,
   `twoAminusBB`), proves their augmentations (`|B|²` and `2|A| − |B|²`), their character sums (`ψ(B)²` for every
   `ψ`, `−ψ(B)²` for every `ψ ≠ 1`), and `eq_twoAminusBB`: an integer-valued function on `A` with augmentation
   `2|A| − |B|²` and character values `−ψ(B)²` at every nontrivial character *is* `2A − B·B`. At `K = F_{s³}` it
   builds the line `B` as the set of `F_s^*`-classes of trace-zero units of `K`, reads `|B| = s+1` off the orbit
   count of `Trace.lean` (`card_lineB`, whose key step is `orbit_eq_of_mk_eq`: two trace-zero units with the same
   class lie in the same `F_s^*`-orbit), computes `|K^*/F_s^*| = (s³−1)/(s−1) = s²+s+1` (`card_quotient`), and
   reads off the augmentation `2(s²+s+1) − (s+1)² = s²+1` (`sum_twoAminusBB_lineB`). `sum_normImage` gives the
   left-hand side the same augmentation — the coefficients of `ν(S)` sum to `|S|`, at `S = ℓ₁` to `s²+1`. What is
   not group-ring bookkeeping: what is left of the analytic identity is the identification of the two
   characters, see item (5).

## Verdict

5. ~~**The Gauss sums of the chain.**~~ **DONE, 6 December, in `GaussIdentity.lean`.** Three pieces. The
   division by `q − 1`: `sum_traceZero_eq_card_mul` shows that a function on the trace-zero units that is
   constant on the orbits of `F_q^*` sums to `q − 1` times its sum over the `q + 1` classes (`card_orbit`,
   `smul_eq_self_imp_one`: the action is free, so every orbit has `q − 1` elements), and
   `sum_traceZero_indicator` identifies the sum over the trace-zero elements with the sum over the units.
   With those, `sum_orbits_eq_gauss_div` is Lemma 1.6 with the division: the sum over the line of a
   nontrivial character trivial on `F_q^*` is `g/q`. Second, the field the second application needs:
   `card_Ksub_cubic` proves that `K = F_{s^3}` inside `E = F_{s^6}` has exactly `s^3` elements (its units are
   the `F_s`-fixed units of `E`, counted by `card_unitsPow`). Third, the two instantiations and the
   assembly: `sum_line_E` reads the sum over `ℓ₁` as `g_E/s²`, `sum_line_K` the sum over `B` as `g_K/s`, and
   `line_sum_identity` puts them together with Lemma 1.7's `g_E = −g_K²`: once the character of `E^*` is the
   character of `K^*` composed with the norm, the additive characters are matched through the trace, and the
   triviality hypotheses hold, the two line sums satisfy `∑_{ℓ₁} χ = −(∑_B ψ)²`.

   What is *not* done is exactly that identification of the characters — the transport `χ_E = χ_K ∘ N` with
   its triviality on `F_{s²}^*`, and the choice of additive character indexed in `F_s` that the three Gauss
   sums of the chain need — and the transport of `ν(ℓ₁)` from `Z[E^*/F_s^*]` to `Z[K^*/F_s^*]`. Those are
   hypotheses of `line_sum_identity`, and they are character-theoretic bookkeeping, not Gauss sums.

   **Verdict (rewritten again, 6 December, after the character transport).** The character transport is
   now in the tree, in `Transport.lean`, and it was not bookkeeping: writing Singer's lemma with the
   additive character only "factoring through the trace" left a hypothesis — `ψ (tr3 x) = ψ x` — that is
   unsatisfiable in odd characteristic, so the lemma was vacuous there. It is now stated with the
   character of the subfield composed with the trace (`FactorsThroughTrace`), which is what the proof
   uses and what the paper's sentence says, and the transport builds `χ_E = χ_K ∘ N` (nontrivial by the
   surjectivity of the norm, trivial on `F_{s²}^*`), `ψ_E = ψ ∘ Tr_{E/K}` with its matching through the
   trace chain, and `g_E = −g_K²` by Lemma 1.7 at `E/K`; `line_sum_identity_transport` then gives
   `∑_{ℓ₁}χ = −(∑_Bψ)²` with no character hypotheses. `TransportLine.lean` then carries the norm image
   into `Z[K^*/F_s^*]` — `chiField`, `normClass`, `transCoeff`, character sums `−(ψ(B))²`, augmentation
   `s²+1` — and `transCoeff_eq_twoAminusBB` identifies it with `2A − B·B` by Fourier inversion. That is
   Theorem 1.1 for the line `ℓ₁`, with `a = 1`. The general line is in the tree too, 7 December,
   in `TransportGeneral.lean`: `mulShift` (the coefficient function of `g·X`), `sum_mulShift`,
   `mulShift_char`, `normClass_mul`, `transCoeffMul` (the fibre count of `ν(cℓ₁)`), `transCoeffMul_eq`
   (it is `mulShift (ν c) transCoeff`), and `transCoeffMul_eq_mulShift_twoAminusBB` /
   `exists_transCoeffMul`, so `ν(cℓ₁) = ν(c)(2A − B·B)`. Theorem 1.1 for a general line is now
   machine-checked, for odd characteristic and for the additive character the chain requires.
   Theorem 1.3 remains unformalised, but its proof is now partly in the tree: `Congruence.lean` has the group-ring layer (`conv` with `sum_conv`/`conv_char`, `lineCount` = `F = S·ν(ℓ₁)^{(-1)}` with `lineCount_eq_count` and `char_lineCount`), the writing `F = mA + p^j X`, the valuation arithmetic `max{0,j-2e+2v}+(e-v) ≥ j/2`, and the final step `congruence_final`. `Padic.lean` adds the `𝔭`-adic step at a prime (`v(ψ(T)) ≥ ⌈j/2⌉` from `p^j | ψ(S)ψ̄(B)²` and `ψ(B)ψ̄(B) = s`), plus `p ∤ N` (`not_p_dvd_card`, `card_coprime_p`); `ValuationZN.lean` **builds the valuation** at a height-one prime of any Dedekind domain (`heightOneVal`, multiplicative and non-negative) and runs the step on it (`padic_step_dedekind`), and proves `Φ_N` separable modulo `p` when `p ∤ N` (`separable_cyclotomic_zmod`). `DedekindStep.lean` then formalises **Dedekind's factorisation step** itself: Kummer–Dedekind gives `ramificationIdx_eq_one_of_separable_minpoly` (the prime over `p` that corresponds to a factor of a separable reduction has index `1`, through `multiplicity_eq_one_of_mem_normalizedFactors_squarefree`), `count_coe_eq_count_normalizedFactors` and `heightOneVal_eq_ramificationIdx` identify the valuation with that index, and `heightOneVal_algebraMap_eq_one_of_separable_minpoly` / `heightOneVal_eq_one_of_adjoin_eq_top` give `v_𝔭(p) = 1` at every prime over `p`. `Lemma14.lean` carries the divisibility of Lemma 1.4 itself: a finite projective plane of order `q` as a structure, the counting identities for `P ∉ K` and `P ∈ K` (`sum_hit_eq_card`, `sum_hit_eq_card_add`), and `lemma14_divisibility` — `n-m ∣ q` when every line meets `K` in `m` or in `n>m` points and both occur; the proof is plane-axiomatic, so it is the lemma for every plane of order `q`. Missing: the cyclotomic identification `𝓞 K = ℤ[ζ_N]` for general `N` — the tree states the Dedekind step for a generator of the ring of integers, and Mathlib has that identification for prime-power levels only — and the second sentence of Lemma 1.4 (`n-m=1` forces `K` or its complement to be a single point). What is now known, and was not before, is exactly where the difficulty sits, that the
   chain's arithmetic is correct, that every counting statement and every Gauss sum the chain needs is proved,
   that the Fourier inversion is a theorem, that `2A − B·B` is a theorem with the augmentation and the
   character values the proof requires, and that the identity of the two line sums follows from the
   character transport alone.
