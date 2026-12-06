# Coverage: the Lean tree against the paper's numbered statements

The pipeline's rule (paper-lean-formalisation, "Decide the scope first") is that Lean takes the
arithmetic core and the geometry stays in prose. This file is the statement sheet: one row per
numbered statement of the paper, with what the tree proves and what it does not.

| statement | Lean counterpart | status |
|---|---|---|
| Lemma 1.5 (norm map) | `SingerNorm.nuBar`, `SingerNorm.H`, `SingerNorm.mem_fibre_iff`, `SingerNorm.card_H` | **FULL** — `ν` descends to a homomorphism `G → A`, its kernel is `H`, the fibres are the `H`-cosets, and `|H| = s²−s+1` (via `card_P`, `card_H_mul` and the new `card_pow_eq_one_eq_gcd`) |
| Lemma 1.6 (Singer lemma) | `SingerNorm.tr3`, `SingerNorm.Kset`, `SingerNorm.card_Kset`, `SingerNorm.gauss`, `SingerNorm.singer_sum` | **FULL in the representative form, for every prime power `q`** — for `χ` nontrivial and trivial on the subfield `F_q` and `ψ` factoring through the trace and nontrivial on `F_q`, `∑_{x : tr3 x = 0} χ x = (q−1)/q · ∑_x χ x ψ x`; the division by `q−1` that turns the element sum into the sum over the line `D = E*/K*` is the elementary bookkeeping the paper records, not a separate Lean theorem. Since the 6 December generalisation the statement holds for `E` of order `q³` with `q = p^n` arbitrary (before: only `q = p^{2e}`), which is what the second application in Theorem 1.1 (`K = F_{s³}` over `F_s`) needs |
| Lemma 1.7 (Davenport–Hasse) | `SingerNorm.Ksub`, `SingerNorm.tr2`, `SingerNorm.norm2`, `SingerNorm.count_in_Ksub`, `SingerNorm.count_in_K`, `SingerNorm.isSquare_of_mem_Ksub`, `SingerNorm.card_fibre`, `SingerNorm.hasse_davenport_two` | **FULL for `m = 2` and odd `q`** — the quadratic extension `F_q ⊂ F_{q^2}` as a `Subfield`, the relative trace and norm, both counts `#{y ∈ K : y(u−y)=v} = 1 + χ₂(u²−4v)` and `#{x ∈ E : Tr x = u, N x = t} = 1 − χ₂(u²−4t)`, and the relation `g_E(χ∘N, ψ∘Tr) = −(g_K(χ, ψ))²` for every nontrivial `χ` and every `ψ`, by decomposing over the trace fibres, expanding `g_K²` and matching the inner sums. The general `m`, and even `q`, are not formalised |
| The trace-zero counts (proof of Theorem 1.1, step 2) | `SingerNorm.tr3Add`, `SingerNorm.card_Kadd`, `SingerNorm.exists_tr3_ne_zero`, `SingerNorm.tr3_surjective_on_Kset`, `SingerNorm.exists_tr3_eq_one`, `SingerNorm.card_ker_tr3` | **FULL** — for a field with `q³` elements, `q = p^n`, the trace `x + x^q + x^(q²)` is onto `F_q` (so each fibre is a coset of the kernel) and `#{x : tr3 x = 0} = q²`; the proof is additive Hilbert 90, with a bijection `ker tr3 × F_q ≅ E`, `(k, a) ↦ k + a·w` for a fixed `w` with `tr3 w = 1`; the non-vanishing of the trace is the degree argument that also covers `p = 3` |
| The two counts of the paper (`\#\ell_1`, `|B|`) | `SingerNorm.card_trace_zero_E`, `SingerNorm.card_trace_zero_K` | **FULL** — `E = F_{s^6}` with `q = s²` gives `s⁴` zeros over `L = F_{s²}`, and `K = F_{s^3}` with `q = s` gives `s²` zeros over `F_s` |
| The trace-zero units and the line `ℓ₁` | `SingerNorm.card_traceZero_units`, `SingerNorm.card_unitsPow_cube`, `SingerNorm.traceZeroSmul`, `SingerNorm.traceZeroMulAction`, `SingerNorm.card_traceZero_orbits`, `SingerNorm.card_line_E` | **FULL** — the trace-zero set on the units has `q² − 1` elements, `F_q^*` acts freely on it by multiplication, and Burnside's lemma gives `q + 1` orbits; at the paper's parameters (`q = s²`) the line `ℓ₁` has `s² + 1` points |
| Fourier inversion on `A` (proof of Theorem 1.1, step 3) | `SingerNorm.card_mulChar`, `SingerNorm.sum_char_eq_zero`, `SingerNorm.sum_char_one`, `SingerNorm.eq_zero_of_fourier`, `SingerNorm.eq_of_fourier_eq`, `SingerNorm.eq_of_fourier_eq_int` | **FULL, in the abstract form** — for a finite abelian group `A`, two integer-valued functions with the same character sums at every nontrivial character and the same augmentation are equal; the two orthogonality relations are `MulChar.sum_eq_zero_of_ne_one` (Mathlib) and `sum_char_eq_zero` (the `ψ ≠ 1` trick). What is *not* formalised is the instantiation at `A = K^*/F_s^*`: the identification of `ψ(ν(ℓ₁))` with the trace-zero character sum, and the division by `|K^*| = q − 1` |
| The character of the norm image (proof of Theorem 1.1, step 3b) | `SingerNorm.char_sum_fibre`, `SingerNorm.normImage`, `SingerNorm.char_sum_normImage`, `SingerNorm.fourier_at_A` | **FULL** — for any homomorphism `φ : G →* A` and any finite set of points, the weighted sum of the fibre-count function is the sum of `ψ ∘ φ` over the set (`char_sum_fibre`); at `φ = ν̄` this is `ψ(ν(ℓ₁)) = ∑_{x∈ℓ₁} χ(x)` with `χ = ψ ∘ N` (`char_sum_normImage`); and `fourier_at_A` is the inversion at `A = E^*/F_s^*`. The proof is written out at the concrete types because unfolding the quotient group against the abstract statement overflows Lean's heartbeat budget |
| Theorem 1.1 (norm image of a line) | — | none; its proof needs Lemmas 1.6 and 1.7, the counts above, the inversion and the character of the norm image (both proved above), and the coefficient side of `2A − B·B` plus the division by `q − 1` |
| Theorem 1.3 (congruence) | — | none; the valuation step in `Z[ζ_N]` is not formalised |
| Lemma 2.4, 2.5, Theorem 2.6, Corollary 2.7, Lemma 2.8, Proposition 2.11 | — | none (classification, geometry, and solver-reported infeasibility stay in prose) |

**What the tree does prove, and how it is used.** `unitsPow` models the units of `F_s`, `F_{s^2}`,
`F_{s^3}` inside `F_{s^6}` as the fixed points of `x ↦ x ^ (s^k)`; `nu` is `x ↦ x ^ (s^3+1)`;
`nu_mem_Kunits` shows its values lie in `F_{s^3}`; `nu_mem_Aunits_of_mem_Lunits` shows it is constant on
`F_{s^2}`-cosets up to `F_s`; `nuBar` is the induced map `G → A`; `H` is its kernel. That is the
"ν induces a surjective homomorphism G → A whose kernel H has order s²−s+1, and the orbits of H are
the fibres of ν" of Lemma 1.5, minus the two counting statements.

**Named gap.** Theorems 1.1 and 1.3 are still not formalised. Theorem 1.1 has both analytic inputs ---
Lemma 1.6, where the Gauss sum enters, and Lemma 1.7 in the case `m = 2` over odd `q`, which is the case its
proof uses --- and, since 6 December, its counting step: the trace-zero counts at both levels, the `s^2−1`
copies of the line, and the `s^2+1` points of `ℓ₁`. What the tree does not do is carry them to the
conclusion: the inversion, its instantiation at `A`, and the character-of-the-image identity are proved, but
the coefficient side — `2A − B·B` as a function on `A` — and the division by `|K*| = q−1` are not formalised,
and the `m = 2` case of Lemma 1.7 is proved over odd `q` only. Theorem 1.3 additionally
needs the valuation in `Z[ζ_N]`. `LEAN_L17_SCOPE.md` in the deposit records the elementary proof of the
`m = 2` case and the four Lean lemmas it decomposes into, all four of which are now in the tree.
