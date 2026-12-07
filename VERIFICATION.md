# VERIFICATION — what was run, what was re-run, and what was not

This paper has a **partial Lean development**, described in §7, and makes no claim of full formal
verification. The fifteen-layer Lean battery of the series therefore does not apply: layers 4–15
presuppose a tree that proves the paper's numbered statements, and this one proves the statements §7
lists and no others. Nothing in this record or in the paper says that a theorem of the paper is
machine-checked when it is not. What was verified is the mathematics by reading, the literature by
search, every number by re-running the archive's own programs, and the part of the Lean tree that §7
describes, by its own gate and axiom audit.

## 1. The record of the run

| stage | artifact | outcome |
|---|---|---|
| 1 novelty gate | `GATE.md`, `SCOUT.md` | 22 rows: 12 `NONE-FOUND`, 4 `EXISTS-PARTIAL` with a named gap, 6 `EXISTS-FULL` (all lemmas or results the paper does not claim); decision `REFRAME` |
| 2 pre-review | `REVIEW_TRIAGE.md`, `reviews/` | three model families, ten section-parts each, blind to each other; every finding dispositioned |
| 3 formalisation | `lean/`, `lean/COVERAGE.md`, `lean/PIN.md` | a partial tree: 264 declarations, gate PASS, no `sorry`, three standard axioms; §7 says statement by statement what it proves |
| 4 battery | `lean/gate.sh`, `lean/tests/tamper.sh` | the parts that apply to a partial tree: gate, axiom audit, forbidden-token scan, 48 planted defects rejected; layers 4–15 not applied (no tree for the paper's statements) |
| 5 house format | `paper/PAPER.md`, `paper/paper.tex`, the PDF, `FORMAT_CHECK.log` | 17 pages, 13 numbered sections, 249-word abstract, 20 references, 0 format fails |
| 6 deposit | this repository, `Paper-Singer-deposit.zip` | self-verifying archive at the repository root, in the same commit as the tag |
| 7 hand-back | the task's report to the author | seven blocks: what is new, what was fixed, what is not proved, what was re-run, the decisions that are his |

## 2. What was re-run for this deposit

Every numerical claim of the paper was re-executed from the supplementary archive on the machine that
produced this deposit, not taken on trust. The logs are in `paper`-independent files at the root and in
`liftlogs/`.

| claim | program | result of the re-run | agrees? |
|---|---|---|---|
| ν(ℓ₁) = 2A − B·B exactly, and C/Int(C) for odd s, for s ∈ {2,3,4,5,7,8,9,11,16} (Thm 2.4, Rem. 4.1) | `check/norm_identity.py` | true for all nine s; oval, |Ext|, |Int| and both identities true wherever s is odd | yes |
| 14, 26, 62 two-intersection sets for p = 2,3,5; 48 for s=4 with types (1,5),(12,16),(3,7),(10,14) (Rem. 6.1(2),(4)) | `check/brute.c` + `check/classify_all.py` | 14 / 26 / 62 sets, all lines or complements; 48 = 21 + 21 + 3 + 3, exactly the stated types | yes |
| type (75,91) for the index-3 orbits at s=16 (Rem. 6.1(4)) | `check/index3_s16.py` | three cosets, line intersection numbers [75, 91], |S| = 91 ≡ 3 mod 4, lines of PG(2,16) meet S in 3 or 7 points | yes |
| 12090 projected vectors in 314 orbits (Prop. 2.11) | `check/s9_project_mitm.py` | 12090 vectors, 314 orbits, 3 is a multiplier of ν(ℓ₁) modulo 13 | yes |
| all 314 lifts infeasible, first (HiGHS) model, with a unital control | `check/s9_lift_highs.py` | `liftlogs/`: four parallel batches over the 314 classes (216, 267, 310, 313), **314/314 reported Infeasible**, median 3.08 s, slowest 427.6 s, 1.27 CPU hours in total; the control (a line of PG(2,9), values {1,10}) is Optimal in 0.15 s | yes |

The programme versions and the exact commands are in `PIN.md`. The re-run used freshly regenerated
`s9_data.json` from the meet-in-the-middle projection, so the lift inputs are the archive's independent
ones, not the ones the paper's CP-SAT run used.

## 3. What was not re-run

- **The CP-SAT lifts.** The two CP-SAT models (314 classes each, plus the symmetry-broken rerun) were not
  repeated; only the independently written HiGHS model was re-run. The paper reports both and says the
  two agree on the 14 classes solved twice.
- **The 2^31 brute-force search for p=5.** The Gray-code enumeration over all 2^31 subsets is the one the
  archive reports; the re-run repeated the all-subsets classification for s=2,3,4,5 through `brute.c`,
  which for s=5 is the same 2^31 enumeration, and it reproduced 62.
- **The literature search** was not repeated by a second reader. Its gaps are stated in `SCOUT.md` §4.
- **No infeasibility certificate exists** for either solver, so nothing in Section 8 of the paper can be
  checked without trusting a solver. The paper says so in its own words, and the review record repeats it.

## 4. What the run could not establish

1. That no prior source contains the identity ν(ℓ) = a(2A − B·B) as stated. The search found none and
   states its gaps; a private or unindexed statement would be invisible to it.
2. That the 2017–2026 literature on sets of type (m,n) in PG(3,q) contains no non-trivial example of type
   (m,m+s). Those papers were read at title level only, and one of them containing such an example would
   defeat the motivation of Corollary 2.9 and the paper's "open for five decades".
3. Any statement about the correctness of the CP-SAT runs beyond what the archive logs report.
4. The hand check. It is the author's own gate. He confirmed it in his DM message of 2026-12-06T19:58Z
   (id 15561382), and the paper's Acknowledgements now say so at exactly that strength and no more; the
   layers, the Lean tree and peer review are excluded in the same sentence.

## 5. The format gate

`paper/check_paper_format.py` is the reimplementation of the lost `check_paper_format.py` (spec gap G1),
adapted for a paper with a partial Lean tree: it keeps the house checks and the "the paper claims no
machine or formal verification" check, and it requires the hand-check clause to be **present**, at the
strength the author confirmed (2026-12-06T19:58Z, id 15561382). Its last run (`FORMAT_CHECK.log`) reports
14 rows, 0 fails: no version token, abstract 249 words, 13 numbered sections, 20 references, 17 pages,
title 100 characters, no claim of formal verification, no claim of peer review, hand-check clause present,
AI paragraph present (151 words), no placeholders, no unresolved references, no missing glyphs, and no
`Undefined control sequence` in the log — the last row was added in this round, because xelatex in
nonstopmode skips an undefined macro and prints the PDF without it, which is how §10's `\Q` went missing.

## 6. The deposit, verified the way a reader would

From a fresh clone of the previous tag of record (`v1.16.0`, commit `af25e96`):

```
git clone <repo> fresh && cd fresh
sha256sum -c DEPOSIT_ZIP.sha256        # Paper-Singer-deposit.zip: OK
mkdir unpack && cd unpack
unzip -q ../Paper-Singer-deposit.zip
sha256sum -c SHA256SUMS                # 159 files, 0 failures
```

The archive holds 160 files (159 listed in its `SHA256SUMS`, which cannot list itself); the paper PDF in
it is `paper/Norms of Lines and Singer-Invariant Two-Intersection Sets.pdf`.

## 7. The Lean tree (added in round 3)

A Lean 4 development with Mathlib sits in `lean/` of the deposit. It is **partial**: it formalises the
setup of §2 — `unitsPow` for the units of `F_s`, `F_{s^2}`, `F_{s^3}` inside `F_{s^6}`, the norm
`x ↦ x^(s^3+1)`, `nu_mem_Kunits`, `nu_mem_Aunits_of_mem_Lunits`, the induced `nuBar : G →* A` and
`H = ker nuBar`, `mem_fibre_iff`: the fibre of `ν` over a point is exactly the `H`-coset through it; the three field cardinalities `|F_{s^k}^*| = s^k−1` via the new `card_pow_eq_one_eq_gcd`, and `card_H`: `|H| = s²−s+1` — so **Lemma 1.5 is proved in full**; and, in `Singer.lean`, `tr3`, the subfield `F_q` as `Kadd`, `card_Kset`, and `singer_sum`, which is **Lemma 1.6 in the representative form**: the sum of a nontrivial character over the trace-zero set is `(q−1)/q` times the Gauss sum, now for `|E| = q³` with `q = p^n` an arbitrary prime power (it was restricted to `q = p^{2e}` until 6 December, which excluded the second application in Theorem 1.1). In `HasseDavenport.lean` it builds the quadratic-extension model — `Ksub`, the fixed points of `x ↦ x^q` inside `E = F_{q^2}`, as a `Subfield E`; `tr2 x = x + x^q` and `norm2 x = x^(q+1)`, both landing in `Ksub` — proves both counting steps of Lemma 1.7's elementary `m = 2` proof in odd characteristic (`count_in_Ksub`/`count_in_K`, `#{y ∈ K : y(u−y) = v} = 1 + χ₂(u²−4v)`, and `card_fibre`, `#{x ∈ E : Tr x = u, N x = t} = 1 − χ₂(u²−4t)`, the latter via `isSquare_of_mem_Ksub` and the substitution `δ = 2x − u`), and then proves the relation itself, `hasse_davenport_two`: for every nontrivial `χ` on `K^*` and every additive `ψ`, `∑_x χ(N x) ψ(Tr x) = −(∑_y χ y ψ y)²` — the sum over `E` decomposed over the trace fibres, `g_K²` expanded and reindexed, and the two inner sums matched, the sign carried by `1 − χ₂` against `1 + χ₂`. Since 7 December it also proves the even case, in `HasseDavenportEven.lean`: `hasse_davenport_two_even` is the same relation for `q = 2^n`, with the sign carried by the absolute trace `atr z = Σ_{i<n} z^(2^i)` in place of a quadratic character — the telescoping identity `atr (N x/(Tr x)²) = 1` for `Tr x ≠ 0` (`atr_norm_div_sq`), the index-two structure of the image of `d ↦ d² + d` (`card_HF`, `cover_HF`), the two-valued Artin–Schreier sum `Tsum` with `Tsum_off`, the two inner sums `sum_K` and `sum_E`, and the assembly; no Artin–Schreier theory is needed, and `LEAN_L17_SCOPE.md`'s fifth update records the route. In `Trace.lean` it proves the trace-zero counts: for a field with `q³` elements and `q = p^n`, the trace `x + x^q + x^(q²)` is onto `F_q` and has exactly `q²` zeros (`card_ker_tr3`) — the two paper-level instances are `card_trace_zero_E` (`s⁴`) and `card_trace_zero_K` (`s²`) — the trace-zero units number `q²−1` (`card_traceZero_units`), and the units of `F_q^*` act on them freely, so Burnside's lemma gives `q+1` orbits (`card_traceZero_orbits`), read at the paper's parameters as `card_line_E`, the line `ℓ₁` of `s²+1` points. In `Fourier.lean` it proves the Fourier inversion the proof of Theorem 1.1 invokes: for a finite abelian group, two integer-valued functions with the same character sums at every nontrivial character and the same augmentation are equal (`eq_of_fourier_eq_int`), from the two orthogonality relations. In `Instantiation.lean` it instantiates that inversion at `A = E^*/F_s^*` (`fourier_at_A`) and proves the character of the norm image is the character sum over the set (`char_sum_fibre`, `char_sum_normImage`). In `Coefficients.lean` it builds the coefficient side of the identity: `prodCoeff` and `twoAminusBB`, the coefficient functions of `B·B` and of `2A − B·B` on a finite abelian group `A`, with augmentations `|B|²` and `2|A| − |B|²` (`sum_prodCoeff`, `sum_twoAminusBB`) and character sums `ψ(B)²` and `−ψ(B)²` (`char_prodCoeff`, `char_twoAminusBB`), and `eq_twoAminusBB`: an integer-valued function with those two invariants *is* `2A − B·B`. At `K = F_{s³}` it builds the line `B` as the set of `F_s^*`-classes of trace-zero units (`lineB`, with `orbit_eq_of_mk_eq` making the orbit quotient the set of classes), reads `|B| = s+1` off `card_traceZero_orbits` (`card_lineB`), computes `|K^*/F_s^*| = s²+s+1` (`card_quotient`) and gets the augmentation `2(s²+s+1) − (s+1)² = s²+1` (`sum_twoAminusBB_lineB`), while `sum_normImage` gives the norm image of a set the augmentation equal to its number of points, so both sides of the identity carry `s²+1` at `S = ℓ₁`. In `GaussIdentity.lean` it proves the Gauss sums of the chain: `sum_traceZero_eq_card_mul` is the division by `q − 1` (the action of `F_q^*` on the trace-zero units is free, `smul_eq_self_imp_one`, so each orbit has `q − 1` elements, `card_orbit`), `sum_traceZero_indicator` the bridge from the trace-zero elements to the units, and `sum_orbits_eq_gauss_div` the result: for a field with `q³` elements and a nontrivial character trivial on `F_q^*`, the sum over the line is `g/q`. It then proves `card_Ksub_cubic` (`K = F_{s^3}` inside `E = F_{s^6}` has exactly `s³` elements), instantiates the line sum at both levels (`sum_line_E`: `g_E/s²`; `sum_line_K`: `g_K/s`), and assembles them (`line_sum_identity`): given a character of `E^*` that is a character of `K^*` composed with the norm, additive characters matched through the trace, and `g_E = −g_K²`, the two line sums satisfy `∑_{ℓ₁}χ = −(∑_Bψ)²`. Theorem 1.1 is proved for every line (the line `ℓ₁` in `TransportLine.lean`, a general line `cℓ₁` in `TransportGeneral.lean`). `Congruence.lean` then builds the group-ring layer of the proof of Theorem 1.3 — `conv`, the product in `Z[A]`, with `sum_conv` and `conv_char`; `lineCount` (`F = S·ν(ℓ₁)^{(-1)}`) with `lineCount_eq_count`, its coefficient at `ν(c)` being `|K ∩ cℓ₁|`, and `char_lineCount`, the paper's `ψ(F) = -ψ(S)ψ̄(B)²`; `exists_zeroOne_of_two_values`, writing `F = mA + p^j X`; `valuation_arithmetic`, the bound `max{0, j-2e+2v}+(e-v) ≥ j/2`; and `congruence_final`, the last step, `N T(a) ≡ |T|` and `N ≡ s+1` giving `T(a) ≡ |S| (mod p^f)`. `Padic.lean` then formalises the `𝔭`-adic step at a prime `𝔭` above `p`: at a valuation `v` with values in `Z` (as it is at an unramified prime), `p^j | ψ(S)ψ̄(B)²` gives `v(ψ(S)) ≥ j - 2v(ψ̄(B))` and `ψ(B)ψ̄(B) = s` gives `v(ψ(B)) + v(ψ̄(B)) = e`, so `v(ψ(T)) ≥ ⌈j/2⌉` (`padic_step`, `padic_step_div`, and `ceil_half_le` for `⌈j/2⌉ ≤ m`); `not_p_dvd_card` and `card_coprime_p` record that `p ∤ N` (`N ≡ 1 mod p`), the reason `p` is unramified in `Z[ζ_N]`. `ValuationZN.lean` builds the valuation itself: at any height-one prime of a Dedekind domain the exponent of the prime in the principal ideal `(x)` gives a multiplicative, non-negative `ℤ`-valued function (`heightOneVal`, `heightOneVal_mul`, `heightOneVal_nonneg`, `heightOneVal_zero`), `padic_step_dedekind` runs the `𝔭`-adic step on it, and `separable_cyclotomic_zmod` proves `Φ_N` separable modulo `p` when `p ∤ N` — the algebraic content of unramifiedness. What is not formalised is the passage from that separability to ramification index `1` at a prime over `p` (Dedekind's factorisation theorem, which Mathlib has only for the totally ramified cyclotomic case `p | n`), and Lemma 1.4's divisibility `n-m ∣ q`. Theorem 1.3 is therefore not machine-checked. The case `m = 2` of Lemma 1.7 is proved for every `q`: over odd `q` by `hasse_davenport_two`, over `q = 2^n` by `hasse_davenport_two_even`.

| what was run | result |
|---|---|
| gate (`lean/gate.sh`) | build 3291 jobs exit 0; forbidden-token scan clean; 264 `#print axioms` reports, one per required declaration |
| axiom audit | all 264 on a subset of `[propext, Classical.choice, Quot.sound]` |
| tamper (`lean/tests/tamper.sh`) | 53 planted defects rejected (five at `Basic.lean`, three at `Singer.lean`, seven at `HasseDavenport.lean`, five at `Trace.lean`, two at `Fourier.lean`, two at `Instantiation.lean`, three at `Coefficients.lean`, one at `GaussIdentity.lean`, two at `TransportLine.lean`, three at `TransportGeneral.lean`, three at `Congruence.lean`, three at `Padic.lean`, three at `ValuationZN.lean`: a wrong sign in the valuation's multiplicativity, separability claimed for `p | N`, and a wrong ceiling; and three at `DedekindStep.lean`: a factor claimed with multiplicity two, the step claimed when `p` divides the exponent, and `v_𝔭(p)` claimed to be two; and three at `Lemma14.lean`: a counting sum off by one, the divisibility claimed for `q+1`, and the split count off by one; and five at `HasseDavenportEven.lean`: a false telescoping identity, the wrong fibre size for `d ↦ d² + d`, the wrong sign in `Tsum_off`, a dropped hypothesis in `sum_E`, and the wrong sign in the even-case assembly); tree byte-identical afterwards |
| warnings | 32 linter notices, all unused-section-variable / unused-simp-argument lint and none an error (1 in `Basic.lean`, 10 in `Singer.lean`, 4 in `HasseDavenport.lean`, 3 in `Trace.lean`, 9 in `Transport.lean`, 4 in `TransportLine.lean`, 1 in `Instantiation.lean`; `Coefficients.lean`, `GaussIdentity.lean`, `TransportGeneral.lean`, `Congruence.lean`, `Padic.lean`, `ValuationZN.lean`, `DedekindStep.lean` and `Lemma14.lean` add none) |
| independent check of the new statements | the two counting statements were also checked numerically, outside Lean, in `galois`'s field model: `#{x : tr3 x = 0} = q²` for `q = 2,3,4,5,7,8,9`, and the `F_q*`-orbits on the nonzero trace-zero elements number `q + 1` for `q = 3,4,5,8,9` |

What it does not do: Theorem 1.1 has both analytic inputs now — Lemma 1.6 and Lemma 1.7 for `m = 2` at every `q` — its counting step, its Fourier inversion, its instantiated character-of-the-image identity and, since 6 December, its coefficient side: `2A − B·B` is a function on `K^*/F_s^*` with augmentation `s²+1`, both sides are now known to have that augmentation, and its character values `−ψ(B)²` determine it (`eq_twoAminusBB`). Since 6 December the analytic identity is in the tree as far as the Gauss sums go: the division by `q − 1` is `sum_traceZero_eq_card_mul`, the two line sums are `g_E/s²` and `g_K/s` (`sum_line_E`, `sum_line_K`), and `line_sum_identity` assembles them into `∑_{ℓ₁}χ = −(∑_Bψ)²` given the identification of the two characters, which `Transport.lean` then provides (`line_sum_identity_transport`). In `Transport.lean` it builds that identification: `chiTransport` is `χ_E = χ_K ∘ N` as a `MulChar` of `E`, nontrivial whenever `χ_K` is because the norm is onto `K` (`normE_surjective`, from `FiniteField.norm_surjective`), and trivial on `F_{s²}^*` because `N c = c^{s+1} ∈ F_s^*` for `c ∈ F_{s²}` (`chiTransport_trivial`); `psiTransport` is `ψ_E = ψ ∘ Tr_{E/K}`, and `psiTransport_factors` shows that a character of `F_s` composed with the trace `K → F_s` is also one composed with the trace `E → F_{s²}`, through the trace chain `Tr_{K/F}(Tr_{E/K} x) = Tr_{B/F}(Tr_{E/B} x)` (`tr_chain`); `gauss_transport` is Lemma 1.7 at the quadratic extension `E/K`; and `line_sum_identity_transport` puts them together, so that the line-sum identity `∑_{ℓ₁}χ = −(∑_Bψ)²` holds with no character hypotheses left. In `TransportLine.lean` it carries the norm image across: `chiField` reads a character of `K^*/F_s^*` on `K`, `normClass` is the class of the norm, `transCoeff` is the coefficient function of `ν(ℓ₁)` on `K^*/F_s^*`, its character sums are `−(ψ(B))²` at every nontrivial character (`transCoeff_char_twoAminusBB`, the line-sum identity on one side and `lineB_sum` on the other) and its augmentation is `s²+1` (`transCoeff_aug`), so `transCoeff_eq_twoAminusBB` gives `ν(ℓ₁) = 2A − B·B` by Fourier inversion: Theorem 1.1 for the line `ℓ₁`, with `a = 1`. `TransportGeneral.lean` then gives the general line: `mulShift g f` is the coefficient function of `g·X` when `f` is that of `X`, with `sum_mulShift` its augmentation and `mulShift_char` its character sums `ψ(gX) = ψ(g)ψ(X)`; `normClass_mul` is the multiplicativity of the class of the norm; `transCoeffMul` is the fibre-count function of `ν(cℓ₁)` itself, `transCoeffMul_eq` identifies it with `mulShift (ν c) transCoeff`, and `transCoeffMul_eq_mulShift_twoAminusBB` (with its existential form `exists_transCoeffMul`) gives `ν(cℓ₁) = ν(c)(2A − B·B)` — Theorem 1.1 for every line, the lines of `PG(2,s²)` being by definition the sets `cℓ₁`. The `m = 2` case of Lemma 1.7 is proved for every `q`, over odd `q` and over `q = 2^n`;
Theorem 1.3 needs two things beyond the group-ring layer: the Dedekind step from `Φ_N` separable mod `p` to ramification index `1`, and the cyclotomic identification `𝓞 K = ℤ[ζ_N]`. The first is now in the tree (`DedekindStep.lean`: `ramificationIdx_eq_one_of_separable_minpoly` from Kummer–Dedekind and `multiplicity_eq_one_of_mem_normalizedFactors_squarefree`, with `count_coe_eq_count_normalizedFactors` and `heightOneVal_eq_ramificationIdx` identifying the valuation with the index, so `heightOneVal_algebraMap_eq_one_of_separable_minpoly` and `heightOneVal_eq_one_of_adjoin_eq_top` give `v_𝔭(p) = 1` at every prime over `p`); the second — that `ℤ[ζ_N]` is the full ring of integers for general `N`, which Mathlib has for prime-power levels only — is not. Lemma 1.4's divisibility is now in the tree as well (`Lemma14.lean`: the plane as a structure, the two counting identities and `lemma14_divisibility`, `n - m ∣ q` in any plane of order `q`), though not the lemma's second sentence (`n - m = 1` forces `K` or its complement to be a single point) and not the instantiation of the abstract plane at `PG(2,q)`. `lean/COVERAGE.md` gives the statement-by-statement sheet. The
fifteen-layer battery of the series is therefore **not** applied to this paper: layers 4–15 presuppose
a tree that proves the paper's statements, and this one does not.

## 8. The index-3 recomputation (round 4)

Remark 6.1(4) now records the index-3 types at `s = 25` and `s = 64`, and the three-valued cases at `s = 7`
and `s = 13`. They were computed for this deposit, independently of the reviewer who reported them: for each
`s`, a Singer difference set `B` of `PG(2,s)` in `Z_N` (`N = s^2+s+1`) from the trace-zero condition in
`GF(p^{3e})`, the multiset `D = 2A − B·B` of Theorem 2.3, and the convolution `S·D^(-1)` for the three
cosets `S` of the index-3 subgroup. Controls: `s = 4` gives `(3,7)` and `s = 16` gives `(75,91)`, both as in
the paper. Results: `s = 25` gives `(192,217)` with line numbers `{7,12}`, `s = 64` gives `(1323,1387)` with
`{19,27}`, `s = 7` gives `(13,16,21)` and `s = 13` `(49,57,64)`. The two-valued cases satisfy the congruence
of Theorem 2.5.

## 9. The public repository, and the fresh-clone verification

The deposit is published at **https://github.com/jpbald93/singer-norm-two-intersection-sets** (public;
the push is authorised by his DM message of 2026-12-06T19:00Z, id 15553597). Tag `v1.16.0` is commit
`af25e96`, which carries `Paper-Singer-deposit.zip` and `DEPOSIT_ZIP.sha256` at the repository root, and
was verified from a **fresh clone of the public URL made without any credential**: cloning at `v1.16.0`
gives `Paper-Singer-deposit.zip: OK` under `sha256sum -c DEPOSIT_ZIP.sha256`, and unpacking the archive
gives 159 files with all 158 entries of `SHA256SUMS` OK (the `v1.16.0` archive). `v1.17.0` added the round of `CHANGE_LOG.md` §31 — the two
`[Bal26]` locators and that entry's bibliography, the coverage sentences of §1.3 and §10, the definition
of `\Q` that the paper build had been silently dropping, and the stale sections of this record. The tag
of this deposit is `v1.18.0`: it adds the round of §32 — the even-`q` case of Lemma 1.7 in
`lean/SingerNorm/HasseDavenportEven.lean`, so that the case `m = 2` is machine-checked at every `q`, with
the tree's counts (264 declarations, tamper 53/53), the coverage and scope records, and §1.3 and §10 of
the paper updated to match — the paper still at 17 pages, the archive rebuilt. Its deposit zip sits at the repository root, in the same commit as the tag of record.
