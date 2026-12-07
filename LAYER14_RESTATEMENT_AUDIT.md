# LAYER 14 — independent restatement audit, declaration by declaration

Pin: Lean `ed6783d` (Lean v4.25.0, Mathlib `1ccd71f89cbb`), tag `v1.18.0`; paper `af3c5a9`.
Audit date 2026-12-07.

## What this layer asks

Layers 1–9 show that the proofs are accepted, the axioms standard and the hypotheses used. Layer 12
walks from the paper to the tree, statement by statement. Layer 14 walks the other way: for each
declaration, **does the Lean statement say what the paper says where it is attached** — not whether
it is true, and not whether it is proved well.

Scale: `SAME` / `NARROWER` / `STRONGER` / `DIFFERENT` / `ORPHAN`, plus `SUPPORT` for a declaration
that carries no paper sentence of its own but is a lemma the attached ones use. `ORPHAN` is reserved
for a declaration with neither a paper sentence nor a consumer; the tree has none.

Instrument: this auditor, against the exact types printed by `#check` at the pin (`scratch/Checks.lean`,
20 key declarations) and the sources. The blind writer of layer 13 is a different model and did not
see this audit; the audit did not see layer 13's restatements before writing the verdicts.

## Verdicts

| group | declarations | SAME | NARROWER | STRONGER | DIFFERENT | ORPHAN | SUPPORT |
|---|---|---|---|---|---|---|---|
| `Basic.lean` (the norm map, Lemma 2.1) | 27 | 13 | 2 | 0 | 0 | 0 | 12 |
| `Coefficients.lean` (`B`, `B·B`, `2A − B·B`) | 14 | 13 | 0 | 0 | 0 | 0 | 1 |
| `Singer.lean` (Lemma 2.2) | 23 | 7 | 0 | 0 | 0 | 0 | 16 |
| `HasseDavenport.lean` (Lemma 2.3, odd) | 25 | 3 | 1 | 0 | 0 | 0 | 21 |
| `HasseDavenportEven.lean` (Lemma 2.3, even) | 40 | 15 | 1 | 0 | 0 | 0 | 24 |
| `Trace.lean` (`ℓ₁`, the trace-zero counts) | 17 | 6 | 0 | 0 | 0 | 0 | 11 |
| `Fourier.lean` | 7 | 1 | 0 | 0 | 0 | 0 | 6 |
| `Instantiation.lean` | 4 | 4 | 0 | 0 | 0 | 0 | 0 |
| `GaussIdentity.lean` | 11 | 4 | 0 | 0 | 0 | 0 | 7 |
| `Transport.lean` | 26 | 8 | 0 | 0 | 0 | 0 | 18 |
| `TransportLine.lean` | 15 | 12 | 2 | 0 | 0 | 0 | 1 |
| `TransportGeneral.lean` | 10 | 8 | 2 | 0 | 0 | 0 | 0 |
| `Congruence.lean` | 11 | 10 | 1 | 0 | 0 | 0 | 0 |
| `Padic.lean` | 7 | 7 | 0 | 0 | 0 | 0 | 0 |
| `ValuationZN.lean` | 7 | 0 | 0 | 0 | 0 | 0 | 7 |
| `DedekindStep.lean` | 6 | 0 | 0 | 0 | 0 | 0 | 6 |
| `Lemma14.lean` (Lemma 2.6) | 17 | 11 | 1 | 0 | 0 | 0 | 5 |
| **total** | **267** | **122** | **10** | **0** | **0** | **0** | **135** |

No declaration is false and none asserts more than the paper. Every `NARROWER` row is the tree
proving the part of a sentence that a proof reduces to, and the paper's §7 and §10 already say, at
the level of statements, that the tree is partial; what this layer adds is that the narrowing is
**not** confined to whole statements — ten declarations narrow the sentence beside them, and three
of those narrowings were not stated in the record before this pass (L14-F1, F2, F3).

## The ten NARROWER rows

| id | declaration | paper sentence | what the Lean says instead | disposition |
|---|---|---|---|---|
| L14-F1 | `nuBar`, `nuBar_mk` (`Basic.lean:105,109`) | Lemma 2.1: "induces a **surjective** homomorphism `ν: G → A`" | `nuBar : Eˣ ⧸ Lunits s →* Eˣ ⧸ Aunits s` — a homomorphism into the larger group `E^*/F_s^*`. The kernel, the fibres and `|H| = s²−s+1` are proved exactly; the image is `K^*/F_s^*` and no declaration says so | **Recorded** (also L10-F1). No paper change: every use the proof makes is present. `lean/COVERAGE.md` gains the row |
| L14-F2 | `transCoeff_eq_twoAminusBB` (`TransportLine.lean:300`) | Theorem 2.4: for **every line `B`** of `PG(2,s)` and every line `ℓ` of `PG(2,s²)` there is `a` with `ν(ℓ) = a(2A − B·B)` | the identity is proved for **one** `B`, the trace-zero line (`twoAminusBB (lineB …)`), and for every `ℓ` (`exists_transCoeffMul` with the shift `normClass c`). The passage to an arbitrary `B = bB₀` is the one-line group-ring computation `a(2A − B₀·B₀) = 2A − (bB₀)·(bB₀)` for `a = b²`, which the tree does not make | **Recorded, paper text clarified**: §7 and §10 say the tree proves the identity for the trace-zero line and every line of the large plane, and that the arbitrary-`B` form follows by the shift. No change to the statement |
| L14-F3 | `transCoeff_eq_twoAminusBB`, `transCoeff_char_twoAminusBB`, `transCoeffMul_eq_mulShift_twoAminusBB`, `exists_transCoeffMul` | Theorem 2.4 holds for every `s` | all four carry `p ≠ 2`: the formalised theorem is the **odd-`s`** case. §1.3 and the closing sentence of §10 say "when `s` is odd", but the local sentence of §10 says "this reaches Theorem 2.4 for every line", and `lean/COVERAGE.md` says "FULL for every line" | **Paper text corrected** (§10's local sentence gains "for odd `s`", matching its own closing sentence and §1.3); `lean/COVERAGE.md` row corrected to "FULL for every line, odd `s`". No mathematical change |
| L14-F4 | `hasse_davenport_two` (`HasseDavenport.lean:460`), `hasse_davenport_two_even` (`HasseDavenportEven.lean:724`) | Lemma 2.3 (Davenport–Hasse lifting) for every `m` | `m = 2` only, at every `q` (odd and `q = 2^n`) | Already stated in §1.3, §7 and `COVERAGE`; recorded, no change |
| L14-F5 | `lemma14_divisibility` (`Lemma14.lean:181`) | Lemma 2.6, both sentences | the divisibility `n−m ∣ q` in any plane of order `q`; the sentence "`n−m = 1` forces `K` or its complement to be a point" is not formalised | Already stated in §7 and `COVERAGE`; recorded |
| L14-F6 | `congruence_final` (`Congruence.lean:205`) | Theorem 2.5 | the final arithmetic step from `N T(a) ≡ |T| (mod p^f)` to `|S∩L| ≡ |S|`; the theorem's assembly (type `(m,n)` ⇒ the congruence) is not a declaration | Already stated: `COVERAGE` marks Theorem 2.5 **PARTIAL** and §10 says it is not machine-checked; recorded |

The ten declarations fall into six findings. F4–F6 were already documented at statement level (`m = 2`;
divisibility only; the congruence partial). F1–F3 are new, and between them they produced two text
changes (F2's clarification of which line, F3's "for odd `s`") and two record changes (`COVERAGE`'s
Theorem 1.1 and Lemma 2.1 rows).

## What the tree does not do, per statement

| paper statement | verdict at the statement level | where the audit shows it |
|---|---|---|
| Lemma 2.1 | **narrower** (codomain, no surjectivity-onto-`A` statement) | `nuBar`, L14-F1 |
| Lemma 2.2 | **same** (the representative form with `FactorsThroughTrace`, every `q` with `|E| = q³`) | `singer_sum` |
| Lemma 2.3 | **narrower** (`m = 2`) | L14-F4 |
| Theorem 2.4 | **narrower** (odd `s`; `B` fixed to `ℓ₁`'s line) | L14-F2, F3 |
| Theorem 2.5 | **narrower** (the proof's layers, not the theorem) | L14-F6 |
| Lemma 2.6 | **narrower** (divisibility only) | L14-F5 |
| Lemma 2.7 | none | — |
| Theorem 2.8 | none | — |
| Corollary 2.9 | none | — |
| Lemma 2.10 | none | — |
| Proposition 2.11 | none | — |


## Independent spot-check by a second model

The audit above was made by the agent that also wrote the layer records. To test it, twenty declarations
— the ten `NARROWER` rows and ten `SAME` rows — were sent, with their `#check`ed types and the paper's §2
alone, to **Gemini Neon** (`gemini-4-neon`), which saw no table, no verdict and no record. Its replies
(messages 15963619 and its thread) agree on every `NARROWER` row and add three points:

| point | what the second model saw | disposition |
|---|---|---|
| L14-F7 | `transCoeff_eq_twoAminusBB` and its three companions carry an **uneliminated additive-character hypothesis** (`ψa ≠ 0`, `FactorsThroughTrace`): the tree proves the identity for a field that *has* such a character, and never discharges that existence (true for every finite field of characteristic `≠ 2`, but not a declaration) | **Recorded.** No text change: §3's proof fixes `ψ` at the start, and a reader of the tree sees the hypothesis. Added to the `COVERAGE` row |
| L14-F8 | `lemma14_divisibility` is **stronger** as well as narrower: it works for an arbitrary `Plane q`, where the paper's lemma is about `PG(2,q)`. The two readings are both right; the dominant verdict is the narrowing (the missing second sentence) | Recorded as a note on the row |
| disagreement | the second model calls `singer_sum` **STRONGER** (it sums over `E` and takes any `ψ` through the trace), where this audit calls it **SAME** (the class sum is the element sum divided by `q−1`, and the paper's proof uses exactly that `ψ`). Both readings are defensible; the verdict is `SAME` on content and the model's point — that the Lean is stated in a more general form — is recorded here | Recorded, no change |

Its summary of coverage agrees with the statement table above: five statements wholly uncovered (Lemmas
2.7, 2.10, Theorem 2.8, Corollary 2.9, Proposition 2.11) and five partially (2.1, 2.3, 2.4, 2.5, 2.6), with
Lemma 2.2 the only fully covered one.

## What this layer does not establish

That a `SAME` row is a *good* formalisation of the sentence: it says the two statements agree, not
that the Lean proof is the paper's proof. Nor that the 135 support declarations are needed — a
support lemma may be redundant; the gate's tame-check and the build are what show it is used, and
the two instances not in the gate's list are named (L11-F1).

---

# Appendix — every declaration at the pin

Columns: name, location, kind, the paper sentence it is attached to (D-number for a definition of
layer 10), verdict, note.

| declaration | location | kind | attached to | verdict | note |
|---|---|---|---|---|---|
| `unitsPow` | `Basic.lean:22` | def | D1 | SAME |  |
| `mem_unitsPow` | `Basic.lean:35` | lemma | D1 | SAME |  |
| `Aunits` | `Basic.lean:39` | abbrev | D1 | SAME |  |
| `Lunits` | `Basic.lean:42` | abbrev | D1 | SAME |  |
| `Kunits` | `Basic.lean:45` | abbrev | D1 | SAME |  |
| `Aunits_le_Kunits` | `Basic.lean:49` | lemma | D1 | SUPPORT |  |
| `nu` | `Basic.lean:57` | def | Lemma 2.1 | SAME |  |
| `nu_apply` | `Basic.lean:60` | lemma | Lemma 2.1 | SAME |  |
| `nu_mem_Kunits` | `Basic.lean:63` | lemma | Lemma 2.1 | SAME |  |
| `nu_mem_Aunits_of_mem_Lunits` | `Basic.lean:85` | lemma | Lemma 2.1 | SAME |  |
| `nuBar` | `Basic.lean:105` | def | Lemma 2.1 | NARROWER | codomain `E^*/F_s^*`, not `K^*/F_s^*`; surjectivity onto `A` not stated (L10-F1) |
| `nuBar_mk` | `Basic.lean:109` | lemma | Lemma 2.1 | NARROWER | codomain `E^*/F_s^*`, not `K^*/F_s^*`; surjectivity onto `A` not stated (L10-F1) |
| `H` | `Basic.lean:113` | def | Lemma 2.1 | SAME |  |
| `mem_H_iff` | `Basic.lean:117` | lemma | Lemma 2.1 | SAME |  |
| `mem_fibre_iff` | `Basic.lean:126` | lemma | Lemma 2.1 | SAME |  |
| `card_pow_eq_one_eq_gcd` | `Basic.lean:159` | theorem | Lemma 2.1 proof | SUPPORT |  |
| `card_units` | `Basic.lean:196` | theorem | Lemma 2.1 proof | SUPPORT |  |
| `card_roots` | `Basic.lean:201` | theorem | Lemma 2.1 proof | SUPPORT |  |
| `card_unitsPow` | `Basic.lean:207` | theorem | Lemma 2.1 proof | SUPPORT |  |
| `P` | `Basic.lean:240` | def | Lemma 2.1 proof | SUPPORT |  |
| `mem_P` | `Basic.lean:243` | lemma | Lemma 2.1 proof | SUPPORT |  |
| `Lunits_le_P` | `Basic.lean:247` | lemma | Lemma 2.1 proof | SUPPORT |  |
| `arith_mul` | `Basic.lean:252` | lemma | Lemma 2.1 proof | SUPPORT |  |
| `arith_two` | `Basic.lean:261` | lemma | Lemma 2.1 proof | SUPPORT |  |
| `card_P` | `Basic.lean:274` | theorem | Lemma 2.1 proof | SUPPORT |  |
| `card_H_mul` | `Basic.lean:305` | theorem | Lemma 2.1 proof | SUPPORT |  |
| `card_H` | `Basic.lean:354` | theorem | Lemma 2.1 | SAME |  |
| `prodCoeff` | `Coefficients.lean:41` | def | D8 / Thm 2.4 | SAME |  |
| `twoAminusBB` | `Coefficients.lean:47` | def | D8 / Thm 2.4 | SAME |  |
| `coe_prodCoeff` | `Coefficients.lean:53` | theorem | — | SUPPORT | ungated by `gate.sh` |
| `sum_prodCoeff` | `Coefficients.lean:64` | theorem | §3 / Thm 2.4 proof | SAME |  |
| `char_prodCoeff` | `Coefficients.lean:82` | theorem | §3 / Thm 2.4 proof | SAME |  |
| `sum_twoAminusBB` | `Coefficients.lean:114` | theorem | §3 / Thm 2.4 proof | SAME |  |
| `char_twoAminusBB` | `Coefficients.lean:125` | theorem | §3 / Thm 2.4 proof | SAME |  |
| `eq_twoAminusBB` | `Coefficients.lean:148` | theorem | §3, "these two invariants pin the element down" | SAME |  |
| `lineB` | `Coefficients.lean:166` | def | D7 / §2 | SAME |  |
| `orbit_eq_of_mk_eq` | `Coefficients.lean:175` | theorem | D7 / §2 | SAME |  |
| `card_lineB` | `Coefficients.lean:194` | theorem | D7 / §2 | SAME |  |
| `card_quotient` | `Coefficients.lean:213` | theorem | D7 / §2 | SAME |  |
| `sum_twoAminusBB_lineB` | `Coefficients.lean:243` | theorem | §3 augmentation | SAME |  |
| `sum_normImage` | `Coefficients.lean:260` | theorem | §3 augmentation | SAME |  |
| `conv` | `Congruence.lean:37` | def | Thm 2.5 proof (group-ring layer) | SAME |  |
| `conv_apply` | `Congruence.lean:41` | lemma | Thm 2.5 proof (group-ring layer) | SAME |  |
| `sum_conv` | `Congruence.lean:45` | theorem | Thm 2.5 proof (group-ring layer) | SAME |  |
| `conv_char` | `Congruence.lean:61` | theorem | Thm 2.5 proof (group-ring layer) | SAME |  |
| `exists_zeroOne_of_two_values` | `Congruence.lean:91` | theorem | Thm 2.5 proof | SAME |  |
| `valuation_arithmetic` | `Congruence.lean:106` | theorem | Thm 2.5 proof | SAME |  |
| `transCoeffInv` | `Congruence.lean:119` | def | Thm 2.5 proof | SAME |  |
| `lineCount` | `Congruence.lean:125` | def | Thm 2.5 proof | SAME |  |
| `lineCount_eq_count` | `Congruence.lean:132` | theorem | Thm 2.5 proof | SAME |  |
| `char_lineCount` | `Congruence.lean:159` | theorem | Thm 2.5 proof | SAME |  |
| `congruence_final` | `Congruence.lean:205` | theorem | Thm 2.5 | NARROWER | the final arithmetic step only; the theorem is not assembled |
| `count_coe_eq_count_normalizedFactors` | `DedekindStep.lean:40` | theorem | Thm 2.5 proof (Dedekind step) | SUPPORT |  |
| `heightOneVal_eq_ramificationIdx` | `DedekindStep.lean:59` | theorem | Thm 2.5 proof (Dedekind step) | SUPPORT |  |
| `multiplicity_eq_one_of_mem_normalizedFactors_squarefree` | `DedekindStep.lean:81` | theorem | Thm 2.5 proof (Dedekind step) | SUPPORT |  |
| `ramificationIdx_eq_one_of_separable_minpoly` | `DedekindStep.lean:102` | theorem | Thm 2.5 proof (Dedekind step) | SUPPORT |  |
| `heightOneVal_algebraMap_eq_one_of_separable_minpoly` | `DedekindStep.lean:122` | theorem | Thm 2.5 proof (Dedekind step) | SUPPORT |  |
| `heightOneVal_eq_one_of_adjoin_eq_top` | `DedekindStep.lean:148` | theorem | Thm 2.5 proof (Dedekind step) | SUPPORT |  |
| `mulCharFintype` | `Fourier.lean:38` | instance | §3 step 3 | SUPPORT |  |
| `card_mulChar` | `Fourier.lean:41` | theorem | §3 step 3 | SUPPORT |  |
| `sum_char_eq_zero` | `Fourier.lean:51` | theorem | §3 step 3 | SUPPORT |  |
| `sum_char_one` | `Fourier.lean:59` | theorem | §3 step 3 | SUPPORT |  |
| `eq_zero_of_fourier` | `Fourier.lean:66` | theorem | §3 step 3 | SUPPORT |  |
| `eq_of_fourier_eq` | `Fourier.lean:111` | theorem | §3 step 3 | SUPPORT |  |
| `eq_of_fourier_eq_int` | `Fourier.lean:145` | theorem | §3 step 3 (Fourier inversion) | SAME |  |
| `pow_three` | `GaussIdentity.lean:27` | theorem | §3 | SUPPORT |  |
| `ksubUnitsEquiv` | `GaussIdentity.lean:31` | def | §3 | SUPPORT |  |
| `card_Ksub_cubic` | `GaussIdentity.lean:51` | theorem | §3, the Gauss sums of the chain | SAME |  |
| `smul_eq_self_imp_one` | `GaussIdentity.lean:75` | theorem | §3 | SUPPORT |  |
| `card_orbit` | `GaussIdentity.lean:82` | theorem | §3 | SUPPORT |  |
| `sum_traceZero_eq_card_mul` | `GaussIdentity.lean:117` | theorem | §3 | SUPPORT |  |
| `sum_traceZero_indicator` | `GaussIdentity.lean:162` | theorem | §3 | SUPPORT |  |
| `sum_orbits_eq_gauss_div` | `GaussIdentity.lean:198` | theorem | §3 | SUPPORT |  |
| `sum_line_K` | `GaussIdentity.lean:249` | theorem | §3, the Gauss sums of the chain | SAME |  |
| `sum_line_E` | `GaussIdentity.lean:264` | theorem | §3, the Gauss sums of the chain | SAME |  |
| `line_sum_identity` | `GaussIdentity.lean:281` | theorem | §3, the assembled line-sum identity | SAME |  |
| `add_pow_frob` | `HasseDavenport.lean:27` | lemma | — | SUPPORT |  |
| `Ksub` | `HasseDavenport.lean:32` | def | Lemma 2.3 proof | SUPPORT |  |
| `mem_Ksub` | `HasseDavenport.lean:76` | lemma | Lemma 2.3 proof | SUPPORT |  |
| `pow_q_sq` | `HasseDavenport.lean:79` | lemma | — | SUPPORT |  |
| `tr2` | `HasseDavenport.lean:85` | def | Lemma 2.3 proof | SUPPORT |  |
| `norm2` | `HasseDavenport.lean:88` | def | Lemma 2.3 proof | SUPPORT |  |
| `tr2_add` | `HasseDavenport.lean:90` | lemma | Lemma 2.3 proof | SUPPORT |  |
| `tr2_mem` | `HasseDavenport.lean:94` | lemma | Lemma 2.3 proof | SUPPORT |  |
| `norm2_mem` | `HasseDavenport.lean:102` | lemma | Lemma 2.3 proof | SUPPORT |  |
| `two_ne_zero_of_odd` | `HasseDavenport.lean:118` | lemma | Lemma 2.3 proof | SUPPORT |  |
| `count_in_Ksub` | `HasseDavenport.lean:128` | theorem | Lemma 2.3 proof, `m = 2`, odd `q` | SAME |  |
| `instFintypeKsub` | `HasseDavenport.lean:171` | instance | — | SUPPORT | instances; not in the gate list |
| `instDecEqKsub` | `HasseDavenport.lean:175` | instance | — | SUPPORT | instances; not in the gate list |
| `count_in_K` | `HasseDavenport.lean:179` | theorem | Lemma 2.3 proof, `m = 2`, odd `q` | SAME |  |
| `frob_neg` | `HasseDavenport.lean:188` | lemma | — | SUPPORT |  |
| `odd_pow_of_ne_two` | `HasseDavenport.lean:196` | lemma | — | SUPPORT |  |
| `half_sq_of_odd` | `HasseDavenport.lean:201` | lemma | — | SUPPORT |  |
| `isSquare_of_mem_Ksub` | `HasseDavenport.lean:214` | lemma | Lemma 2.3 proof | SUPPORT |  |
| `card_fibre` | `HasseDavenport.lean:231` | theorem | Lemma 2.3 proof, `m = 2`, odd `q` | SAME |  |
| `two_pow_frob` | `HasseDavenport.lean:403` | lemma | — | SUPPORT |  |
| `normToK` | `HasseDavenport.lean:414` | def | — | SUPPORT |  |
| `trToK` | `HasseDavenport.lean:418` | def | — | SUPPORT |  |
| `sum_comp_eq_sum_card_mul` | `HasseDavenport.lean:423` | lemma | — | SUPPORT |  |
| `tr2_surj` | `HasseDavenport.lean:439` | lemma | Lemma 2.3 proof | SUPPORT |  |
| `hasse_davenport_two` | `HasseDavenport.lean:460` | theorem | Lemma 2.3 | NARROWER | `m = 2` only |
| `even_add_sq` | `HasseDavenportEven.lean:25` | lemma | §7 | SUPPORT |  |
| `even_sub_eq_add` | `HasseDavenportEven.lean:31` | lemma | §7 | SUPPORT |  |
| `atr` | `HasseDavenportEven.lean:35` | def | §7 (even-`q` description of the tree) | SAME |  |
| `atr_zero` | `HasseDavenportEven.lean:38` | lemma | §7 (even-`q` description of the tree) | SAME |  |
| `atr_add` | `HasseDavenportEven.lean:42` | lemma | §7 (even-`q` description of the tree) | SAME |  |
| `atr_sq` | `HasseDavenportEven.lean:49` | lemma | §7 (even-`q` description of the tree) | SAME |  |
| `atr_quad` | `HasseDavenportEven.lean:66` | lemma | §7 (even-`q` description of the tree) | SAME |  |
| `atr_telescope` | `HasseDavenportEven.lean:72` | lemma | §7 (even-`q` description of the tree) | SAME |  |
| `tr2_mul_Ksub` | `HasseDavenportEven.lean:103` | lemma | §7 | SUPPORT |  |
| `atr_norm_div_sq` | `HasseDavenportEven.lean:112` | lemma | §7 (even-`q` description of the tree) | SAME |  |
| `exists_tr2_ne_zero` | `HasseDavenportEven.lean:138` | lemma | §7 | SUPPORT |  |
| `exists_tr2_eq_one` | `HasseDavenportEven.lean:177` | lemma | §7 | SUPPORT |  |
| `add_sq_charP` | `HasseDavenportEven.lean:190` | lemma | §7 | SUPPORT |  |
| `mem_Ksub_iff_tr2` | `HasseDavenportEven.lean:198` | lemma | §7 | SUPPORT |  |
| `phiAdd` | `HasseDavenportEven.lean:202` | def | §7 | SUPPORT |  |
| `phiAdd_apply` | `HasseDavenportEven.lean:213` | lemma | §7 | SUPPORT |  |
| `Tsum` | `HasseDavenportEven.lean:216` | def | §7 (even-`q` description of the tree) | SAME |  |
| `Tsum_shift` | `HasseDavenportEven.lean:221` | lemma | §7 | SUPPORT |  |
| `filter_sq_add` | `HasseDavenportEven.lean:238` | lemma | §7 | SUPPORT |  |
| `card_filter_sq_add` | `HasseDavenportEven.lean:275` | lemma | §7 | SUPPORT |  |
| `HF` | `HasseDavenportEven.lean:294` | def | §7 (even-`q` description of the tree) | SAME |  |
| `mem_HF` | `HasseDavenportEven.lean:298` | lemma | §7 | SUPPORT |  |
| `zero_mem_HF` | `HasseDavenportEven.lean:302` | lemma | §7 | SUPPORT |  |
| `add_mem_HF` | `HasseDavenportEven.lean:308` | lemma | §7 | SUPPORT |  |
| `card_fibre_phi` | `HasseDavenportEven.lean:321` | lemma | §7 | SUPPORT |  |
| `Tsum_eq` | `HasseDavenportEven.lean:336` | lemma | §7 | SUPPORT |  |
| `Tsum_sum_zero` | `HasseDavenportEven.lean:364` | lemma | §7 | SUPPORT |  |
| `card_HF` | `HasseDavenportEven.lean:377` | lemma | §7 (even-`q` description of the tree) | SAME |  |
| `not_mem_HF_of_atr` | `HasseDavenportEven.lean:392` | lemma | §7 | SUPPORT |  |
| `cover_HF` | `HasseDavenportEven.lean:406` | lemma | §7 (even-`q` description of the tree) | SAME |  |
| `Tsum_off` | `HasseDavenportEven.lean:445` | lemma | §7 (even-`q` description of the tree) | SAME |  |
| `tr2_neg` | `HasseDavenportEven.lean:514` | lemma | §7 | SUPPORT |  |
| `tr2_sub` | `HasseDavenportEven.lean:522` | lemma | §7 | SUPPORT |  |
| `norm2_mul` | `HasseDavenportEven.lean:526` | lemma | §7 | SUPPORT |  |
| `norm2_add_K` | `HasseDavenportEven.lean:531` | lemma | §7 | SUPPORT |  |
| `sum_K` | `HasseDavenportEven.lean:542` | lemma | §7 (even-`q` description of the tree) | SAME |  |
| `sum_E` | `HasseDavenportEven.lean:566` | lemma | §7 (even-`q` description of the tree) | SAME |  |
| `sum_E_zero` | `HasseDavenportEven.lean:663` | lemma | §7 | SUPPORT |  |
| `sum_chi_sq` | `HasseDavenportEven.lean:689` | lemma | §7 (even-`q` description of the tree) | SAME |  |
| `hasse_davenport_two_even` | `HasseDavenportEven.lean:724` | theorem | Lemma 2.3 | NARROWER | `m = 2`, `q = 2^n` only |
| `char_sum_fibre` | `Instantiation.lean:32` | theorem | §3 step 3b | SAME |  |
| `normImage` | `Instantiation.lean:66` | def | §3 step 3b | SAME |  |
| `char_sum_normImage` | `Instantiation.lean:77` | theorem | §3 step 3b | SAME |  |
| `fourier_at_A` | `Instantiation.lean:116` | theorem | §3 step 3b | SAME |  |
| `Plane` | `Lemma14.lean:28` | structure | D10 / Lemma 2.6 | SAME |  |
| `pts` | `Lemma14.lean:48` | def | D10 / Lemma 2.6 | SAME |  |
| `thru` | `Lemma14.lean:49` | def | D10 / Lemma 2.6 | SAME |  |
| `hit` | `Lemma14.lean:50` | def | D10 / Lemma 2.6 | SAME |  |
| `card_pts` | `Lemma14.lean:52` | lemma | D10 / Lemma 2.6 | SAME |  |
| `card_thru` | `Lemma14.lean:53` | lemma | D10 / Lemma 2.6 | SAME |  |
| `mem_thru` | `Lemma14.lean:55` | lemma | D10 / Lemma 2.6 | SAME |  |
| `mem_hit` | `Lemma14.lean:58` | lemma | D10 / Lemma 2.6 | SAME |  |
| `mem_pts` | `Lemma14.lean:62` | lemma | D10 / Lemma 2.6 | SAME |  |
| `eq_of_mem_thru_of_mem_thru` | `Lemma14.lean:66` | lemma | Lemma 2.6 proof | SUPPORT |  |
| `disjoint_hit` | `Lemma14.lean:72` | lemma | Lemma 2.6 proof | SUPPORT |  |
| `disjoint_erase_hit` | `Lemma14.lean:85` | lemma | Lemma 2.6 proof | SUPPORT |  |
| `sum_hit_eq_card` | `Lemma14.lean:96` | lemma | Lemma 2.6 proof (the two counts) | SAME |  |
| `sum_hit_eq_card_add` | `Lemma14.lean:114` | lemma | Lemma 2.6 proof (the two counts) | SAME |  |
| `sum_hit_eq_split` | `Lemma14.lean:145` | lemma | Lemma 2.6 proof | SUPPORT |  |
| `card_split_add` | `Lemma14.lean:172` | lemma | Lemma 2.6 proof | SUPPORT |  |
| `lemma14_divisibility` | `Lemma14.lean:181` | theorem | Lemma 2.6 | NARROWER | divisibility only; the `n−m=1` sentence is not formalised |
| `not_p_dvd_card` | `Padic.lean:29` | theorem | Thm 2.5 proof (p-adic step) | SAME |  |
| `card_coprime_p` | `Padic.lean:45` | theorem | Thm 2.5 proof (p-adic step) | SAME |  |
| `half_le_of_two_mul` | `Padic.lean:54` | theorem | Thm 2.5 proof (p-adic step) | SAME |  |
| `padic_step_core` | `Padic.lean:67` | theorem | Thm 2.5 proof (p-adic step) | SAME |  |
| `padic_step` | `Padic.lean:99` | theorem | Thm 2.5 proof (p-adic step) | SAME |  |
| `padic_step_div` | `Padic.lean:110` | theorem | Thm 2.5 proof (p-adic step) | SAME |  |
| `ceil_half_le` | `Padic.lean:123` | theorem | Thm 2.5 proof (p-adic step) | SAME |  |
| `tr3` | `Singer.lean:40` | def | Lemma 2.2 | SAME |  |
| `Kset` | `Singer.lean:43` | def | Lemma 2.2 | SAME |  |
| `mem_Kset` | `Singer.lean:45` | lemma | Lemma 2.2 | SAME |  |
| `add_pow_q` | `Singer.lean:54` | lemma | Lemma 2.2 proof | SUPPORT |  |
| `add_pow_q2` | `Singer.lean:59` | lemma | Lemma 2.2 proof | SUPPORT |  |
| `tr3_add` | `Singer.lean:63` | lemma | Lemma 2.2 proof | SUPPORT |  |
| `tr3_zero` | `Singer.lean:67` | lemma | Lemma 2.2 proof | SUPPORT |  |
| `zero_mem_Kset` | `Singer.lean:73` | lemma | Lemma 2.2 proof | SUPPORT |  |
| `one_mem_Kset` | `Singer.lean:78` | lemma | Lemma 2.2 proof | SUPPORT |  |
| `add_mem_Kset` | `Singer.lean:81` | lemma | Lemma 2.2 proof | SUPPORT |  |
| `mul_mem_Kset` | `Singer.lean:86` | lemma | Lemma 2.2 proof | SUPPORT |  |
| `inv_mem_Kset` | `Singer.lean:91` | lemma | Lemma 2.2 proof | SUPPORT |  |
| `neg_mem_Kset` | `Singer.lean:95` | lemma | Lemma 2.2 proof | SUPPORT |  |
| `Kadd` | `Singer.lean:114` | def | Lemma 2.2 proof | SUPPORT |  |
| `mem_Kadd` | `Singer.lean:120` | lemma | Lemma 2.2 proof | SUPPORT |  |
| `tr3_mem_Kset` | `Singer.lean:123` | lemma | Lemma 2.2 proof | SUPPORT |  |
| `tr3_mul` | `Singer.lean:138` | lemma | Lemma 2.2 proof | SUPPORT |  |
| `tr3K` | `Singer.lean:148` | def | Lemma 2.2 proof | SUPPORT |  |
| `tr3K_apply` | `Singer.lean:152` | lemma | Lemma 2.2 proof | SUPPORT |  |
| `FactorsThroughTrace` | `Singer.lean:158` | def | D14 / Lemma 2.2 | SAME |  |
| `card_Kset` | `Singer.lean:169` | theorem | Lemma 2.2 | SAME |  |
| `gauss` | `Singer.lean:248` | def | Lemma 2.2 | SAME |  |
| `singer_sum` | `Singer.lean:252` | theorem | Lemma 2.2 | SAME |  |
| `tr3Add` | `Trace.lean:39` | def | §3 | SUPPORT |  |
| `tr3Add_apply` | `Trace.lean:44` | lemma | §3 | SUPPORT |  |
| `card_Kadd` | `Trace.lean:48` | theorem | §3 | SUPPORT |  |
| `two_le_pow` | `Trace.lean:60` | lemma | §3 | SUPPORT |  |
| `exists_tr3_ne_zero` | `Trace.lean:77` | lemma | §3 | SUPPORT |  |
| `tr3_surjective_on_Kset` | `Trace.lean:129` | theorem | §3 | SUPPORT |  |
| `exists_tr3_eq_one` | `Trace.lean:139` | theorem | §3 | SUPPORT |  |
| `card_ker_tr3` | `Trace.lean:146` | theorem | §3 step 2 (trace-zero count) | SAME |  |
| `card_trace_zero_E` | `Trace.lean:197` | theorem | §3 (the two counts of the paper) | SAME |  |
| `card_trace_zero_K` | `Trace.lean:205` | theorem | §3 (the two counts of the paper) | SAME |  |
| `card_traceZero_units` | `Trace.lean:217` | theorem | §3 (the trace-zero units and `ℓ₁`) | SAME |  |
| `card_unitsPow_cube` | `Trace.lean:266` | theorem | §3 | SUPPORT |  |
| `TraceZeroUnits` | `Trace.lean:299` | abbrev | §3 | SUPPORT |  |
| `traceZeroSmul` | `Trace.lean:304` | def | §3 | SUPPORT |  |
| `traceZeroMulAction` | `Trace.lean:315` | instance | §3 | SUPPORT |  |
| `card_traceZero_orbits` | `Trace.lean:331` | theorem | §3 (the trace-zero units and `ℓ₁`) | SAME |  |
| `card_line_E` | `Trace.lean:396` | theorem | §3 (the trace-zero units and `ℓ₁`) | SAME |  |
| `normE` | `Transport.lean:33` | def | §3 | SUPPORT |  |
| `trE` | `Transport.lean:36` | def | §3 | SUPPORT |  |
| `normE_mul` | `Transport.lean:38` | lemma | §3 | SUPPORT |  |
| `trE_add` | `Transport.lean:42` | lemma | §3 | SUPPORT |  |
| `pow_card_six` | `Transport.lean:50` | lemma | §3 | SUPPORT |  |
| `normE_mem` | `Transport.lean:57` | lemma | §3 | SUPPORT |  |
| `trE_mem` | `Transport.lean:68` | lemma | §3 | SUPPORT |  |
| `chiTransport` | `Transport.lean:80` | def | §3 (the character transport) | SAME |  |
| `chiTransport_apply` | `Transport.lean:105` | lemma | §3 | SUPPORT |  |
| `normE_surjective` | `Transport.lean:112` | theorem | §3 (the character transport) | SAME |  |
| `chiTransport_ne_one` | `Transport.lean:147` | theorem | §3 (the character transport) | SAME |  |
| `chiTransport_trivial` | `Transport.lean:172` | theorem | §3 (the character transport) | SAME |  |
| `psiTransport` | `Transport.lean:212` | def | §3 (the character transport) | SAME |  |
| `psiTransport_apply` | `Transport.lean:232` | lemma | §3 | SUPPORT |  |
| `trAbs` | `Transport.lean:244` | def | §3 | SUPPORT |  |
| `tr3_trE_eq_trAbs` | `Transport.lean:248` | lemma | §3 | SUPPORT |  |
| `tr3_B_eq_trAbs` | `Transport.lean:261` | lemma | §3 | SUPPORT |  |
| `tr_chain` | `Transport.lean:275` | lemma | §3 | SUPPORT |  |
| `tr2_mem_Kset_m` | `Transport.lean:285` | lemma | §3 | SUPPORT |  |
| `Kset_three_of_mem` | `Transport.lean:296` | lemma | §3 | SUPPORT |  |
| `tr2K` | `Transport.lean:303` | def | §3 | SUPPORT |  |
| `tr2K_mem` | `Transport.lean:307` | lemma | §3 | SUPPORT |  |
| `psiB` | `Transport.lean:313` | def | §3 | SUPPORT |  |
| `psiTransport_factors` | `Transport.lean:344` | theorem | §3 (the character transport) | SAME |  |
| `gauss_transport` | `Transport.lean:389` | theorem | §3 (the character transport) | SAME |  |
| `line_sum_identity_transport` | `Transport.lean:416` | theorem | §3 (the character transport) | SAME |  |
| `mulShift` | `TransportGeneral.lean:40` | def | Thm 2.4, general line | SAME |  |
| `mulShift_apply` | `TransportGeneral.lean:44` | lemma | Thm 2.4, general line | SAME |  |
| `sum_mulShift` | `TransportGeneral.lean:49` | theorem | Thm 2.4, general line | SAME |  |
| `mulShift_char` | `TransportGeneral.lean:62` | theorem | Thm 2.4, general line | SAME |  |
| `normElement_mul` | `TransportGeneral.lean:84` | lemma | Thm 2.4, general line | SAME |  |
| `normClass_mul` | `TransportGeneral.lean:94` | lemma | Thm 2.4, general line | SAME |  |
| `transCoeffMul` | `TransportGeneral.lean:109` | def | Thm 2.4, general line | SAME |  |
| `transCoeffMul_eq` | `TransportGeneral.lean:118` | theorem | Thm 2.4, general line | SAME |  |
| `transCoeffMul_eq_mulShift_twoAminusBB` | `TransportGeneral.lean:146` | theorem | Thm 2.4 | NARROWER | `p ≠ 2` (odd `s`) |
| `exists_transCoeffMul` | `TransportGeneral.lean:159` | theorem | Thm 2.4 | NARROWER | `p ≠ 2` (odd `s`) |
| `chiField` | `TransportLine.lean:32` | def | Thm 2.4 (coefficient side) | SAME |  |
| `chiField_apply_unit` | `TransportLine.lean:61` | lemma | Thm 2.4 (coefficient side) | SAME |  |
| `chiField_trivial` | `TransportLine.lean:74` | lemma | Thm 2.4 (coefficient side) | SAME |  |
| `chiField_ne_one` | `TransportLine.lean:89` | lemma | Thm 2.4 (coefficient side) | SAME |  |
| `normElement` | `TransportLine.lean:109` | def | Thm 2.4 (coefficient side) | SAME |  |
| `normClass` | `TransportLine.lean:121` | def | Thm 2.4 (coefficient side) | SAME |  |
| `chiField_normClass` | `TransportLine.lean:127` | lemma | Thm 2.4 (coefficient side) | SAME |  |
| `normElement_val` | `TransportLine.lean:143` | lemma | Thm 2.4 (coefficient side) | SAME |  |
| `transCoeff` | `TransportLine.lean:151` | def | Thm 2.4 (coefficient side) | SAME |  |
| `transCoeff_char` | `TransportLine.lean:158` | lemma | Thm 2.4 (coefficient side) | SAME |  |
| `normClass_chiTransport` | `TransportLine.lean:208` | lemma | Thm 2.4 | SUPPORT |  |
| `lineB_sum` | `TransportLine.lean:220` | lemma | Thm 2.4 (coefficient side) | SAME |  |
| `transCoeff_char_twoAminusBB` | `TransportLine.lean:255` | theorem | Thm 2.4 | NARROWER | `p ≠ 2`, and `B` fixed to the trace-zero line `lineB`; the paper quantifies over every line `B` of the small plane |
| `transCoeff_aug` | `TransportLine.lean:275` | lemma | Thm 2.4 (coefficient side) | SAME |  |
| `transCoeff_eq_twoAminusBB` | `TransportLine.lean:300` | theorem | Thm 2.4 | NARROWER | `p ≠ 2`, and `B` fixed to the trace-zero line `lineB`; the paper quantifies over every line `B` of the small plane |
| `separable_cyclotomic_zmod` | `ValuationZN.lean:32` | theorem | Thm 2.5 proof (valuation) | SUPPORT |  |
| `squarefree_cyclotomic_zmod` | `ValuationZN.lean:39` | theorem | Thm 2.5 proof (valuation) | SUPPORT |  |
| `heightOneVal` | `ValuationZN.lean:53` | def | Thm 2.5 proof (valuation) | SUPPORT |  |
| `heightOneVal_mul` | `ValuationZN.lean:59` | theorem | Thm 2.5 proof (valuation) | SUPPORT |  |
| `heightOneVal_nonneg` | `ValuationZN.lean:77` | theorem | Thm 2.5 proof (valuation) | SUPPORT |  |
| `heightOneVal_zero` | `ValuationZN.lean:83` | theorem | Thm 2.5 proof (valuation) | SUPPORT |  |
| `padic_step_dedekind` | `ValuationZN.lean:93` | theorem | Thm 2.5 proof (valuation) | SUPPORT |  |
