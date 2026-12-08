# VERIFICATION — what was run, what was re-run, and what was not

This paper has a **partial Lean development**, described in §8, and makes no claim of full formal
verification. All fifteen layers of the series' battery **were** run. Layers 4–9 are properties of the
declarations that exist, so the partial tree carries them for the 267 declarations and 211 theorems it has
— with the counts in §5 and the raw records in `verification/battery/` and `LEAN_BATTERY.md`. Layers 10–15
were run
on the formalised part and per declaration: definition bridges (10), name and line anchors (11), the
prose read against the code (12), a blind re-statement (13), the declaration-by-declaration audit (14)
and the claim-by-claim comparison with the sources (15). Nothing in this record or in the paper says that
a theorem of the paper is machine-checked when it is not. What was verified is the mathematics by reading, the literature by
search, every number by re-running the archive's own programs, and the part of the Lean tree that §7
describes, by its own gate and axiom audit.

## 1. The record of the run

| stage | artifact | outcome |
|---|---|---|
| 1 novelty gate | `GATE.md`, `SCOUT.md` | 22 rows: 12 `NONE-FOUND`, 4 `EXISTS-PARTIAL` with a named gap, 6 `EXISTS-FULL` (all lemmas or results the paper does not claim); decision `REFRAME` |
| 2 pre-review | `REVIEW_TRIAGE.md`, `reviews/` | three model families, ten section-parts each, blind to each other; every finding dispositioned |
| 3 formalisation | `lean/`, `lean/COVERAGE.md`, `lean/PIN.md` | a partial tree: 264 declarations, gate PASS, no `sorry`, three standard axioms; §7 says statement by statement what it proves |
| 4 battery | `LEAN_BATTERY.md`, `verification/battery/` | all fifteen layers run at the pin: gate PASS 264 declarations, 3,291 jobs; tamper 53/53; 274 ablation jobs with 2 hypotheses UNUSED; 446 conclusion mutants, 443 killed, 3 timeout, 0 survived; 0 contradictory hypothesis sets; linter 2 warnings (the unused `hcard`) |
| 5 house format | `paper/PAPER.md`, `paper/paper.tex`, the PDF, `FORMAT_CHECK.log` | 21 pages, 14 numbered sections, 249-word abstract, 21 references, 0 format fails |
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

## 5. The fifteen layers

The series checks a paper in fifteen layers. All fifteen were run. Layers 4–9 are properties of the
declarations a tree contains and were run at the pin on jack (2026-12-07); the partial tree carries them for
what it has, and the counts below say how far each reaches. Layers 10–15 were run on the formalised part, per
declaration. Raw records in `verification/battery/`; the run is written up in `LEAN_BATTERY.md`. The paper's
§11 summarises the same list for a reader; this is the record.

| layer | run? | result | record |
|---|---|---|---|
| 1 build | yes | `lake build SingerNorm` at `ed6783d`: 3291 jobs, exit 0 | `lean/BUILD.log` |
| 2 no hole | yes | no `sorry`/`admit`/`native_decide` in `SingerNorm/` | `lean/gate.sh` |
| 3 axioms | yes | 264 declarations, each with one `#print axioms` report, all on the three standard axioms | `lean/AXIOMS.log` |
| 4 hypotheses used | yes | 146 declarations with hypotheses, 274 jobs: 272 NEEDED, 2 UNUSED (`congruence_final`'s `1 ≤ m`, `lineB_sum`'s `hcard`), 0 skipped, 0 timeout, controls compiled | `verification/battery/GAPCHECK_REPORT_2026-12-07.md` |
| 5 conclusion used | yes, both halves | 211 theorems, 446 mutants, 443 killed, 3 killed only by timeout, 0 survived; 25 declarations produced no mutant, and `lemma14_divisibility` has 3 hand-written mutants, all killed; witnesses: **129 of 211 SAT-CERTIFIED**, 82 unresolved (57 of the 85 field-order rows now need a character or element witness rather than an instance, 13 the abstract plane, 9 a number field, 3 witness-search misses) | `verification/battery/RUNALL_REPORT_2026-12-07.md`, `SAT_REPORT.md`, `verification/galois/` |
| 6 forbidden constructs | yes | token scan clean; linter 2 warnings in 17 files, both the unused `hcard` in `psiB` and `lineB_sum` | `verification/battery/lint.json` |
| 7 tamper | yes | 53 planted defects rejected, 0 missed, tree restored byte-identically | `lean/tests/tamper.sh` |
| 8 mutation | yes | 446 mutants over 211 theorems: 443 killed, 3 timeout, 0 survived, 0 unattributed | `verification/battery/RUNALL_REPORT_2026-12-07.md` |
| 9 contradiction | yes | 211 probes: 0 contradictory, 152 ok, 59 no-hypothesis, 0 invalid, 0 timeout | `verification/battery/RUNALL_REPORT_2026-12-07.md` |
| 10 definition bridges | yes | 14 definitions bridged, 3 narrowings found, none that changes a sentence | `LAYER10_BRIDGES.md` |
| 11 name / line anchors | yes (names; no line anchors exist in this paper) | 12 modules, 54 declaration names, 0 failures | `paper/NAMECHECK.log`, `LAYER11_ANCHORS.md` |
| 12 prose against code | yes | the counts of §10 corrected: 264 gated of 267 declarations; Theorem 2.4 for odd `s` | §10 of the paper |
| 13 blind re-statement | yes, **not kernel-checked** | 11 restatements by a writer with the prose alone; 1 same, 4 narrower, 6 unpaired | `LAYER13_COMPARISON.md` |
| 14 restatement audit | yes | 267 declarations: 122 same, 10 narrower, 135 support, 0 stronger/different/orphan | `LAYER14_RESTATEMENT_AUDIT.md` |
| 15 claims against sources | yes | 19 claims; 2 wording corrections; the two blind spots closed by a second pass | `LAYER15_CLAIMS.md`, `NOVELTY_FULLTEXT.md` |

Three things the table makes plain and the paper should not be read without. Layer 13 is at **reduced
strength**: the skill's instrument is a Lean comparison of the blind statements with the real ones, and
the blind writer had no Lean, so the comparison is textual against the `#check`ed signatures. The
satisfiability half of layer 5 reaches 129 of the 211 theorems: for those, Lean has been shown a model of
the hypotheses together with every section variable in scope, so they are not vacuously true. For the other
82 it says nothing, and the obstacle is reach, not contradiction — layer 9 finds none. The first pass left
110, 85 of them blocked by one missing instance (`Fintype (GaloisField p n)` at the pin); `Fintype.ofFinite`
supplies it and 28 of those rows now carry a compiled witness (`verification/galois/GALOIS_WITNESS.lean`).
The 57 still unresolved in that group need a character, an element of prescribed trace or norm, or a
quotient of units — a term per row, not an instance; 13 need an inhabited witness for the abstract plane of
Lemma 2.6; 9 a number field; 3 are witness-search misses. And layers 4–9 and 10–15 together say nothing about the hand proofs of
§3–§8: they establish that the tree's proofs use their hypotheses and conclusions as stated, that the Lean
statements say what the paper says where they exist, that the names are real and that the claims are
sourced.

## 6. The format gate

`paper/check_paper_format.py` is the reimplementation of the lost `check_paper_format.py` (spec gap G1),
adapted for a paper with a partial Lean tree: it keeps the house checks and the "the paper claims no
machine or formal verification" check, and it requires the hand-check clause to be **present**, at the
strength the author confirmed (2026-12-06T19:58Z, id 15561382). Its last run (`FORMAT_CHECK.log`) reports
15 rows, 0 fails: no version token, abstract 249 words, 14 numbered sections, 21 references, 21 pages,
title 100 characters, no claim of formal verification, no claim of peer review, hand-check clause present,
AI paragraph present (185 words), no placeholders, no unresolved references, no missing glyphs, and no
`Undefined control sequence` in the log — the last row was added at v1.17.0, because xelatex in
nonstopmode skips an undefined macro and prints the PDF without it, which is how §10's `\Q` went missing.

**The house checker, and its one known false positive (v1.19.0).** The AFM house checker
(`.claude/skills/afm-paper-format/scripts/check_paper_format.py`, run with `--final --lean-tree lean
--pdf paper.pdf`) reports **one** failure and one warning. The failure is a false positive: the paper
cites two artefacts by their own version labels — `v1.0.1` of [Bal26] and `v1.0.1` of [Mar26] — and the
checker reads any `v1.0.1` in the prose as a version token of *this* paper. The references are correct
as they stand and were not edited to please the check. The warning is that the title does not say what
kind of result it is ("… in Lean 4"); the paper is not a formalisation paper, and the title was left
alone. Both are recorded here rather than fixed by changing the paper's text.

## 7. The deposit, verified the way a reader would

From a fresh clone of the tag of record (`v1.19.2`):

```
git clone <repo> fresh && cd fresh
sha256sum -c DEPOSIT_ZIP.sha256        # Paper-Singer-deposit.zip: OK
mkdir unpack && cd unpack
unzip -q ../Paper-Singer-deposit.zip
sha256sum -c SHA256SUMS                # 178 files, 0 failures
```

The archive holds 182 files (181 listed in its `SHA256SUMS`, which cannot list itself); the paper PDF in
it is `paper/Norms of Lines and Singer-Invariant Two-Intersection Sets.pdf`.

## 8. The Lean tree (added in round 3)

**Statement numbers.** This record and `LEAN_L17_SCOPE.md` use the author's draft numbering — Theorem 1.1, Theorem 1.3, Lemmas 1.4–1.7 — while the printed paper and the layer records use Theorem 2.4, Theorem 2.5 and Lemmas 2.1, 2.2, 2.3, 2.6. The mapping is one line of `lean/COVERAGE.md`.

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
fifteen-layer battery of the series is applied to this paper as far as it reaches: layers 4–9 were run at
the pin on the declarations that exist, including the witness half of layer 5, which reaches 129 of the 211
(the counts are in §5 and the raw records in `verification/battery/`), and they cannot reach the seven
numbered statements with no Lean counterpart.

## 9. The index-3 recomputation (round 4)

Remark 6.1(4) now records the index-3 types at `s = 25` and `s = 64`, and the three-valued cases at `s = 7`
and `s = 13`. They were computed for this deposit, independently of the reviewer who reported them: for each
`s`, a Singer difference set `B` of `PG(2,s)` in `Z_N` (`N = s^2+s+1`) from the trace-zero condition in
`GF(p^{3e})`, the multiset `D = 2A − B·B` of Theorem 2.3, and the convolution `S·D^(-1)` for the three
cosets `S` of the index-3 subgroup. Controls: `s = 4` gives `(3,7)` and `s = 16` gives `(75,91)`, both as in
the paper. Results: `s = 25` gives `(192,217)` with line numbers `{7,12}`, `s = 64` gives `(1323,1387)` with
`{19,27}`, `s = 7` gives `(13,16,21)` and `s = 13` `(49,57,64)`. The two-valued cases satisfy the congruence
of Theorem 2.5.

## 10. The public repository, and the fresh-clone verification

The deposit is published at **https://github.com/jpbald93/singer-norm-two-intersection-sets** (public;
the push is authorised by his DM message of 2026-12-06T19:00Z, id 15553597). Tag `v1.16.0` is commit
`af25e96`, which carries `Paper-Singer-deposit.zip` and `DEPOSIT_ZIP.sha256` at the repository root, and
was verified from a **fresh clone of the public URL made without any credential**: cloning at `v1.16.0`
gives `Paper-Singer-deposit.zip: OK` under `sha256sum -c DEPOSIT_ZIP.sha256`, and unpacking the archive
gives 159 files with all 158 entries of `SHA256SUMS` OK (the `v1.16.0` archive). `v1.17.0` added the round of `CHANGE_LOG.md` §31 — the two
`[Bal26]` locators and that entry's bibliography, the coverage sentences of §1.3 and §10, the definition
of `\Q` that the paper build had been silently dropping, and the stale sections of this record. The tag
of v1.18.0 added the round of `CHANGE_LOG.md` §32 — the even-`q` case of Lemma 1.7 in
`lean/SingerNorm/HasseDavenportEven.lean`, so that the case `m = 2` is machine-checked at every `q`, with
the tree's counts (264 declarations, tamper 53/53), the coverage and scope records, and §1.3 and §10 of
the paper updated to match. The tag of `v1.19.0` added the pipeline pass of `CHANGE_LOG.md` §33 — the five layer records of §5,
the new §11 of the paper with its fifteen-layer map, the house-format pass, the fourth review and its
triage, the full-text novelty pass on the two blind spots, and the record repairs that pass turned up.
The tag of `v1.19.1` added the battery run of `CHANGE_LOG.md` §34: layers 4–9 on the tree at the pin,
with `LEAN_BATTERY.md` and `verification/battery/`, and the paper's §11 reporting them as run rather
than waived; no Lean file changed. **The tag of `v1.19.2`** added the Baer
proposition of `CHANGE_LOG.md` §35 — Proposition 2.12 with its proof, the rewritten abstract, §1.2,
§1.3, Remark 6.1(4) and §13, the proposition checked numerically for `s = 4, 9, 16, 25, 49, 64, 81`
(`verification/baer/`), and the record updates of §11 below, `REVIEW_TRIAGE.md` §9, `LAYER15_CLAIMS.md`
and `lean/COVERAGE.md`. **The tag of `v1.19.3`** added layer 5's witness half (`CHANGE_LOG.md` §36):
101 of the 211 theorems SAT-CERTIFIED and 110 unresolved, with the reason table, `SAT_REPORT.md`,
`SAT_RESULTS.jsonl` and the paper's §11. **The tag of `v1.19.5`** closes the `Fintype` obstruction and the
`lemma14_divisibility` mutant hole of `CHANGE_LOG.md` §38: 28 of the 85 field-order rows carry a compiled
`GaloisField` witness (`verification/galois/`), layer history reads 129 of 211 certified, and Lemma 2.6's
formalisation has 3 killed mutants. **`v1.19.4`** applied R3, R4 and
R7 of the fourth review (`CHANGE_LOG.md` §37 and `REVIEW_TRIAGE.md` §10) — §12's novelty narrowed to
Theorem 2.5, Theorem 2.8 and the applications with the index-3 sets named as the classical semiprimitive
case ([BM72], [SW02]); §7's planar-size count proved in three lines instead of cited; and the even-`s`
clause moved into Theorem 2.4. The tree stays at `ed6783d` and no Lean file changed. The paper is 21
pages. Its deposit zip sits at the repository root, in the same commit as the tag of record.

## 11. The Baer proposition (round 5)

Proposition 2.12 — for `s = t²`, the cosets of the subgroup `U` of order `t²+t+1` of `A` satisfy
`ν⁻¹(aU)` of type `(t+1, s+t+1)` — was added on the author's instruction of 2026-12-07 ("Round for the
Baer proposition", the first option of the v1.19.0 hand-back). The proof is in §6; this section records
the numerical check that accompanies it, because the proposition adds a statement to a published paper.

Two independently written programs are in `verification/baer/`. `baer_check.py` works in `F_{s^6}`: it
represents the `s²+1` points of the trace-zero line `ℓ₁` as `u₁ + λu₂` (`λ ∈ F_{s^2}`) together with
`u₂`, where `u₁ = x^{s^2} − x` and `u₂ = x^{s^4} − x` are trace-zero; computes the class of the norm of
each point in `A = K^*/F_s^*` from a log table of `K^*`; and reads the intersection numbers of `ν⁻¹(aU)`
off the cyclic correlation of that class count with the indicator of `U`. It was run for
`s = 4, 9, 16, 25, 49, 64, 81`, and the two values are `t+1` and `s+t+1` in every case: `(3,7)`,
`(4,13)`, `(5,21)`, `(6,31)`, `(8,57)`, `(9,73)`, `(10,91)`. `baer_brute.py` is a different program
that enumerates the whole point set of `PG(2,s^2)` and intersects every line with `ν⁻¹(U)` directly; it
was run at `s = 4` and `s = 9` (273 and 6643 lines) and agrees. Output:
`verification/baer/BAER_CHECK.log`.

What the check does and does not establish. It confirms the type for those seven squares and, at `s = 4`
and `s = 9`, it confirms it by direct incidence rather than through the group ring; it does not prove
the proposition, whose proof is the five-line argument of §6. It also reconfirms, at the new cases, the
two smallest members of the family that the paper already had — the `s = 4` cosets are the three Baer
subplanes of `PG(2,4)`, and the `s = 9` one is the index-`7` example of §13 — and it adds `s = 49` and
`s = 81`, which the referee's list did not contain.

## 12. The R3, R4 and R7 round (v1.19.4)

The three findings left to the author at v1.19.3 were applied on his instruction of 2026-12-08 (task #31,
DM message 16029190). Each is a text change; none touches the Lean tree, which stays at `ed6783d`.

R3 corrects the novelty scope. The index-3 orbits at `s = 16, 25, 64` are two-intersection sets whose
two-weight property is the classical semiprimitive case of Baumert–McEliece [BM72] and one of the two
infinite families of Schmidt–White [SW02]. §12 therefore claims novelty only for Theorem 2.5, Theorem 2.8
and the applications (the norm interpretation and the `B^[2]` description of the conic stay as the paper's
reading of [FMX16]'s identity), the even-`s` reading is no longer listed as a separate construction, and
§1.3, Remark 6.1(4) and §12 say the index-3 sets are not claimed as new beyond the exhaustive count for
`s = 4`.

R4 replaces a citation by a proof. In §7 the size of a planar set of type `(m,n)` in `PG(2,s²)` was quoted
from [Bal26]; the sentence now counts flags and point pairs and solves the resulting quadratic. With
`k` the size and `x`, `y` the numbers of `m`- and `n`-lines, `x + y = s⁴ + s² + 1` and
`mx + ny = k(s² + 1)`; counting the pairs of points of the set on common lines gives
`C(m,2)x + C(n,2)y = C(k,2)`; elimination gives `k² − (1 + (m+n−1)(s²+1))k + mn(s⁴+s²+1) = 0`. For the
Tallini Scafati values `m = (s−1)²/2`, `n = (s²+1)/2` one has `m + n − 1 = s² − s`, so that
`m(s²+s+1)` and `n(s²−s+1)` have the quadratic's product and sum and are its roots. The identity
`expand((k − m(s²+s+1))(k − n(s²−s+1))) = k² − (1+(m+n−1)(s²+1))k + mn(s⁴+s²+1)` was checked in sympy
before the sentence was written; at `s = 9` the roots are 2912 and 2993, the two sizes §8 uses.

R7 moves the even-`s` result into the statement where it is claimed. Theorem 2.4 now ends with the even
case, `B·B = B + 2E` and `ν(ℓ)` equal to `aB` counted once and `a(A∖(B∪E))` twice, `E` the `s(s+1)/2`
products of distinct points of `B`; the derivation (squaring is an automorphism of `K` fixing `F` setwise,
`B^[2] = B`) stays in Remark 4.4 and the theorem's proof now points to it. The abstract and §1.2 already
stated both parities; §12 was aligned.

The additions are prose: three lines in §7 and two sentences in Theorem 2.4, plus the recording sentences.
The paper grew from 20 to 21 pages and from 20 to 21 references ([BM72] added). The format gate is
unchanged at 0 fails. No Lean statement was added, so the tree's Theorem 2.4 remains odd-`s`; §10 and §11
of the paper say so, and that gap is the tree's scope, not a mismatch introduced here.

## 13. The blind delta read (v1.19.6)

Two independent reads of the text as it stood at v1.19.5 were commissioned on 2026-12-08 (DM message
16053156), one per model family, each given the source, the PDF and the diff of `paper/PAPER.md` from
v1.19.0 to v1.19.5, and blind to every earlier review. Neither found a false theorem. Both found the same
statement defect, and it is repaired here: Theorem 2.4 introduced `B` as "a line", while the even-`s`
clause of the theorem, `B·B = B + 2E`, is true only for the trace-zero line. At `s = 2` the reviewer's
counterexample is `B = {3,5,6} ⊂ Z₇` with `B^[2] = B`, but `1 + B = {0,4,6}` has `(1+B)^[2] = {0,1,5}`;
in general `(cB)·(cB) = c²(B·B) = cB + 2c²E`, so the line in the product is `cB`. The identity
`ν(ℓ) = a(2·PG(2,s) − B·B)` is unaffected — `a` absorbs the shift — but the display was false as written,
and Theorem 2.4, the two §1 sentences that introduce `B`, and the abstract now fix `B` as the trace-zero
line. Twelve further text findings (Baer preimages, the §6 embedding, `λA`, the §7 flag count, the §9
line orbits, §13's opening sentence, the §12 recap, the abstract's "its size", §10's even-`q` synopsis,
the §11 counts, §15 on Theorem 2.5) are applied; two suggestions were declined with reasons. The
row-by-row record is `REVIEW_TRIAGE.md` §11.

No number of the paper changed, no Lean file changed, and the tree stays at `ed6783d`. The build is
21 pages, format gate 0 fails, abstract 250 words; the deposit verifies from its own unpack and from a
fresh clone of the tag.

## 14. The round-10 residuals (v1.19.7)

After v1.19.6 was shipped, the round-9 findings were checked row by row against the text of the tag
rather than against the disposition list. Four places carried an older wording: Remark 6.1(4) named "the
Baer subplanes" instead of the preimages `ν⁻¹(aU)`; §1 still claimed priority for the `s = 4` exhaustive
count after §12 had dropped it (the clause is deleted, not restored); §11's Layer 4 base (146 of 267) was
missing; and §1 used `A` before §2 defined it. All four are applied; "on jack" is kept, as the series
does. The record is `REVIEW_TRIAGE.md` §12; the text change is `CHANGE_LOG.md` §40.

The build is 21 pages, the format gate 0 fails, no number of the paper changed, no Lean file changed, and
the tree stays at `ed6783d`. The deposit verifies from its own unpack and from a fresh clone of the tag.
