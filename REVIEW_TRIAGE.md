# REVIEW TRIAGE — three-model pre-review of "Norms of lines and two-intersection sets …"

**Shape.** Three reviewers of different families — Research Opus on Claude Opus 5.5, Research Argon on
GPT-6 Astra, Gemini Neon — each read the paper's ten section-parts against a checklist written for that
part (`reviews/PACKET.md`), in three separate task conversations, each blind to the others and told to
ignore other messages. The parts are the author's v2 sections, cut at theorem/proof boundaries: P1
abstract, P2 §1 to Related work, P3 Related work, P4 §2, P5 §3, P6 §4 first half, P7 §4 second half, P8
§5, P9 §6, P10 §7 and bibliography. The split is ten rather than eight because §4 and §6 exceed one
message; the deviation from the eight-part shape of the spec is recorded here.

**Reports received.** Astra: ten reports, with an independent recomputation of the projection (12 090
vectors, 314 orbits), the exhaustive counts 14/26/48 and the s=4 and s=16 types. Neon: ten reports.
Opus: [see §4 below].

**This is an automated pre-review by three model families, not peer review by three people.** The paper
says so in its Verification section.

## 1. Round 1 — every row dispositioned

| id | source | location | sev | finding | disposition |
|---|---|---|---|---|---|
| T1 | Astra P2.1 | §1, "orbits of H are complete arcs" | MINOR | completeness fails for s=2: the orbit is a triangle in PG(2,4) and a point off its three secants extends it | **APPLIED.** §1 now reads "complete (s²−s+1)-arcs except when s=2, where the orbit is a triangle in PG(2,4)". |
| T2 | Astra P2.2 | §1, "equivalent to two-weight codes of dimension three" | MINOR | a line has two intersection numbers and a 2-dimensional code; the correspondence needs a spanning hypothesis | **APPLIED.** "these two-intersection sets, when they span the plane, are equivalent to …". |
| T3 | Astra P3.1 | §1 and §11, CD01 | MINOR | CD01 introduced the incidence structure of complete-arc orbits and classical unitals isomorphic to PG(2,√q) — closer to this paper's quotient plane than the summary suggests | **APPLIED.** A new §1.4 *Related work* names that structure as the closest precedent and §11 repeats it; what is new is stated there as the norm realisation, the product identity, the class identification and the classification. |
| T4 | Astra P4.1; Neon P4.1 | Lemma 2.1 proof | NIT | "For y ∈ L" must be "y ∈ L*" (N(0)=0) | **APPLIED.** The house-format source already had L*; the point is recorded here because the v2 source had L. |
| T5 | Astra P4.2 | group-ring convention | MINOR | the pair-count formula is false for general integral group-ring elements (X=2[1], Y=[1] gives 2, not one pair) | **APPLIED.** The coefficient of a in X·Y^(−1) is now given as Σ_y X(ay)Y(y), with the pair count only for sets. |
| T6 | Astra P5.1 | Remark 4.1(1)–(2) | MINOR | the conic/internal/external description is an odd-s statement and the remark states it for all s | **APPLIED.** Remarks (1) and (2) now begin "Let s be odd"; the all-s arc conclusion stays with the coefficient bound of (4). |
| T7 | Astra P5.2 | Remark 4.1(4) | MINOR | "squaring … fixing F" is false pointwise when s=2^e, e>1 | **APPLIED.** "preserving F setwise"; the trace argument for B^[2]=B is unchanged. |
| T8 | Astra P6.1; Neon P6.1 | proof of the congruence, last line | MINOR | congruence modulo p does not justify dividing by N modulo p^f | **APPLIED.** The proof now invokes Lemma 2.6: p^j | q = p^{2e}, so j ≤ 2e and f = ⌈j/2⌉ ≤ e, hence s² ≡ 0, N ≡ s+1 (mod p^f), p ∤ N, and the division is valid. The conclusion is unchanged. |
| T9 | Astra P7.1 | Remark 6.1(2), p=5 | MINOR | dimension 15 describes a fixed-residue space; the union over residues is 16-dimensional | **APPLIED (part).** The archive's `classify_H.py` fixes the residue c and iterates c ∈ {0,…,4}; the line-incidence matrix over F₅ has rank 16, so the nullity for each fixed residue is 15 (independently recomputed for this triage). The sentence now says "fixes the common residue … a space of dimension 15 for each of the five residues". No change to the computation. |
| T10 | Astra P9.1 | Prop. 2.11, the 314 lifts | MAJOR | the packet had no programs, instances or solver logs, so the decisive runs are not auditable; timings do not show terminal statuses | **REJECTED.** The archive is part of the paper's deposit (`supplement/paperS-supplement`, 63 files, `SHA256SUMS` verifying) and Section 13 describes it; the review packet deliberately carried the text only. The archive's summaries record exactly what the finding asks for — `final statuses: {'INFEASIBLE': 314}`, `missing: []` for both CP-SAT models, and `status: {'Infeasible': 314}`, all 314 indices present, for the independent HiGHS model — so the terminal-status part of the finding is answered by the archive, and the residual part (no infeasibility certificate) is stated in the paper itself. Put back to its author in round 2 (§3). |
| T11 | Astra P9.2 | proof of Prop. 2.11, symmetry breaking | MINOR | the Boolean and its index are undefined, and the justification is valid for an S-variable, not an X-variable | **APPLIED.** The text now defines x as the indicator of S and i₀ = k₀ as a point of a fibre k₀ with 0 < n_{k₀} < 7; `lift81d.py` in the archive does exactly that (`k0 = next(kk for kk in range(M) if 0 < nv[kk] < f); md.Add(x[k0] == 1)`, with x the S-indicator). |
| T12 | Astra P9.3; Neon P9.1 | end of the s=9 consequence | MINOR | "73 ∤ 2" is the q = p² argument; |Aut(F₈₁)| = 4 | **APPLIED.** "73 ∤ 4 = |Aut(F₈₁)|"; the conclusion stands either way. |
| T13 | Astra P10.1 | concluding question | MINOR | s ≡ 1 mod 3 produces the subgroup, not two-intersection sets; an index-3 orbit need not have two intersection numbers | **APPLIED.** The question now asks whether every H-invariant two-intersection set is of one of the named kinds, and says explicitly that an orbit of G₃ need not itself have two intersection numbers, so the question is which unions do. |
| T14 | Astra P10.2; Neon P10.1 | bibliography, CD01 | MINOR | pages missing | **APPLIED.** The house-format bibliography carries "European J. Combin. 22 (2001) 455–464" and the DOI. |
| T15 | Neon P10.2 | bibliography, Ih24 | NIT | no year | **APPLIED.** "arXiv:2411.16288 (2024)". |
| T16 | Neon P10.3 | bibliography, MWX19 | NIT | key ends "19" but the preprint is 2018 | **NO CHANGE.** The key is a label, not a date; the entry's "arXiv:1809.03007 (2018)" is what Astra verified against the arXiv record. |

**Totals.** 16 rows: 12 APPLIED, 1 APPLIED (part), 1 NO CHANGE, 1 REJECTED (put back in round 2), 1 row
(T4) that was already fixed in the source before the review and is recorded for completeness. **0
BLOCKER outstanding; no reviewer found a false theorem statement.** Neon's P1, P2, P3, P5, P7, P8 and
Astra's P1, P8 found nothing; Astra's P8 verdict — the invariant-plane proof of Corollary 2.9 is valid —
is the strongest positive statement in the round.

## 2. What the reviewers verified independently

- Astra recomputed the projection from its own primitive polynomial in F_{3^12}: D = 2A − B·B with a
  specific B in Z₉₁, seven unit pivots, six free coordinates, **12 090 vectors and 314 orbits**, the bounds
  224…287 and the residue 8 modulo 9 — all matching.
- Astra enumerated the quotient subsets for s = 2,3,4 independently: **14, 26, 48** sets, with the s=4
  sizes and multiplicities 5:21, 16:21, 7:3, 14:3, and types (3,7) and (75,91) with quotient intersections
  {1,3} and {3,7}.
- Astra checked the bibliographic records it could reach ([FMX16], [CEK01], [Ih24], [Mom17], [MWX19],
  [TS72], HP01, Giu02) and found no contradictory metadata.

These are the checks a reviewer can make without the archive, and they agree with the paper.

## 3. Round 2 — adversarial closure and a fresh read

*Adversarial closure.* The one rejected finding (T10) was put back to its author (Research Argon, task
#24) with the archive's status summaries attached. Its answer, verbatim in substance: the P9 MAJOR is
**withdrawn as a finding against the paper** — "the deliberately text-only packet's omission of the
deposited supplement was a limitation of my review, not a defect in the paper"; the summaries show all 314
classes infeasible with none missing for both CP-SAT models and HiGHS, earlier UNKNOWN runs resolved, and
the unital control succeeding; the absence of solver-independent certificates "remains, but does not by
itself sustain the MAJOR". The same answer confirms all nine revised passages as correct and adds one
precision — for a nonzero fixed residue the 15-dimensional solution space is affine, not linear — which
was applied ("an affine space of dimension 15 for each of the five residues").

*Fresh read.* A model that saw no round-1 report (GPT-6.2, agent "GPT", task #23) read the revised paper in
five parts (R1–R5) with the same severity vocabulary. Its verdict was "hold the manuscript for revision":
no error in the core hand proofs, but the novelty credit, the verification wording and the description of
the order-73 search needed correction. Eleven findings, two of them `BLOCKER`; all dispositioned below.

## 3b. Round 2 — every row dispositioned

| id | source | location | sev | finding | disposition |
|---|---|---|---|---|---|
| S1 | R1.1; R2.1; R5.3 | §1.2, §1.3, Remark 4.1(2), §11 | MAJOR | [FMX16, §4.1] already gives the group-ring identity $g_{E,N}=-(p^fS-\Z_N)^2$ and reads the coefficients of $S^2$ as passant/tangent/secant intersections with a conic, so the paper's caveat "we claim the identity and geometry, not the values" gives too little credit; the period of a class is $s^2\nu(a)-M$ | **APPLIED.** §1.2 and §1.3 now state the equivalence in Gauss-sum form, give the period formula, and claim only the norm interpretation, the conic $C=B^{[2]}$, the $\Ext/\Int$ count and the even-$s$ form. Remark 4.1(2) credits [FMX16, §4.1] with the conic reading and names $B^{[2]}$. §11's priority sentence rewritten. The gate is amended (`GATE.md`, amendment section): F4 and F5 move to `EXISTS-PARTIAL` with named gaps, and the earlier `NONE-FOUND` is recorded as wrong. |
| S2 | R1.2 | §1.3 | MAJOR | the types (3,7), (10,14), (75,91) are parameters of [CD01]/Brouwer's known orbits, not new | **APPLIED.** §1.3 now says the new item is the exhaustive count for s=4 and that the types are parameters of known examples. |
| S3 | R1.3 | §1.3 | MAJOR | "the theorems are proved by hand, and the computer enters only in Section 9" misdescribes the s=9 exclusion, whose last step is a solver run | **APPLIED.** The sentence now separates the hand proofs (Sections 5–7) from the enumerations and from the last step of Proposition 2.11, which reports 314 infeasible programs and no certificate. |
| S4 | R2.2 | Remark 4.1(4) | MINOR | "the image of a line is the line B counted once" is true for ℓ₁, not for every line | **APPLIED.** "the image of ℓ₁ is … and the image of a general line is a translate of that". |
| S5 | R3.1 | Remark 6.1(2) | BLOCKER | "We verified Theorem 2.8 by exhaustive computation" reads as machine verification of a theorem about every prime | **APPLIED.** "As a numerical check, the unions of H-orbits … were enumerated for p=2,3 and 5 and are exactly … in agreement with Theorem 2.8 at those primes." |
| S6 | R4.1 | proof of Prop. 2.11, projection | MAJOR | the congruences alone do not give 12 090 vectors; the full bounds 224…287 for every translate are indispensable | **APPLIED.** The paragraph now says the enumeration keeps those satisfying the full bound for every t and notes that the congruences alone leave more vectors. The reviewer's own count (43 173 without the bounds, 12 090 with them) agrees with the archive's program, which filters on the full bound. |
| S7 | R4.2 | proof of Prop. 2.11, the lifts | MINOR | infeasibility is stated as fact before the section discloses that only solver statuses exist | **APPLIED.** "CP-SAT reports all 314 problems infeasible", "HiGHS reports all 314 infeasible", and the certificate gap is stated in the same paragraph. |
| S8 | R5.1 | §10 | BLOCKER | the section's claims imply broader machine verification than was performed, and "no part of this verification can be checked without trusting a solver" is too broad | **APPLIED.** The section is retitled "Verification of the computations" and rewritten: computational checks re-run on another machine, the exact list of numbers that agree, "finite computations: they check numbers, not theorems", and the solver-trust limit confined to the lifts. The acknowledgement carries the same carve-out. |
| S9 | R5.2 | §10, *Review* | MINOR | "automated pre-review" plus a categorical guarantee about dispositions overstates the process | **APPLIED.** "An AI-assisted editorial check and a pre-review, not peer review by people; the dispositions record the reasons, with any supporting calculation." |
| S10 | R5.4 | §13 | MINOR | "covers the identity for s ≤ 16" omits s=13 from the tested list | **APPLIED.** The tested set is now listed: {2,3,4,5,7,8,9,11,16}. |
| S11 | R5.5 | §9, the lifts | MAJOR | "infeasibility of the models as posed" neither matches Proposition 2.11 nor states its evidentiary basis | **APPLIED.** "If those reported statuses are correct and the implementation matches the reduction, the exclusion of Proposition 2.11 follows; no independently checkable lift certificate is supplied." |

**Round-2 totals.** 11 rows: 11 APPLIED, 0 rejected, 0 no-change. **0 BLOCKER outstanding** after the
revisions; the two blockers (S5, S8) were wording that implied machine verification, and both are gone —
the format gate's "no claim of formal verification" row re-ran clean on the rebuilt text.

**What the two rounds together changed in the mathematics:** two local corrections (the missing $j\le2e$
step in the congruence, $|\Aut(\F_{81})|=4$), and one change to what the paper may claim (S1). Everything
else was scope, attribution or wording.

## 4. Research Opus

Reported, late. Three attempts at the same text: the first (task #20, per-part packet) stalled for 57
minutes with no output and was cancelled; the second (task #25, whole paper plus the patch brief) was cut
off by a platform credit stop and resumed, and stalled again; the third run, on the same task, posted its
REVIEW at 16:39 UTC — ten findings (1 MAJOR, 9 MINOR) and twelve patches. Its report is triaged in §6.

So the panel is **Astra** (GPT-6 Astra: ten parts in round 1, whole paper in round 3), **Gemini Neon**
(ten parts, round 1), **Research Opus** (Claude Opus 5.5: whole paper, round 4) and the fresh round-2
reader (GPT-6.2) — three families.

## 5. Round 3 — a full-paper review on the revised text (6 December 2026)

A further review of the entire paper was run by Astra and by Opus 5.5, with the corrections applied. It
was part of the pipeline's review stage, not a request of the author's. Both were briefed in fresh tasks with the whole `PAPER.md` and asked for a findings table *and*
for the exact replacement text. Astra reported first; Opus 5.5's report arrived later and is triaged in §6.

### Astra (Research Argon, GPT-6 Astra), task #26

Astra read the whole paper and checked the proofs, the computations and the attributions. Its summary:
"the main hand proofs survive this review". Three findings, all applied.

| id | location | sev | finding | disposition |
|---|---|---|---|---|
| A1 | Abstract; §1 *What is not claimed* | MAJOR | the independent proof of [CEK00]'s characterisation was stated without its prime restriction; [CEK00] is for arbitrary prime powers and the necessity argument here uses the prime-plane lemma, the Hermitian-form argument giving only the converse | **APPLIED.** Abstract: "an independent proof, for the planes `PG(2,p^2)` with `p` prime, of the characterisation…"; §1: "we give an independent proof of its restriction to the planes `PG(2,p^2)` with `p` prime". Agrees with §2's Results paragraph and §11, which were already restricted. |
| A2 | §2, Lemma 1.6 (the dual set) | MINOR | `F` is undefined in the statement; it is defined only in §5 | **APPLIED.** The statement now says "put `F = S·ν(ℓ_1)^{(-1)}`, and write `F = mA + sX`". |
| A3 | §12, *Limits and open cases* | MAJOR | the first question was posed as open although the list it proposes is already incomplete: at `s = 9` the subgroup of index `7` has orbits of `949` points of type `(4,13)`, and `3 ∤ 91` | **APPLIED.** §12 now states the example with the computation projected to `Z_7` and the broader question. The numbers were checked for this run against the author's `D81.pkl` (`B` projections `(4,1,…,1)`, `B·B` projections `(22,13,…,13)`, convolution values `{4,13}` on `949` points) and against the literature: the parameters are [DGM+08, Table 1], now cited, so no novelty is claimed for them. |

Astra also reconstructed the §8 projection independently — `12 090` bounded vectors in `314` orbits (308 of
length 39, 6 of length 13) — obtained `|X| = 50`, checked the `(20,66,5)` line counts, recovered the `48`
sets at `s = 4`, and checked the `s = 16` types `(75,91)`; it found no defect in §§3–7 and reported no
positive claim of formal verification or peer review. Its literature check on the new example was not
carried into the paper beyond the `[DGM+08]` citation, because the claim that the pair `{4,13}` is printed
there could not be confirmed (the table gives `n = 949`, largest character `13`).


## 6. Round 4 — Opus 5.5's whole-paper review (16:39 UTC)

Opus read the whole text with the patch brief and reported "no BLOCKER": it re-derived the norm theorem,
the congruence including both cases of the valuation inequality, Lemmas 2.5–2.6, the classification, the
Hermitian-form argument and Corollary 2.9, and re-computed with its own code the 12 090 vectors in 314
orbits, the index-3 types, the 20/66/5 line counts, the dimension 15, the 2912/2993 sizes and the primes
list. One MAJOR, nine MINOR, twelve patches. Every row is dispositioned here.

| id | location | sev | finding | disposition |
|---|---|---|---|---|
| O1 | Abstract | MINOR | CEK00 reproof overclaims its scope | **ALREADY FIXED** by A1 in round 3; Opus read the pre-Astra text. The abstract now says "for the planes `PG(2,p^2)` with `p` prime". |
| O2 | Abstract | MINOR | "whose existence has been open for five decades" unqualified, though [Mar26] announces an exclusion for `q=9` | **APPLIED.** The abstract now reads "…has been open for five decades (for `q=9` an exclusion is announced)"; §11's "the introduction's statement" becomes "the abstract's statement". |
| O3 | §1.2 | MINOR | infeasibility stated as fact, and "both … MIP" misdescribes the models | **APPLIED.** "reported infeasible by two CP-SAT models and by an independently written MIP model solved with HiGHS; no solver certificate is supplied." |
| O4 | §1.1, §7, §11 | MINOR | [Bal26] described inconsistently: order 7 at `q=25` is used in §7 but missing from §11's list, and `q=49` is missing from §1.1 | **APPLIED (internally).** §1.1 now lists `q=9, 25, 49`; §11 now reads "excludes order 7 at `q=9` and at `q=25`, and order 43 at `q=49`". Consistent with §7's use of [Bal26, Prop. 8.1]. The author should confirm the numbering against [Bal26] itself, which is not in this deposit. |
| O5 | §1.3, Acknowledgements | MINOR | "Sections 5 to 7" omits §3–§4, implying Theorem 2.4 is not hand-proved | **APPLIED.** §1.3 now starts at §3 and adds Proposition 2.11 up to its last step; the acknowledgements say "Sections 3 to 7". |
| O6 | §6, Remark 6.1(3) | MINOR | "the congruence alone does not exclude them" is unsupported | **APPLIED.** "the congruence and counting alone give no contradiction; we do not know whether such sets of `PG(2,9)` exist." |
| O7 | Remark 6.1(4); §12 | MINOR | the s=4 and s=16 exceptions understate the failure: the index-3 orbits are two-intersection sets at s=25 and s=64, and have three values at s=7 and s=13 | **APPLIED, after independent verification.** This run recomputed `S·ν(ℓ₁)^(-1)` for s = 4, 7, 13, 25, 64 from `D = 2A − B·B` built with the paper's own trace construction in `GF(p^{3e})`: (3,7) at s=4 and (75,91) at s=16 reproduce the paper; (192,217) at s=25 with line numbers {7,12}, and (1323,1387) at s=64 with {19,27}, both consistent with the congruence; s=7 gives (13,16,21) and s=13 (49,57,64), three values. Remark 6.1(4), §12 and the abstract now say s = 4, 16, 25, 64, and the remark records the three-valued cases and the `p ≡ 2 (mod 3)` pattern. |
| O8 | §8, Lifting | MINOR | "the slowest in 652 seconds" cannot hold if the time limit was 120 s | **REJECTED.** The archive's `summary_lift81b.txt` records `max 651.7`, from `lift81b_main_part3.log` line 17: class 313, `INFEASIBLE`, `t = 651.7`. The 120-second limit applied to the batch that produced the three reruns (classes 193, 213, 233 at 184/425/467 s); class 313 ran in a later batch without that cap. No number can be taken "from the logs" other than the one already there. |
| O9 | §9 | MINOR | the modular p=5 search of Remark 6.1(2) is not described in §9, which promises every computation | **APPLIED.** §9 now names `classify_H.py`, the fixed common residue and the affine space of dimension 15 for each of the five residues, and records that it returns the same 62 sets. |
| O10 | §10 | MAJOR | "the lift problems that completed within their time limit" implies the re-run did not complete all 314 | **APPLIED as wording; the finding's premise is wrong.** `records/liftlogs/chunk0–3.log` contain 314 distinct indices, all `Infeasible`, none missing — so the re-run did complete. The sentence now reads "all 314 lift problems, each of which completed within its time limit". |

**Round-4 totals.** 10 rows: 8 applied, 1 already fixed in round 3, 1 rejected with log evidence (O8).
**0 BLOCKER outstanding**; the MAJOR (O10) was a wording ambiguity, and the re-run evidence closes it.

## 7. Round 5 — Opus 5.5 on the text as it now stands (6 December 2026)

At the author's request a further review of the whole paper was commissioned from Research Opus
(Claude Opus 5.5), blind, on the text after the reframing and after `Trace.lean` and §10's new statement
— the whole text, not a sample, with the same P1–P10 checklist the other reviewers used plus a P11 for
§§8–13, and with the claim sheet's 22 rows so that the attribution question could be judged.

**What was sent, and when.** Task #27 (`tsk~u-b6ba674e-2ef4-4c87-901a-1771e2421129~965e9257e53d49c1aaff71fd734a1a1c`),
created 2026-12-06T19:00Z; the packet was posted in its conversation at 19:00Z as message 15553715, three
attachments:

| file | bytes | sha256 |
|---|---|---|
| `PAPER.md` (the whole paper, current source) | 56 256 | `c9aa7d8583f2b10cc4f9c082a096dea646b6bd8b672bdee0179715d22cdf2e29` |
| `reviews/REVIEW3_CHECKLIST.md` (P1–P11) | 10 265 | `9bff05f987e5ea1e91ec7aa7e71bd5b84b084011394c22d3ebe0b704f795537e` |
| `reviews/GATE_SHEET_R3.md` (claim rows, no verdicts) | 10 578 | `3e6366d0aef0b700cbf98cc142d86beeb4c6058375cd2fcb81c6bfa902738046` |

**What came back: nothing.** The task was still running, with no report posted, when this deposit was
made: more than an hour after the reviewer started (19:00:38Z), with its process live and not stalled, and
after the two earlier attempts (§4) had failed in the same way — one stalled for 57 minutes and was
cancelled, the other was cut off by a platform credit stop and stalled. It is recorded as **no report
received**, not as a review that found nothing. No finding of this round has been triaged because none
exists to triage.

**What this does and does not mean for the deposit.** No text was changed in response to this round, so
the deposit's text is the text Astra's round 3 and Opus 5.5's round 4 (§6) produced, plus the reframing the
author accepted. The absence of a report is not evidence that the text is clean; the two reviews that did
report (§§5–6) and the fresh round-2 read (§3) are the review evidence this deposit has. If the task
reports later, its findings will be triaged in this section and, if any is right, the deposit re-tagged.

## 8. Round 6 — Opus 5.5 on the paper and the record set (7 December 2026)

Commissioned for the v1.19.0 pass. Two dispatches: **task #32** to the *Research Opus* agent
(`claude-opus-5-5`), blind, on the v1.18.0 tag — **no report**: the task was still running, with no
output beyond its opening line, ninety minutes after it started and at the moment this deposit was cut
(the third such attempt on this paper; see §4 and §7). And a second, independent read by the
*Claude* agent (`claude-opus-5-5`) on the v1.19.0 candidate plus `VERIFICATION.md` and
`LAYER14_RESTATEMENT_AUDIT.md`, blind to every earlier review — **twelve findings** (3 MAJOR, 6 MINOR,
3 NIT), verdict *minor revision*. Its report is `reviews/REVIEW_ROUND6_OPUS55.md`.

Its mathematics check is a positive result worth recording: it re-derived the conic and tangent
bijection of Theorem 4, the case split and the division by `N` of Theorem 5, Lemma 6's `n−m = 1` case,
Lemma 7 for all `c`, the Hermitian-form converse of Theorem 8, the Sylow and parameter arguments of
Corollary 9, Lemma 10's algebra (`|X| = 50`, residues `{2,5,8}`), the projection bounds, the planar
sizes 2912 and 2993, and it recomputed from fresh primitive polynomials the intersection numbers of
`ν⁻¹(S)` for `s = 4, 7, 9, 16, 25`, all matching the paper.

| id | finding | severity | disposition |
|---|---|---|---|
| R1 | Lean claims outrun the tree: "Lemma 2.1 in full" (the codomain and surjectivity are not there), "Theorem 2.4 for every line" (only the trace-zero `B`), no conic counterpart, and the record claiming a paper sentence that had not been written | MAJOR | **Applied.** §10 now says "up to the codomain", adds the trace-zero-`B` and `2A−(bB₀)² = b²(2A−B₀²)` shift and "the conic description is not formalised"; §1.3 says the divisibility holds in any plane of order `q`, hence in `PG(2,q)`; the acknowledgements' count sentence says "in group-ring form"; `LAYER14`'s F2 disposition now records what was actually done |
| R2 | The exceptions are not sporadic: for `s = t²` the Baer subplane `U` (order `t²+t+1`) gives `ν⁻¹(aU)` of type `(t+1, s+t+1)` for every square `s` — with `(3,7)` at `s=4`, `(4,13)` at `s=9`, `(5,21)` at `s=16`, `(6,31)` at `s=25`, `(9,73)` at `s=64` — so the `s=4` and `s=9` examples are the subfield family, and the `s=16,25,64` index-3 sets are a second family | MAJOR | **Applied at v1.19.2 (author's decision, 2026-12-07).** Proposition 2.12 with its proof (§6), the abstract, §1.2, §1.3, Remark 6.1(4) and §13 rewritten; the family named as the subfield family with [DGM+08, Table 1]; checked numerically for `s = 4, 9, 16, 25, 49, 64, 81` (`verification/baer/`), and brute-forced at `s = 4` and `s = 9`. See §9 |
| R3 | The index-3 family's two-weight property is the classical semiprimitive case (Baumert–McEliece; one of the two infinite families in Schmidt–White), not an empirical pattern; the novelty should be narrowed to Theorem 5, Theorem 8 and the applications | MAJOR | **Applied at v1.19.4 (author's decision, 2026-12-08).** §12's novelty narrowed to Theorem 2.5, Theorem 2.8 and their applications, the even-`s` reading removed from the list of new claims, and the index-3 sets named as the classical semiprimitive case in §1.3, §12 and Remark 6.1(4), with only the exhaustive count for `s = 4` claimed there. See §10 |
| R4 | §7's "A planar set of type (m,n) in PG(2,s²) has m(s²+s+1) or n(s²−s+1) points [Bal26]" is supported only by an unrefereed self-citation, and needs `(m,n)` restricted to the Tallini Scafati values | MINOR | **Applied at v1.19.4.** The three-line proof (flag count, point-pair count, the quadratic and its two roots) added in §7, with `(m,n)` the Tallini Scafati values; the claim no longer rests on [Bal26]. See §10 |
| R5 | §7's appeal to Lemma 7 should quote the count `(q+1)|K∩π| = c(q²+q+1)` and `gcd(q+1,q²+q+1)=1` | NIT | **Applied** |
| R6 | §8's reduction assumes `2A − B'·B'` for a `B'` attached to the same primitive element (`a = 1`); for an independently chosen difference set it holds only up to a multiplier | MINOR | **Applied** ("the trace-zero Singer difference set `B'` attached to the same primitive element … with `a = 1`") |
| R7 | The even-`s` form is claimed as a result (abstract, §1.2, §12) but appears only in Remark 4(4), not in Theorem 4 | MINOR | **Applied at v1.19.4.** The even-`s` clause added to Theorem 2.4, with its derivation in Remark 4.4 and the proof of Theorem 2.4 pointing there; abstract, §1.2 and §12 aligned. See §10 |
| R8 | The paper numbers its statements 1–11, `VERIFICATION.md` uses the draft numbers 1.1–1.7, the layer records use the printed 2.x numbers | MINOR | **Applied**: a concordance line now opens `VERIFICATION.md` §8, and `lean/COVERAGE.md` carried one already |
| R9 | §10–§11 are pipeline documentation (a fifth of the paper) and belong in the deposit; §10 also says the search result "is the two lists of Section 12", which has prose, not lists | MINOR | **Recorded, not applied**: cutting a fifth of the paper is the author's editorial decision; the "two lists" sentence is fixed to "the two paragraphs" |
| R10 | Proposition 11 is computational and unlabelled as such in its statement | MINOR | **Applied**: "Proposition (The case `s = 9`, computer-assisted)" |
| R11 | Notation: `ψ` used for additive and multiplicative characters; `q` reintroduced in §5; `g_{E,N}` undefined before use; `Ext`/`Int` defined after the theorem | NIT | **Recorded, not applied**: each is a house convention in this series (definitions after the statement), and touching them risks the layout for no mathematical gain |
| R12 | The abstract's "twice PG(2,s) minus B·B" holds only up to the translate `a` | NIT | **Applied**: "a translate of twice `PG(2,s)` minus `B·B` for a line `B`" |

R1–R12 as they stood at v1.19.0 changed no numbered statement's content; R2, R3, R4 and R7 were the
four that would. R2 has since been applied on the author's decision of 2026-12-07, which adds Proposition
2.12 (§9 below); R3, R4 and R7 have since been applied on the author's decision of 2026-12-08 (§10
below). The verdict *minor revision* stands for the v1.19.0 text; the text shipped at v1.19.4 is that
text with R2, R3, R4 and R7 applied.

## 9. Round 7 — the Baer proposition, applied (7 December 2026)

The author's decision on the v1.19.0 hand-back was its first option, **"Round for the Baer
proposition"** (task #31, 2026-12-07T20:55Z): R2 is applied rather than left open. What changed:

| item | change |
|---|---|
| Proposition 2.12 (new) | for `s = t²` and `U` the subgroup of order `t²+t+1` of `A`, the set `ν⁻¹(aU)` has type `(t+1, s+t+1)`; statement at the end of §2, five-line proof at the end of §6 |
| abstract, §1.2, §1.3, Remark 6.1(4), §13 | the exceptions are now: the Baer family for every square `s`, and the index-3 orbits for `s = 16, 25, 64`; the `s = 4` index-3 orbits are identified as the case `t = 2`, and the `s = 9` index-7 example as the case `t = 3` |
| §12, §15 | the family is named as the subfield family, with [DGM+08, Table 1]'s `s = 9` case, and no priority is claimed; the AI paragraph lists Proposition 2.12 among the statements with no Lean counterpart |
| §9, §10, §11 | a sixth computation: the check for `s = 4, 9, 16, 25, 49, 64, 81` by two independently written programs (`verification/baer/`), the brute-force one at `s = 4` and `s = 9`; §11 says the proposition is outside the tree |

The proof is the referee's, checked line by line: a line meets one coset of `U` in `t+1` points and every
other coset in one, so `ψ(B) = tψ(x₀)` for a character trivial on `U`; (eq:F) then gives
`ψ(F) = ψ(−s(ax₀⁻²U))`, both sides vanishing off `U`, and the augmentation gives
`F = (s+t+1)A − s(ax₀⁻²U)`. No number of the paper changed: `(3,7)` at `s = 4` and `(4,13)` at `s = 9`
were already there, and the new cases are `(5,21)`, `(6,31)`, `(8,57)`, `(9,73)`, `(10,91)`.

R3 (the semiprimitive reading), R4 (the three-line planar-size proof) and R7 (the even-`s` form into
Theorem 2.4) were left open at this decision; all three were applied on the author's instruction of
2026-12-08 (§10).

## 10. Round 8 — R3, R4 and R7 applied (8 December 2026, v1.19.4)

The author's instruction (task #31, DM message 16029190, 2026-12-08T00:57Z, "Can you fix all of these to
your suggestion") applies the three findings left open at v1.19.3.

| item | change |
|---|---|
| R3 | §12's list of new claims is now the norm interpretation, the conic description, Theorem 2.5, Theorem 2.8 and the applications, and the paragraph says so in one sentence; the even-`s` reading is described as Theorem 2.4's second clause, not as a separate construction. §1.3, Remark 6.1(4) and §12 name the index-3 sets as the classical semiprimitive case (Baumert–McEliece [BM72]; Schmidt–White [SW02]); only the exhaustive count for `s = 4` is claimed there |
| R4 | §7's planar-size claim now carries its proof — the flag count `x + y = s⁴ + s² + 1`, `mx + ny = k(s² + 1)`; the point-pair count `C(m,2)x + C(n,2)y = C(k,2)`; the quadratic `k² − (1 + (m+n−1)(s²+1))k + mn(s⁴+s²+1) = 0` — and for the Tallini Scafati values `m = (s−1)²/2`, `n = (s²+1)/2` its roots `m(s²+s+1)` and `n(s²−s+1)`. [Bal26] no longer carries the claim |
| R7 | Theorem 2.4 states the even-`s` case (`B·B = B + 2E`, `ν(ℓ)` the line `aB` counted once and `a(A∖(B∪E))` twice, `E` the products of distinct points of `B`, `s(s+1)/2` of them); the proof of Theorem 2.4 points to Remark 4.4, where the derivation is; the abstract, §1.2 and §12 agree with the theorem |
| references | [BM72] L. D. Baumert, R. J. McEliece, *Weights of irreducible cyclic codes*, added; 21 references |

No theorem or lemma was renumbered. Theorem 2.4 gained a clause, §7 three lines of proof, and Remark
6.1(4), §1.3 and §12 the semiprimitive attribution. The paper is 21 pages (was 20). The Lean tree is
untouched at `ed6783d`; its Theorem 2.4 statement stays odd-`s`, which §11's layer-12 bullet and §10's
coverage paragraph record as the tree's scope, not the paper's.

The R4 quadratic was checked symbolically before it was written into the paper: with `m + n − 1 = s² − s`
the two claimed roots have product `mn(s⁴+s²+1)` and sum `1 + (m+n−1)(s²+1)`, which are the constant and
linear coefficients (sympy, `expand((k − m(s²+s+1))(k − n(s²−s+1)))` equals the quadratic). At `s = 9`
the roots are 2912 and 2993, the sizes §8 uses.

## 11. Round 9 — a blind read of the changed text (8 December 2026, v1.19.6)

Every review above predates v1.19.2 (Proposition 2.12) and v1.19.4 (R3, R4, R7), so the text as it now
stands had not been read blind. On the author's instruction of 2026-12-08 (DM message 16053156, "Yes run
it") two reads were commissioned, one per model family, each with the full `PAPER.md`, the PDF and a
unified diff of `paper/PAPER.md` from v1.19.0 to v1.19.5, told to review only the changed material and to
verify every count themselves. Neither saw any earlier review. Reports: Gemini Neon (one MAJOR, four
MINOR) and GPT-6.2 (nine MINOR, one NIT); the first GPT attempt handed back without its table and was
sent back for it.

That both found the same MAJOR independently is the round's main result:

| id | source | location | sev | finding | disposition |
|---|---|---|---|---|---|
| D1 | Neon; GPT | Theorem 2.4, sentence 1 | MAJOR | `B` is introduced as "a line", but the even-`s` clause `B·B = B + 2E` holds only for the trace-zero line; for `B' = cB`, `B'·B' = c²(B·B) = cB' + 2c²E`. Neon exhibited it at `s = 2` in `F_{2^6}` (`B' = 1 + B`, `B'^[2] ≠ B'`). The identity `ν(ℓ) = a(2PG − B·B)` itself is true for any `B` with `a` absorbing the shift | **APPLIED.** Theorem 2.4, and the two §1 sentences that introduce `B`, define `B = {y ∈ A : Tr_{K/F}(y) = 0}`; the abstract says "the trace-zero line `B`" |
| D2 | Neon; GPT | §1 Results; abstract; §13; Remark 6.1(4) | MINOR | "The cosets … the Baer subplanes of `PG(2,s)`" calls a subset of `A` a two-intersection set of `PG(2,s²)`; and "the Baer subplanes" reads as all of them — 360 at `s = 4` — where only the `t²−t+1` Singer cosets are proved | **APPLIED.** All four places now speak of the preimages under `ν` of the cosets (the Baer subplanes of the Singer model) |
| D3 | GPT | §6, proof of Proposition 2.12, first sentence | MINOR | The proof does not say why the image of `F_{t³}*` is a projective subplane of `PG(2,t²)` | **APPLIED.** `F_{t³}` and `F_{t²}` meet in `F_t`, so `F_{t³}` embeds in the compositum `F_{t⁶}` over `F_t`, and its units give `(t³−1)/(t−1) = t²+t+1` classes |
| D4 | Neon; GPT | §6, proof of Proposition 2.12, `λA` | NIT | "a multiple `λA` of the augmentation" names the group-sum element as the augmentation | **APPLIED.** "a rational multiple `λA` of the group-sum element `A = Σ[x]`" |
| D5 | GPT | §7, planar-size proof | NIT | "counting the flags gives `x+y = s⁴+s²+1`" — that count is the lines; the flags give `mx+ny = k(s²+1)` | **APPLIED.** "counting lines gives … counting the flags gives …" |
| D6 | GPT | §9, the Baer check | MINOR | "with all `s²+s+1` lines" — `PG(2,s²)` has `s⁴+s²+1`; the program uses one representative per orbit | **APPLIED.** "a representative of each of the `s²+s+1` orbits of lines (each orbit has `s²−s+1` lines and the set is `H`-invariant, so this covers every line)" |
| D7 | Neon | §13, paragraph 1 | MINOR | "The Baer family is not the only further kind" is followed by an example that is a member of the Baer family (`t = 3`) | **APPLIED.** The sentence is deleted; "For `s = 9` the Baer family is the family of index 7" |
| D8 | Neon; GPT | §12 recap; §1 *What is not claimed* | MINOR | The recap "novelty claimed is thus Theorem 2.5 and 2.8 and the applications" omits the norm interpretation and the square locus claimed in the preceding sentence; §1 claims "its reading in characteristic two" while §12 says it is not a separate construction | **APPLIED.** The recap lists the norm interpretation, Theorem 2.5, Theorem 2.8 and the applications; §1 adds "(the second clause of Theorem 2.4, not a separate construction)"; "what is new there is the exhaustive count for `s = 4`" becomes "only the exhaustive count" |
| D9 | GPT | Abstract, congruence sentence | MINOR | "congruent to its size" — antecedent `K` rather than `S` | **APPLIED.** "to the size of its image" |
| D10 | GPT | §10, even-`q` synopsis | MINOR | `χ(c²+c+e)` is not constant on the two cosets of `I = {c²+c}`; what is opposite is the pair of sums | **APPLIED.** `T(e) = 2Σ_{z∈I+e}χ(z)` and `T(0)+T(u) = 0` for `u ∉ I` |
| D11 | Neon; GPT | §11, Layers 4/5/9 counts | MINOR | 146 declarations, 139 propositional hypotheses, 152 probes with hypotheses are adjacent and unexplained | **APPLIED.** Layer 9 now says the 139/72 split is a different partition of the same 211, taken by its own harness step |
| D12 | GPT | §15, final sentence | MINOR | Theorem 2.5 is listed among the results with "no Lean counterpart", contradicting §10 and §11 on its partial tree | **APPLIED.** Theorem 2.5 is separated as formalised in part (group-ring layer, `p`-adic step, Dedekind step; not `O_K = Z[ζ_N]`) |
| D13 | Neon | §11, "on jack" | NIT | an unexplained hostname | **NOT APPLIED.** Host nicknames are this series' convention (the paper uses them throughout the battery section) |
| D14 | GPT | §1, Gauss periods | MINOR | the periods are affine transforms of the normalised multiplicities | **NO CHANGE.** The sentence defines the period as `s²ν(ℓ₁)(a) − M`, which is exactly that affine transform |

**What the two reads verified independently.** Neon: the Proposition 2.12 proof step by step, including
`k(t+1)+(t²−t+1−k)=t²+1 ⟹ k=1`, `ψ(B)=tψ(x₀)`, `ψ(F)=ψ(−s(ax₀⁻²U))`, and the augmentation `λ=s+t+1`;
the types `(3,7)`, `(4,13)`, `(5,21)`, `(6,31)`, `(8,57)`, `(9,73)`, `(10,91)` and the point counts of
`(t²+t+1)(s²−s+1)` for `s ∈ {4,9,16,25,49,64,81}` in Python; the even-`s` clause and `B^[2] = B` by
enumerating `F_64`; the §7 quadratic symbolically and at `s ∈ {3,5,7,9}`; the §13 `Z_7` projection
`(4,13,…,13)`; the layer-5 arithmetic `129+57+25 = 211`. GPT: the same proposition (seven types, the
`s=9` lift of 949 points and the Griesmer sum `936+12+1`), the plane-section equations and roots
including the complemented parameters, the `s=4` exhaustion of all `2²¹` subsets (21 lines, three cosets,
their complements), the index-3 values at `s=4,7,13,16,25,64`, and `−(sB−A)² = s²ν(ℓ₁) − (s²−s+1)A`.

**What they could not check** (stated by both): the deposit's Lean tree and logs, the 314 lift
infeasibilities, and the literature attributions. Neither found a false theorem, and the two verdicts
were "minor revision".

## 12. Round 10 — the residual rows of the round-9 read (8 December 2026, after v1.19.6)

A row-by-row re-check of round 9 against the shipped v1.19.6 text found four places the disposition
record had claimed closed but the text did not show. §11's D2 says all four places speak of the preimages
of the cosets: the abstract, §1 Results and §13 do, but the first sentence of Remark 6.1(4) still said
"the Baer subplanes of Proposition 2.12 are further sets". §11's D8 kept the words "only the exhaustive
count" in §1 while §12's recap of new claims omits that count, which is the mismatch Neon's row 3 named.
§11's D11 reconciled Layer 5's 139 with Layer 9's 152 but not Layer 4's 146. And §1 uses `A` before §2
defines it, the second half of Neon's Baer row.

| id | source | location | finding | disposition |
|---|---|---|---|---|
| E1 | Neon, row 2 (second location) | Remark 6.1(4), first sentence | the objects are named as "the Baer subplanes", not their preimages | **APPLIED.** "the preimages `ν⁻¹(aU)` of the Baer subplanes of Proposition 2.12 are further sets" |
| E2 | Neon, row 3; GPT-6.2, row 8 | §1 *What is not claimed* | claims "what is new there is only the exhaustive count for `s = 4`" while §12's recap omits the count, and the count's priority is not established by the enumeration | **APPLIED by deletion.** The clause is gone, so no priority is claimed for the enumeration anywhere; the alternative of restoring the claim in §12 is the author's call |
| E3 | Neon, row 5; GPT-6.2, row 11 | §11, Layer 4 | the 146 declarations are adjacent to Layer 5's 139 and Layer 9's 152 with no base given | **APPLIED.** "the 146 of the 267 declarations that carry hypotheses", and the Layer 9 parenthetical now adds that the 146 counts declarations rather than theorems |
| E4 | Neon, row 2 (sub-point) | §1 Results | `A` is used before §2 defines it | **APPLIED.** "where `A = F_{s³}*/F_s*` is the Singer group" at the first use |

Rebuilt at the same time: 21 pages, no missing character, no overfull box, format gate 0 fails. The
lesson recorded here: a disposition row is evidence of the editor's intent, not of the text; the round-9
rows were checked against the fix list, and three of them against the text only now.
