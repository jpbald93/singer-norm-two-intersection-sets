# Norms of lines and two-intersection sets invariant under the Singer subgroup of order q − √q + 1

Josh Bald, independent researcher, Ontario, Canada — 6 December 2026.

This repository is the deposit of one run of the paper pipeline on the second version (v2, 5 December
2026) of the paper. It contains the paper in the house format, every record the run produced, the
reviewers' raw reports, the literature search's raw responses, and the author's supplementary archive
unmodified.

## Layout

| path | what it is |
|---|---|
| `paper/PAPER.md` | the working source of the paper (markdown, the artifact of record for the text) |
| `paper/paper.tex` | the typeset source, generated from `PAPER.md` by `paper/build_singer.py` |
| `paper/Norms of Lines and Singer-Invariant Two-Intersection Sets.pdf` | the paper, 21 pages, 14 numbered sections plus the unnumbered Acknowledgements |
| `paper/build_singer.py` | PAPER.md → paper.tex (pandoc + post-processing + thebibliography) |
| `paper/check_paper_format.py` | the format gate; its last run is `FORMAT_CHECK.log` |
| `GATE.md` | the frozen claim sheet (22 rows), their verdicts and locators, and the decision `REFRAME` |
| `SCOUT.md` | the search: nine source classes, the query log with hit counts, the competitor reads, the gaps |
| `REVIEW_TRIAGE.md` | the reviewers' findings over nine rounds, one row each, every row dispositioned |
| `LAYER10_BRIDGES.md` | layer 10: the paper's definitions against the Lean objects, 14 rows |
| `LAYER11_ANCHORS.md` | layer 11: the names the paper cites, the numbers it prints, and what the pin says |
| `LAYER13_COMPARISON.md` | layer 13: a blind re-statement of the eleven results by a writer with the prose alone, and the comparison |
| `LEAN_BATTERY.md`, `verification/battery/` | the battery: layers 1–10 run at the pin on jack, with the harness report, the ablation/inventory run and the linter's output; the two UNUSED hypotheses and the three timeout mutants are named in it. `SAT_REPORT.md`, `SAT_TABLE.md`, `SAT_RESULTS.jsonl` and `FIELDS_AT_PIN.log` are layer 5's witness half: 129 of the 211 theorems certify that their hypotheses are inhabited, 82 do not; 85 of the original 110 were blocked by one missing Mathlib instance, and 28 of those are closed by `verification/galois/` |
| `LAYER14_RESTATEMENT_AUDIT.md` | layer 14: every declaration at the pin against the sentence it is attached to |
| `LAYER15_CLAIMS.md` | layer 15: eighteen claims against the cited sources, with the evidence level of each |
| `NOVELTY_FULLTEXT.md` | the full-text pass on the two blind spots (the identity; the 2017–2026 `(m,n)` literature) |
| `lean/` | the Lean 4 tree: the setup of §2, Lemmas 1.5, 1.6 and 1.7 for `m = 2` at every `q` (model, the odd-`q` counts and relation, and the even-`q` case via the absolute trace), the trace-zero counts with the line `ℓ₁` (`Trace.lean`), the Fourier inversion and its instantiation at `A` (`Fourier.lean`, `Instantiation.lean`), the coefficient side (`Coefficients.lean`), the Gauss sums and their assembly (`GaussIdentity.lean`), Theorem 1.1 for every line (`Transport*.lean`), and, for Theorem 1.3, the group-ring layer (`Congruence.lean`), the `p`-adic step (`Padic.lean`), the valuation (`ValuationZN.lean`), the Dedekind step (`DedekindStep.lean`) and the divisibility of Lemma 1.4 (`Lemma14.lean`); not proved: the cyclotomic identification `𝓞 K = ℤ[ζ_N]` for general `N`, the second sentence of Lemma 1.4, the instantiation of the plane at `PG(2,q)`, and Lemma 1.7 for `m > 2`; `lean/COVERAGE.md` is the statement sheet (it uses the draft numbers; the paper prints the same statements as Theorem 2.4, Theorem 2.5 and Lemmas 2.1, 2.2, 2.3, 2.6; Proposition 2.12 has no counterpart in the tree) |
| `reviews/PACKET.md` | the packet each reviewer received: context, ten per-part checklists, the paper text |
| `reviews/raw_*.md` | the reviewers' reports, verbatim |
| `scout/raw/` | the raw API responses, one file per query |
| `VERIFICATION.md` | what was run, what was re-run for this deposit, and what was not |
| `verification/baer/` | the check of Proposition 2.12: the Baer family for `s = 4, 9, 16, 25, 49, 64, 81`, and a brute-force re-check at `s = 4` and `s = 9` |
| `verification/galois/` | layer 5's `Fintype` addendum: `GALOIS_WITNESS.lean`, 28 compiled witnesses on `GaloisField p n`, with `GALOIS_WITNESS.md`; and `mutants/`, three hand-written mutants of `lemma14_divisibility`, all killed |
| `CHANGE_LOG.md` | what v2 changed (the author's list), and what this run changed in the house format |
| `PIN.md` | the pins: archive hash, toolchain, file hashes of the paper build |
| `RECEIPT.txt` | sha256 of the files this run produced, as a receipt |
| `FORMAT_CHECK.log` | the format gate's last run, 0 fails |
| `liftlogs/` | the re-run of the 314 HiGHS lift problems, four batches, and the unital control |
| `supplement/` | the author's supplementary archive, unmodified (63 files, `SHA256SUMS` verifies) |
| `LICENSE-paper.md` | CC BY 4.0 (paper and records) |
| `LICENSE-code.md` | Apache 2.0 (code) |
| `Paper-Singer-deposit.zip` | this deposit, self-verifying: unpack it and run `sha256sum -c SHA256SUMS` |

## Build and check

```
cd paper
python3 build_singer.py          # PAPER.md -> paper.tex
xelatex paper.tex && xelatex paper.tex
python3 check_paper_format.py    # the format gate; exits 1 on any FAIL
```

`build_singer.py` needs pandoc 3 and xelatex with Latin Modern and DejaVu Sans Mono.

## Deposit

`Paper-Singer-deposit.zip` sits at the root of the repository, in the same commit as the tag, and is
also a release asset. It contains every file listed above except itself, and `SHA256SUMS` inside lists
all of them; `sha256sum -c SHA256SUMS` from the archive's own unpack verifies the lot.

## Status

The theorems are proved by hand; the computer is used for enumeration and infeasibility searches, and a
partial Lean tree (under `lean/`) checks part of the arithmetic. (The records use the author's draft
numbering: Theorem 1.1 is Theorem 2.4 of the printed paper, Theorem 1.3 is 2.5, and Lemmas 1.4, 1.5, 1.6,
1.7 are Lemmas 2.6, 2.1, 2.2, 2.3.) Section 10 of the paper states exactly
what the tree proves — Lemma 1.5 in full, Lemma 1.6 in the representative form, Lemma 1.7 for `m = 2`
at every `q` (for odd `q` both fibre counts and the relation itself, for `q = 2^n` the
absolute-trace route and the same relation), the trace-zero counts with the `s^2 + 1`
points of the line, the Fourier inversion and its instantiation at `A`, Theorem 1.1 for every line
(`TransportLine.lean` and `TransportGeneral.lean`), and, for Theorem 1.3, the group-ring layer of its
proof and its final congruence step (`Congruence.lean`), the `p`-adic step at a prime (`Padic.lean`: `padic_step`, `ceil_half_le`, and `p ∤ N`), the valuation
itself (`ValuationZN.lean`: `heightOneVal` at a height-one prime of a Dedekind domain, and
`separable_cyclotomic_zmod`, `Φ_N` separable mod `p` when `p ∤ N`), and Dedekind's factorisation step
itself (`DedekindStep.lean`: `ramificationIdx_eq_one_of_separable_minpoly` from Kummer–Dedekind, and
`heightOneVal_eq_one_of_adjoin_eq_top`, `v_𝔭(p) = 1` at every prime over `p`), and the divisibility of
Lemma 1.4 (`Lemma14.lean`: `n-m ∣ q` in any plane of order `q`) — and that the cyclotomic identification
`𝓞 K = ℤ[ζ_N]` for general `N`, the second sentence of Lemma 1.4, and the instantiation of the plane at
`PG(2,q)`, are not formalised. The paper claims no formal
verification and no peer review; the three-model reading it reports is an automated pre-review.
Publishing (Zenodo, a DOI, a journal) is the author's step.

## The author's decisions

These are his, recorded from his DM message of 2026-12-06T19:00Z (`I accept your suggestions`, id
15553597); that message is the only record of his assent relied on here.

1. **The reframing** — accepted as it stands: the identity in group-ring form and the conic reading are
   attributed to [FMX16, §4.1], and the paper claims the norm interpretation, the conic `B^[2]` with its
   external points counted twice, the even-`s` form and the consequences.
2. **The repository name** — `singer-norm-two-intersection-sets`.
3. **The licence pair** — the house pair: `LICENSE-paper.md` CC BY 4.0 (paper and records),
   `LICENSE-code.md` Apache 2.0 (code).
4. **The push** — made: the deposit is public at
   https://github.com/jpbald93/singer-norm-two-intersection-sets, with
   `Paper-Singer-deposit.zip` at the repository root in the same commit as the tag, and verified from a
   fresh public clone (see `VERIFICATION.md` §9).

**The hand check — confirmed.** In his DM message of 2026-12-06T19:58Z (id 15561382) he states that he has
checked the numbered statements by hand, and the paper's Acknowledgements carry that at exactly that
strength: he did not run the verification layers, did not write or check the Lean development, and it is
not a peer review.
