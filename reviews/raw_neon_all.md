# Gemini Neon — reports on P1–P10


<!-- comet_message_id=15352302 -->
First I'll read the attached review packet for the Singer-norm paper, then check parts P1–P10 one by one; next I'll post the findings tables and verdicts here.

<!-- comet_message_id=15352859 -->
## P1

| # | location | severity (BLOCKER/MAJOR/MINOR/NIT) | what is wrong | why | fix |
|---|---|---|---|---|---|
| — | — | — | No errors found. | Every claim in the abstract matches the corresponding theorem, corollary, proposition, or remark in the body (noting that $a(B\cdot B)=(cB)\cdot(cB)$ for $c^2=a$ since $|A|=s^2+s+1$ is odd). | None. |

VERDICT: The abstract accurately reflects the results established in the paper, with no overclaims or unsupported statements.

## P2

| # | location | severity (BLOCKER/MAJOR/MINOR/NIT) | what is wrong | why | fix |
|---|---|---|---|---|---|
| — | — | — | No errors found. | All theorem statements, parameter counts ($p\in\{3,7,13,67,79\}$ with $p^2-p+1$ prime), and attributions are consistent with the proofs in Sections 2–6. | None. |

VERDICT: Section 1 (Introduction) is mathematically sound and accurately previews the paper's results.

## P3

| # | location | severity (BLOCKER/MAJOR/MINOR/NIT) | what is wrong | why | fix |
|---|---|---|---|---|---|
| — | — | — | No internal errors found (literature completeness not independently verifiable offline). | All attributions and comparisons to prior work are internally consistent and appropriately hedged ("we found no classification"); verifying that none of [Sch02, SW02, CD01, HP01, MWX19, CEK01, BBW91] already contains a result claimed as new requires checking those papers directly. | None. |

VERDICT: Related work is internally consistent and appropriately hedged, subject to direct verification of the cited literature.

## P4

| # | location | severity (BLOCKER/MAJOR/MINOR/NIT) | what is wrong | why | fix |
|---|---|---|---|---|---|
| 1 | Lemma 2.1, proof, line 1 | NIT | Writes "For $y\in\mathbb L$ ... $\N(y)=y^s y\in\F^*$". | For $y=0\in\mathbb L$, $\N(0)=0\notin\F^*$. | Change "For $y\in\mathbb L$" to "For $y\in\mathbb L^*$". |

VERDICT: Section 2 is sound apart from a one-character domain slip ($y\in\mathbb L$ vs $y\in\mathbb L^*$) in the proof of Lemma 2.1.

## P5

| # | location | severity (BLOCKER/MAJOR/MINOR/NIT) | what is wrong | why | fix |
|---|---|---|---|---|---|
| — | — | — | No errors found. | The character computation, Davenport–Hasse application, Fourier inversion, injectivity of $\mu:\mathrm{Sym}^2 W\to\mathbb K$, conic/tangent bijection, and even-$s$ analysis in Remark 3.1(4) are all valid; the exact lemma numbering in [Mom17] (Remark 3.1(2)) and numerical checks (Remark 3.1(3)) were not independently verified. | None. |

VERDICT: Section 3's proof of Theorem 1.1 and the accompanying remarks are mathematically valid.

<!-- comet_message_id=15352903 -->
## P6

| # | location | severity (BLOCKER/MAJOR/MINOR/NIT) | what is wrong | why | fix |
|---|---|---|---|---|---|
| 1 | Section 4, Proof of Theorem 1.3, final sentence | MINOR | Justifies $T(a)\equiv\|S\|\pmod{p^f}$ from $N\,T(a)\equiv\|S\|(s+1)\pmod{p^f}$ by writing "As $N\equiv s+1\equiv 1\pmod p$". | A congruence modulo $p$ does not imply $N\equiv s+1\pmod{p^f}$ when $f>1$; what is actually needed is $N-(s+1)=s^2=p^{2e}\equiv 0\pmod{p^f}$ (which holds because $p^j\mid s^2=p^{2e}$ by Lemma 4.1, so $f=\lceil j/2\rceil\le e<2e$) together with $p\nmid N$. | Replace the final sentence with: "By Lemma~\ref{lem:nm}, $j\le 2e$, so $f\le e$; hence $N=s^2+s+1\equiv s+1\pmod{p^f}$ and $p\nmid N$, giving $T(a)\equiv\|S\|\pmod{p^f}$." |

VERDICT: Section 4 (first half) is valid except for an imprecise modulo-$p$ justification in the final step of Theorem 1.3's proof, which is easily repaired.

## P7

| # | location | severity (BLOCKER/MAJOR/MINOR/NIT) | what is wrong | why | fix |
|---|---|---|---|---|---|
| — | — | — | No errors found. | Lemma 4.2, the proof of Theorem 1.2 (including the direct Hermitian-form verification), and all counts/identities in Remark 4.3 (14, 26, 62; dimension 15; $s=9$ line counts 20, 66, 5; $s=4$ and $s=16$ orbit parameters and congruences) check out; the exhaustive computer searches in Remark 4.3(2),(4) were not re-run. | None. |

VERDICT: Section 4 (second half) is mathematically valid and internally consistent.

## P8

| # | location | severity (BLOCKER/MAJOR/MINOR/NIT) | what is wrong | why | fix |
|---|---|---|---|---|---|
| — | — | — | No errors found. | The plane-section reduction, lifting of $g$ to $M$ with $M^r=I$, Sylow $r$-subgroup conjugacy in $\mathrm{PGL}(3,q)$, complementation type $((p^2+1)/2,(p+1)^2/2)$, final inequalities for $p\ge 3$, and the list of primes $p\le 100$ with $p^2-p+1$ prime ($2,3,7,13,67,79$) are all correct. | None. |

VERDICT: Section 5 and the proof of Corollary 1.4 are mathematically valid.

## P9

| # | location | severity (BLOCKER/MAJOR/MINOR/NIT) | what is wrong | why | fix |
|---|---|---|---|---|---|
| 1 | Section 6, Proof of Proposition 1.5, final sentence | MINOR | Writes "$73\nmid 2$" when applying the Corollary 1.4 argument to $\mathrm{PG}(3,81)$. | For $q=81=3^4$, $\|\mathrm{Aut}(\F_{81})\|=4$, not $2$; the condition needed for $g\in\mathrm{PGL}(4,81)$ is $73\nmid 4$ (which still holds). | Change "$73\nmid 2$" to "$73\nmid 4=\|\mathrm{Aut}(\F_{81})\|$". |

*Note on limits of check:* The algebraic parts (Lemma 6.1, size counts $2912/2993$, $|X|=50$, symmetry breaking) are verified; the computational claims (6 free coordinates, 12090 vectors in 314 orbits, and infeasibility of all 314 lifts in CP-SAT and HiGHS) were not independently executed in this review, and as the paper notes, no independent infeasibility certificate is produced.

VERDICT: Section 6 is algebraically sound apart from writing $73\nmid 2$ instead of $73\nmid 4$ in the final sentence, with the computer-search steps unverified here.

## P10

| # | location | severity (BLOCKER/MAJOR/MINOR/NIT) | what is wrong | why | fix |
|---|---|---|---|---|---|
| 1 | Bibliography, `[CD01]` | NIT | Page numbers are omitted from the journal citation. | Other journal entries include page ranges; omitting pages makes the citation incomplete. | Add the page range for Coykendall–Dover (2001) in *European J. Combin.* 22. |
| 2 | Bibliography, `[Ih24]` | NIT | Year is omitted from the arXiv entry. | Other arXiv entries (`[Mom17]`, `[MWX19]`) include the year in parentheses. | Add `(2024)` after `arXiv:2411.16288`. |
| 3 | Bibliography, `[MWX19]` | NIT | Citation key is `MWX19` while the listed arXiv date is `(2018)`. | Key/year mismatch can confuse readers unless the 2019 publication venue is cited or the key is aligned. | Either cite the 2019 published version or align the key with `(2018)`. |

*Note on limits of check:* Section 7's open questions, Data and code, and Acknowledgement contain no overclaims and no claims of formal verification or peer review; external bibliographic metadata (DOIs, exact page numbers) was not verified against online databases.

VERDICT: Section 7 is accurate and appropriately scoped; the bibliography has only minor formatting/completeness nits.

<!-- comet_message_id=15352966 -->
Blind pre-review of all ten parts (P1–P10) of *"Norms of lines and two-intersection sets invariant under the Singer subgroup of order $q - \sqrt{q} + 1$"* (v2, 5 December 2026) is complete. All ten findings tables and `VERDICT` lines are posted above.

**Overall result:** 0 BLOCKER, 0 MAJOR, 2 MINOR, 4 NIT. No false statements, broken proofs, or overclaims (and no claims of formal verification or peer review) were found.

**Summary of findings:**
- **P1 (Abstract), P2 (Introduction), P3 (Related work), P5 (Section 3), P7 (Section 4, second half), P8 (Section 5):** No errors found; all algebraic proofs, counts, and parameter checks hold.
- **P4 (Section 2, Lemma 2.1):** 1 NIT — writes "For $y\in\mathbb L$ ... $\N(y)=y^s y\in\F^*$" where $y=0$ must be excluded ($y\in\mathbb L^*$).
- **P6 (Section 4, Proof of Theorem 1.3):** 1 MINOR — the final step justifies $T(a)\equiv |S|\pmod{p^f}$ from $N\,T(a)\equiv |S|(s+1)\pmod{p^f}$ using only "$N\equiv s+1\equiv 1\pmod p$"; the valid justification is $j\le 2e$ (by Lemma 4.1) $\implies f\le e < 2e$, so $N=s^2+s+1\equiv s+1\pmod{p^f}$ with $p\nmid N$.
- **P9 (Section 6, Proof of Proposition 1.5):** 1 MINOR — the final $\PG(3,81)$ sentence writes "$73\nmid 2$" instead of "$73\nmid 4=|\mathrm{Aut}(\F_{81})|$" (still true, so the conclusion stands).
- **P10 (Section 7 & Bibliography):** 3 NITs — missing page range in `[CD01]`, missing year `(2024)` in `[Ih24]`, and key/year mismatch in `[MWX19]` (`arXiv:1809.03007 (2018)`).

**Limits of check:** Computational results (exhaustive searches for $p\le 5$, $s=4,16$, and the $s=9$ projection/CP-SAT/HiGHS lifts) and external bibliographic/literature details were not independently executed or verified against external databases.