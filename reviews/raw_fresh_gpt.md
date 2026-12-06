# GPT-6.2 (fresh read, round 2) — reports R1–R5


<!-- 15357481 -->
**R1 — Abstract, introduction, and statements**

| # | Location | Severity | What is wrong | Why | Fix |
|---|---|---|---|---|---|
| 1 | Lines 32, 39: novelty of the norm identity and conic description | MAJOR | The distinction “we claim the identity and geometry, not the values” gives too little credit to [FMX16]. | [FMX16, §4.1](https://arxiv.org/pdf/1409.8350) already gives the signed Singer-line square and identifies its coefficients by passant/tangent/secant to the inverse-line conic. With the standard period-to-line-count formula `η=s²ν−(s²−s+1)`, the published group-ring equation gives `ν=2A−B²` directly. The point description is the dual form of the prior line partition. | Attribute the equivalent identity and geometric partition. Present the norm interpretation and direct product/tangent proof as the reformulation used here, rather than a new identity. |
| 2 | Line 39: index-3 types | MAJOR | The types `(3,7)`, `(10,14)`, and `(75,91)` are advertised as new despite attribution of the orbits to [CD01] and Brouwer. | [CD01’s published abstract](https://www.sciencedirect.com/science/article/pii/S0195669800904712) says it completely determines when Brouwer’s square-order construction has three values. In fact, the index-3 incidence equations already force the sorted triples `(3,7,7)` at order 16 and `(75,91,91)` at order 256. I could not confirm whether the full text prints these instances. | Drop the priority claim for the types; distinguish the exhaustive `s=4` classification from calculating parameters of known examples. Add Brouwer’s actual citation. |
| 3 | Lines 15, 36, 39: status of the `s=9` exclusion | MAJOR | “The theorems are proved by hand” and “the computer enters only in [Computations]” give an inaccurate account of the exclusion’s dependence on software. | The lift is the decisive step of the proof in R4. No independently checkable infeasibility certificates are supplied. | Say that the norm identity, congruence, and prime-case classification have hand proofs, while the order-73 exclusion rests on the stated solver runs. Clarify in the abstract that the independent unital proof here is for prime `s`. |

VERDICT: REVISE — correct the priority claims and distinguish the hand proofs from the solver-dependent exclusion. No peer-review claim found in R1.

<!-- 15357827 -->
**R2 — Norm map, image of a line, and congruence**

| # | Location | Severity | What is wrong | Why | Fix |
|---|---|---|---|---|---|
| 1 | Remark `rem:norm`(2), line 152 | MAJOR | “Theorem … identifies the three classes” understates how much of the identification is already in [FMX16, §4.1]. The precise relation between periods and multiplicities is also left implicit. | The prior signed square gives the full indexed period vector, not just its distinct values. In this normalization a cyclotomic class has `M` projective points, `ν(ℓ₁)(a)` of trace zero, so its period is `s²ν(ℓ₁)(a)−M`. The prior coefficient interpretation uses the passant/tangent/secant classes of the inverse-line conic. | Give the coefficient formula, credit the earlier indexed partition and explain the dual point description in this paper. Cite [Mom17, Lemma 3.2] as the general arc-to-period formula, with its plane-order variable specialized to `s²`. |
| 2 | Remark `rem:norm`(4), line 160 | MINOR | “The image of a line is the line `B` counted once” is only true as written for `ℓ₁`, not for every line. | `ν(cℓ₁)=ν(c)ν(ℓ₁)` and `ν(c)` ranges over the entire quotient Singer group. | Say “the image of `ℓ₁`” here, or state that for a general line both `B` and the twice-counted set are translated. |

The norm map, Singer and lifting formulas, geometric argument, and congruence proof check out. The numerical checks in the remark are described as finite tests, not as formal verification.

VERDICT: REVISE — fix the attribution and the even-characteristic translate; no error found in the core proofs.

<!-- 15358060 -->
**R3 — Prime classification and the three-dimensional application**

| # | Location | Severity | What is wrong | Why | Fix |
|---|---|---|---|---|---|
| 1 | Remark `rem:comp`(2), line 214 | BLOCKER | “We verified Theorem … by exhaustive computation” describes the theorem as machine-verified, then gives only three finite cases. | The searches compare enumerations at `p=2,3,5` with a theorem about every prime. They are not verification of the theorem. This is a wording blocker, not an allegation that a proof assistant was used. | “As numerical checks, we enumerated the orbit unions at `p=2,3,5`; the resulting lists agree with the theorem at those primes.” Specify that the dimension-15 system uses the line intersections of `K` in the larger plane. |

The constant-residue lemma, classification, Hermitian form construction, and collineation exclusion check out. In the constant-residue lemma, the divisibility `p²+p+1` divides `|S|` is valid by reducing the incidence equality modulo `p²+p+1` and using coprimality. The prime-order list through 100 is correct. R1 and R5 address the novelty of the index-3 parameters.

VERDICT: BLOCKER — narrow the machine-verification sentence to finite checks. No error found in the proofs in this part.

<!-- 15358277 -->
**R4 — The order-73 exclusion at `s=9`**

| # | Location | Severity | What is wrong | Why | Fix |
|---|---|---|---|---|
| 1 | Projection, line 254 | MAJOR | The text attributes `12090` vectors in `314` orbits to solving the stated congruences. The integer bounds on the projected convolution must also be imposed. | Starting with the order-3 Singer line `{0,1,3,9}` in `ℤ₁₃` and applying the trace-norm projection twice gives the projected coefficient vector `(1,6,4,6,9,4,4,8,8,6,9,8,9)` in compatible coordinates. I obtain **43,173 vectors in 1,113 orbits** using only the congruences, coordinate bounds and total 41. Applying `224 ≤ projected convolution ≤ 287` for every translate gives **12,090 in 314**, as reported. For example, `(5,4,5,5,2,7,3,0,0,0,0,3,7)` passes the congruences but yields projected sums 215 and 296. | State explicitly that after modular elimination every candidate is tested against the full set `{224,233,…,287}` for every translate. Say which constraints the meet-in-the-middle enumeration imposes as well. |
| 2 | Lift models, lines 256–262 | MINOR | Several sentences state infeasibility as a fact before the section discloses that only solver statuses are available. | Agreement across formulations and solvers is useful evidence, and the final sentence correctly discloses the certificate gap. It is not an independently checkable infeasibility proof. | Say that CP-SAT and HiGHS *reported* infeasibility for all 314 models, and label the result computer-assisted and solver-dependent where it is stated. |

The dual-set identity and orbit symmetry are sound. The augmentation gives `|X|=(41·82−32·91)/9=50`, so the congruence allows `{2,5,8}` for both sets in the stated orientations. I reproduced the projection counts, not the lifts.

VERDICT: REVISE — document the indispensable projection filter; the reported counts survive it. The exclusion remains solver-dependent.

<!-- 15358372 -->
**R5 — Computations, verification, prior art, limits, and data**

| # | Location | Severity | What is wrong | Why | Fix |
|---|---|---|---|---|---|
| 1 | “Verification,” lines 286–293; acknowledgements, line 309 | BLOCKER | The heading and claims that computations were “re-run … rather than trusted” and agree “on every number reported here” imply broader machine verification than was performed. The acknowledgements also say the theorems are proved by hand without carving out the solver-dependent exclusion. | The same paragraph limits its HiGHS claim to completed runs; CP-SAT was not re-run, and no lift certificates are supplied. Conversely, the claim “no part of this verification can be checked without trusting a solver” is too broad: the identity checks and the projected counts do not require a solver. | Use “Computational checks and their limits.” Say what was re-run, how many lifts completed in that run, and what the solvers reported; distinguish finite numerical checks from proof verification. Limit the solver-trust disclaimer to the lifts. |
| 2 | “Review,” line 289 | MINOR | “Automated pre-review” and the assurance that every rejected finding carries “the correct computation” can give readers more confidence than the process warrants. | The paragraph explicitly says these were language-model passes, **not peer review**. I found no affirmative claim of human peer review; the categorical guarantee about dispositions is not established by that process. | Use “AI-assisted editorial checks; not peer review.” Say that dispositions record the author’s rationale and any supporting calculations. |
| 3 | “Prior art and what is new,” line 298 | MAJOR | The list claims novelty for the norm identity/conic description and for the collineation exclusions as a block. | [FMX16, §4.1](https://arxiv.org/pdf/1409.8350) gives the equivalent coefficient identity and conic line partition. The immediately preceding paragraph credits [Bal26] for order 7 at `q=9` and order 43 at `q=49`. The index-3 parameter claims in R1 also need narrowing. | Credit the equivalent identity; distinguish the direct norm/tangent formulation from the old partition. Describe the two [Bal26] cases as new hand proofs of prior exclusions, not new exclusions. Treat index-3 types as parameters of known examples; keep the exhaustive `s=4` count separate. |
| 4 | Reproducibility, line 306 | MINOR | “Covers the identity for `s≤16`” overstates the documented test range. | The explicit list in lines 154 and 278 omits the prime `s=13`. | List exactly the tested values, or add `s=13` to the enumerated tests if a run and log support it. |
| 5 | Lift summary, line 284 | MAJOR | Saying the computation proves only infeasibility of the models “as posed” neither matches Proposition `prop:81` nor clearly states its evidentiary basis. | The proposition uses the exhaustive projection and symmetry argument to lift those solver outputs to a geometric exclusion. The issue is whether the outputs can be independently checked, not whether a sound reduction would imply the exclusion. | State the implication explicitly: if the reported infeasibility statuses are correct and the implementation matches the reduction, the exclusion follows. No independently checkable lift certificate is supplied. |

VERDICT: BLOCKER — narrow the verification claims and correct priority; describe the order-73 result consistently as a solver-dependent computation. No affirmative peer-review claim found.

<!-- 15358407 -->
All five independent findings tables and verdicts are posted. **Hold the manuscript for revision.** I found no error in the core hand proofs, but the verification wording, novelty claims, and description of the order-73 search need correction.

- **R1 — Revise.** Credit Feng–Momihara–Xiang for the equivalent signed Singer-line square and conic partition, and don’t claim priority for the index-3 parameters of known orbits. Distinguish hand proofs from the solver-dependent exclusion.
- **R2 — Revise.** The norm and congruence arguments check out. Explain the prior indexed period formula and state the translate in the even-characteristic description.
- **R3 — Blocker.** “We verified Theorem … by exhaustive computation” should say the enumerations agree with the theorem at three primes, not that they verify the theorem.
- **R4 — Revise.** Congruences, coordinate bounds, and total size alone give **43,173 profiles in 1,113 orbits**. I reproduced the stated **12,090 in 314** only after adding the full projected sum bounds. I did not rerun the lifts; the exclusion relies on solver outputs without independently checkable certificates.
- **R5 — Blocker.** Replace broad verification claims with an exact account of what was re-run and what the solvers reported. Don’t list the previously known order-7 and order-43 exclusions as new. I found no affirmative claim of human peer review.