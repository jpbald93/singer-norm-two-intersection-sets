# Research Argon (GPT-6 Astra) — reports on P1–P10


<!-- 15352310 -->
First I’ll read the review packet and check its mathematical claims independently; then I’ll post the ten part-by-part findings tables and verdicts here.

<!-- 15352396 -->
The review packet has not arrived in this conversation yet; I checked the messages and shared files. The review is blocked until the packet containing P1–P10 and the required table format is attached. No mathematical findings have been issued.

<!-- 15353943 -->
The packet is available now. I’m checking the proofs and the computational reductions separately, so the reports distinguish mathematical errors from claims that need the supplementary code or literature to substantiate.

<!-- 15355065 -->
The main norm identity and prime-case classification check out algebraically. My independent calculations also reproduce the 12,090 projected vectors in 314 orbits, the 48 examples for s=4, and the stated s=16 types. I found several local corrections, including an omitted modulus justification and a small-field exception; the full s=9 infeasibility runs remain outside the supplied evidence.

<!-- 15355489 -->
## P1

| # | location | severity (BLOCKER/MAJOR/MINOR/NIT) | what is wrong | why | fix |
|---|---|---|---|---|---|
| — | Abstract | — | No independent error found. | The prime-case classification includes p=2, whereas the three-dimensional application explicitly requires an odd prime; these are different statements, not inconsistent hypotheses. The independent-proof claim is restricted to those prime-square planes. The odd/even norm descriptions and the s=4,16 exceptions agree with the body. | None specific to the abstract; resolve the computational-evidence issue in P9 before treating the s=9 conclusion as audited. |

The examples s=3,7,13,67 give prime orders 7,43,157,4423. The reference to five decades is consistent with the 1972 origin; it need not mean every special case remains unresolved. The abstract appropriately identifies the s=9 conclusion as computer-assisted rather than a purely theoretical consequence. I found no claim of formal verification or peer review here.

VERDICT: The abstract accurately scopes the theoretical results, with its s=9 assertion dependent on the uninspected computational evidence discussed in P9.

<!-- 15355524 -->
## P2

| # | location | severity (BLOCKER/MAJOR/MINOR/NIT) | what is wrong | why | fix |
|---|---|---|---|---|---|
| 1 | Introduction, “the orbits of H are complete … arcs” | MINOR | The assertion lacks the s=2 exception. | For s=2 an orbit is a 3-arc in PG(2,4), hence a triangle. Its three secants cover 12 of the plane’s 21 points, so a point outside them extends it to a 4-arc. It is not complete. The arc property itself is unaffected. | State that the orbits are arcs for all s, and restrict the cited completeness assertion to its valid range, at least excluding s=2. |
| 2 | Opening paragraph, equivalence with projective two-weight codes “of dimension three” | MINOR | The correspondence is stated without a spanning hypothesis or exclusion of trivial sets. | A line of PG(2,q) has two intersection numbers 1 and q+1 but its point-column code has dimension 2, not 3. A single point gives another exception. | Say “spanning two-intersection sets” and specify the usual nonzero-weight convention. |

The stated prime list is correct: for p≤100 the qualifying primes are 2,3,7,13,67,79. The proof of Theorem 1.2 does not invoke CEK00; its Hermitian-form argument establishes the classical nature directly. The “seem to be new” sentence is appropriately tentative, but the overlap requiring examination under P3 prevents a positive priority certification. The attribution to Giuzzi as giving a shorter proof agrees with the [original abstract](https://link.springer.com/article/10.1007/PL00012541). Tallini Scafati’s parameter result and the prior q=9,25 work were treated as stipulated background, as requested.

VERDICT: The main theorem statements are consistent, but the universal completeness and code-equivalence sentences need small, explicit scope corrections.

<!-- 15355563 -->
## P3

| # | location | severity (BLOCKER/MAJOR/MINOR/NIT) | what is wrong | why | fix |
|---|---|---|---|---|---|
| 1 | Related work: CD01 summary and the following quotient-model comparison | MINOR | The account omits directly relevant prior work on the Singer-orbit/Hermitian-unital quotient plane. | The [zbMATH-derived record for CD01](https://portal.mardi4nfdi.de/wiki/Sets_with_few_intersection_numbers_from_Singer_subgroup_orbits) explicitly describes a plane whose points are the complete-arc orbits and whose blocks are classical unitals, isomorphic to PG(2,√q). This is much closer to the paper’s H-quotient model than the summary “analysed orbits of the subgroup of index 3” indicates. | Inspect CD01’s full geometric construction, cite it alongside CEK01 in the quotient-model discussion, and state precisely what is new: the norm realization, product identity, class identification, or classification. |

This is a documented prior-art warning, not a finding that Theorem 1.1 or 1.2 was already proved: CD01’s accessible original abstract does not settle that, and I could not read its full text. The broad “we found no classification” sentence is a bounded report of the author’s search, not a theorem establishing absence of prior work.

I read [CEK01, §2, pp.120–122](http://emis.icm.edu.pl/journals/JACO/Volume14_2/k3142458q8054672.fulltext.pdf): its diagonal group has order (q+1)², its orbits are the quotient points, and its Hermitian linear system yields PG(2,q), as stated. [HP01’s original abstract](https://link.springer.com/article/10.1023/A:1008775818040) supports the Singer-power construction attribution. [MWX’s abstract](https://arxiv.org/abs/1809.03007) supports the stated survey scope. Schmidt–White’s conjectural classification is not represented as proved. The modulo-p comparison with BBW91 matches the actual mechanism of §4, although the general congruence proof also uses higher p-adic divisibility.

VERDICT: The attributions checked are sound, but the closer CD01 quotient-plane precedent must be addressed before endorsing the novelty positioning.

<!-- 15355590 -->
## P4

| # | location | severity (BLOCKER/MAJOR/MINOR/NIT) | what is wrong | why | fix |
|---|---|---|---|---|---|
| 1 | Lemma 2.1 proof, “For y∈L … N(y)∈F*” | NIT | Zero was not excluded in this sentence. | N(0)=0 is not in F*. The ensuing assertion concerns L* and is correct. | Write “For y∈L*”. |
| 2 | Group-ring coefficient convention, “For X,Y in Z[A] … #…” | MINOR | The unweighted pair-count formula is not valid for arbitrary integral group-ring elements. | If X=2[1], Y=[1], the coefficient is 2, not the number of pairs from the supports; signed coefficients also cannot be ordinary cardinalities. The later multiset use needs multiplicities. | State the general formula ∑y X(ay)Y(y), and specialize to the stated pair count for sets or to pairs of multiset occurrences. |

The substantive preliminaries check out. On L*, x↦x^(s³+1) is x↦x^(s+1), with image in F*. Surjectivity and the quotient-order computation give fibres of size s²−s+1, exactly the H-orbits. The trace-zero projective line descriptions and N=s²+s+1 are correct. In Lemma 2.2 the sum over nonzero trace-zero vectors is ((Q′−1)/Q′)g_Q(χ), and division by Q′−1 representatives gives g_Q(χ)/Q′. The Davenport–Hasse sign gives g_(Q²)(χ∘N)=−g_Q(χ)², matching its later use. No sign or normalization error was found.

VERDICT: The preliminaries are mathematically sound after two local domain/counting-notation corrections.

<!-- 15355644 -->
## P5

| # | location | severity (BLOCKER/MAJOR/MINOR/NIT) | what is wrong | why | fix |
|---|---|---|---|---|---|
| 1 | Remark 3.1(1), unconditional conic/internal-point description | MINOR | The remark omits the odd-s hypothesis. | Section 3 and Theorem 1.1 cover all prime powers, but for even s the multiplicity-one locus is a line, not a nondegenerate conic, as Remark (4) correctly explains. A proof paragraph’s “Now let s be odd” does not state the scope of subsequent standalone remarks. | Begin “For odd s…”; for the all-s arc conclusion cite the coefficient bound in (4). Apply the same qualification to the conic/internal/external labels in (2). |
| 2 | Remark 3.1(4), squaring “fixing F” | MINOR | If “fixing” means pointwise, this is false when s=2^e with e>1. | Squaring preserves F setwise but acts on it by Frobenius, not by the identity. The trace argument still establishes B^[2]=B. | Replace “fixing F” with “preserving F setwise”. |

The proof of Theorem 1.1 itself passes. The augmentations agree, the s² denominators and quadratic lifting sign are correct, and Fourier inversion proves the exact group-ring equality. The injectivity argument can be made explicit: for a basis x,y of W, the image is xW+yW; a nonzero kernel forces this image to have dimension ≤2, hence xW=yW. Multiplication by y/x then makes W stable under K, impossible for an F-subspace of dimension 2 in a degree-3 extension. Thus the Veronese argument, tangent identification, and unordered-pair bijection are valid.

The nonnegative norm coefficients give B·B≤2; parity then yields the stated disjoint multiplicity-one/two loci and their sizes in every characteristic. No flaw was found in that even-s derivation. The reported numerical checks are computations, not claims of proof-assistant or kernel verification; their historical execution is not established by the packet alone.

VERDICT: The central norm and conic theorem is correct; the remarks need characteristic-scope and setwise-fixing corrections.

<!-- 15355692 -->
## P6

| # | location | severity (BLOCKER/MAJOR/MINOR/NIT) | what is wrong | why | fix |
|---|---|---|---|---|---|
| 1 | Theorem 1.3 proof, final sentence after Fourier inversion | MINOR | Congruence modulo p alone does not justify replacing N and s+1 by 1 modulo p^f. | From NT(a)≡|S|(s+1) mod p^f one needs the higher-modulus assertion; being 1 modulo p only guarantees invertibility. The needed stronger assertion is available but unstated. | Invoke Lemma 4.1: p^j divides s²=p^(2e), hence j≤2e and f=⌈j/2⌉≤e. Therefore p^f divides s and N≡s+1≡1 mod p^f, giving the conclusion. For j=0 the modulus is 1 and the claim is automatic. |

The rest checks out. The coefficient of ν(c) in F counts exactly the points of K on cℓ₁, and each quotient coordinate indexes s²−s+1 actual lines. The conjugations in both character equations are correct. Since p∤N, p is unramified in Z[ζ_N], so the normalized valuations used are integral with v𝔭(p)=1.

For v=v𝔭(ψ(B)), one has 0≤v≤e and v𝔭(overline{ψ(B)})=e−v. The displayed lower bound is ≥j/2 in both cases, giving divisibility by p^⌈j/2⌉ at every prime over p. Intersecting with Z after Fourier inversion is legitimate. The point-counting lemma gives (x−y)(n−m)=−q, with both inside and outside points present; its two n−m=1 cases correctly yield a point or its complement.

VERDICT: The congruence theorem is correct, but its final modular inference needs the explicit j≤2e justification already supplied by the preceding lemma.

<!-- 15355721 -->
## P7

| # | location | severity (BLOCKER/MAJOR/MINOR/NIT) | what is wrong | why | fix |
|---|---|---|---|---|---|
| 1 | Remark 4.3(2), p=5 search “a space of dimension 15” | MINOR | As written, this does not describe the full space satisfying the common-residue line conditions. | Let L be the 31×31 line-incidence matrix over F₅ and J the all-ones matrix. Theorem 1.3’s conditions are (L−J)v=0. Exact modular elimination gives rank(L−J)=15, hence nullity 16, not 15; likewise the condition that all original-plane line sums have one unspecified residue has dimension 16. Dimension 15 is possible after fixing an additional scalar/residue or another normalization. | State the exact equations and any fixed residue/normalization. If one residue is fixed, explain why all relevant sets are still covered, possibly using complements or a separate case. Otherwise change the dimension to 16. |

Lemma 4.2 is valid, including p=2: residues 2,…,p−1 force a constant line size and hence a contradiction; residue 1 forces a full line and then either that line or the plane; residue 0 follows by complementation. Since |H|=p²−p+1≥3, points and their complements cannot be H-unions. Theorem 1.2’s forward implication and λ=p+1 calculation are correct.

The Hermitian form h(x,y)=Tr_(E/L)(bxy^(s³)) is L-linear/semilinear as stated, satisfies the Hermitian symmetry, and is nondegenerate by the trace pairing. Its diagonal equals Tr_(K/F)(bN(x)); this supplies an independent identification with a classical unital, without CEK00.

I independently enumerated all quotient subsets for s=2,3,4, obtaining respectively 14,26,48 sets. For s=4 their quotient sizes and counts are 5:21, 16:21, 7:3, 14:3, exactly the asserted lines/complements and cosets/complements. Direct finite-field calculations also gave types (3,7) for s=4 and (75,91) for s=16, with quotient intersections {1,3} and {3,7}. The p=5 theoretical count is 62, but I did not rerun the stated 2³¹ exhaustive search. The s=9 moment counts 20,66,5 satisfy all three standard equations.

VERDICT: The prime classification and Hermitian-form proof are sound; clarify or correct the p=5 search-space dimension before relying on its stated coverage.

<!-- 15355744 -->
## P8

| # | location | severity (BLOCKER/MAJOR/MINOR/NIT) | what is wrong | why | fix |
|---|---|---|---|---|---|
| — | Section 5 and proof of Corollary 1.4 | — | No mathematical error found. | The invariant-plane argument and the contradiction with the two possible unital types are valid under the stated prime-order and odd-prime hypotheses. | None required. |

A constant line intersection in a plane forces an empty or full section, so both of the prescribed nontrivial intersection numbers occur in each plane. The possible planar sizes also follow from the standard first and second moment equations: for plane order q=s² and a point set of size k,

k²−[1+(m+n−1)(q+1)]k+mn(q²+q+1)=0,

whose roots for the stated m,n are m(s²+s+1) and n(s²−s+1).

For q=p², the field-automorphism group has order 2; an odd prime-order collineation lies in PGL. Since r∤q−1 and r divides q³−1, ord_r(q)=3. Scaling a projective lift yields M^r=I, and semisimplicity gives exactly one irreducible cubic block and one 1-dimensional fixed block. The plane restriction has order r. The stated r-part of |PGL(3,q)| is r; Sylow conjugacy with a Singer subgroup justifies the use of Theorem 1.2.

Both candidate smaller intersections, (p−1)²/2 and (p²+1)/2, differ from 1 and p²−p for every odd p≥3. The prime list through 100 was independently recalculated and is correct. The p=5 and p=11 subgroup observations are compatible with the theorem’s restricted scope; I treated the referenced earlier exclusion and “remain open” status as background rather than independently re-proving them.

VERDICT: Corollary 1.4 has a valid theoretical proof with no correction required in this part.

<!-- 15355780 -->
## P9

| # | location | severity (BLOCKER/MAJOR/MINOR/NIT) | what is wrong | why | fix |
|---|---|---|---|---|---|
| 1 | Proposition 1.5 proof, the three asserted all-infeasible runs | MAJOR | The packet does not contain the supplementary programs, model instances, solver logs, or an independently checkable infeasibility certificate, so the decisive computation is not auditable from the supplied material. | The algebra reduces the problem to 314 finite cases but does not rule them out. Timings and solver names do not establish that all cases were correctly encoded and returned INFEASIBLE rather than a limit/unknown status. This is an evidence gap, not a counterexample or a finding that the runs did not happen. | Supply a versioned archive with the exact field construction, representatives, generated constraints, solver versions/options and terminal statuses for every case, and preferably proof-producing certificates. Keep the explicit no-certificate qualification. |
| 2 | Second-model rerun, “symmetry breaking x_(k₀)=1” | MINOR | The Boolean variable and its indexing are undefined; the justification is valid for an S-variable but not automatically for an X-variable. | The premise 0<n_(k₀)<7 says the S-fibre is nonempty. It says nothing about the corresponding X-fibre; projected admissible vectors can have a nonempty S-fibre and an empty X-fibre. The surrounding paragraph has just introduced variables for X. | Define s_i=1 iff i∈S, then impose s_i₀=1 for a chosen point i₀ in a nonempty S-fibre. If x denotes an X-variable, prove its fibre is nonempty instead. |
| 3 | Final PG(3,81) deduction | MINOR | “73∤2” copies the wrong field-automorphism order from the prime case. | Aut(F₈₁) has order 4, not 2. The needed conclusion remains true because 73∤4. | Write “73∤4=\|Aut(F₈₁)\|” before concluding that the collineation is linear. |

I independently reconstructed a trace-zero Singer line in F₇₂₉ using a primitive polynomial t⁶+t⁵+2, formed D=2A−B·B, and recomputed the projection. In that coordinate choice B={0,8,11,24,28,33,34,70,72,84}; the multiplicities of D modulo 13 are (1,6,4,6,9,4,4,8,8,6,9,8,9). Exact elimination has seven unit pivots and six free coordinates; enumeration gives **12,090 vectors and 314 affine-group orbits**, as claimed. The bounds 224,…,287 and residue 8 modulo 9 are correct.

The dual lemma’s Fourier argument is valid; its constant c is integral because the group-ring difference has integer coefficients. Augmentation gives |X|=50 and, here, c=41. The translated inverse-line congruence is oriented correctly. A nonempty S-fibre can indeed be normalized by the translations fixing every projected fibre. Unital controls are sensible diagnostics, but they do not by themselves prove exhaustive correctness. CaDiCaL’s reported timeout is not evidence of infeasibility and is not used as such.

I did **not** rerun the full 314 CP-SAT or HiGHS lifts, and do not certify their runtimes, terminal statuses, or historical independence. Subject to those lifts, the invariant-plane consequence is valid after replacing 2 by 4.

VERDICT: The reduction and projection counts check out, but Proposition 1.5’s decisive infeasibility claim remains unverified from this packet and requires the computational archive.

<!-- 15355844 -->
## P10

| # | location | severity (BLOCKER/MAJOR/MINOR/NIT) | what is wrong | why | fix |
|---|---|---|---|---|---|
| 1 | Concluding remarks, “Is this true for every prime power s …?” | MINOR | The proposed generalization conflates a possible exhaustiveness claim with the assertion that index-three orbits themselves always give examples when s≡1 mod 3. | The latter interpretation is false already for s=7: the three quotient cosets have size 19 and lift to sets of size 817, whereas Theorem 1.2 allows only sizes 344 and 2107. My direct calculation gives three line intersections {13,16,21}, not two. CD01 also explicitly warns that square-order index-three orbits need not have only two intersection numbers. | Ask whether every H-invariant two-intersection set belongs to the named families, **among those members that actually have two intersection numbers**; separately specify the parameter conditions from CD01 for index-three examples. The congruence s≡1 mod 3 only guarantees the relevant subgroup inclusion. |
| 2 | Bibliography, CD01 | MINOR | Page range is missing. | The article occupies European Journal of Combinatorics 22(4) (2001), pp.455–464; its DOI in the paper is correct. | Add “455–464” and optionally issue 4. |

The s=4 statement is consistent with 48 sets: 42 line-preimage unitals/complements plus three individual index-three orbits and their three two-orbit complements. The smaller-subgroup observation is valid when read characterwise: only characters trivial on H factor through the stated norm; the extra Fourier characters are not covered by this lifting argument.

Bibliographic checks: [FMX16](https://link.springer.com/article/10.1007/s10801-016-0664-z) has the stated authors, title, 43 (2016), 851–875 and DOI; [CEK01](http://emis.icm.edu.pl/journals/JACO/Volume14_2/k3142458q8054672.fulltext.pdf) confirms 14 (2001), 119–125 and also corroborates CEK00 and BBW91 in its references. HP01 and Giu02 match their publisher records. [Ihringer’s arXiv record](https://arxiv.org/abs/2411.16288), [Momihara’s](https://arxiv.org/abs/1705.07623), and [MWX’s](https://arxiv.org/abs/1809.03007) match the cited titles and authors; MWX’s 2018 preprint date is not an error merely because its citation key ends “19”. [Tallini Scafati’s original bibliographic record](https://eudml.org/doc/295904) supports 53 (1972), 71–81. Schmidt’s author bibliography confirms Sch02 and SW02. No contradictory metadata was found for CK86, FHT86, Kes81 or LN97 in the checks performed; not every original full text was accessible. Bal26 and Marshall’s unrefereed result were treated as stipulated background, not authenticated anew.

The Data and code paragraph cannot be checked against an archive that was not supplied; this is the same evidence issue recorded in P9, not a second independent defect. The acknowledgement makes no claim of a hand check, proof-assistant verification, kernel certification, or peer review. “Not peer reviewed” for Mar26 is correctly a disclaimer, not a verification claim.

VERDICT: Correct the index-three generalization’s scope and CD01 pagination, and leave the archive-content and publication-status claims explicitly outside this review’s verification coverage.

<!-- 15355930 -->
All ten independent reports, P1–P10, are posted with findings tables and VERDICT lines. **The norm identity, prime-case classification, and prime-order three-dimensional exclusion are mathematically sound after local corrections. The s=9 nonexistence result is not yet auditable from the supplied packet.**

- **P1:** Abstract scope is consistent; its s=9 conclusion inherits the computational-evidence limitation.
- **P2:** Exclude s=2 from the complete-arc assertion and add the spanning hypothesis to the dimension-three code correspondence.
- **P3:** Address CD01’s closer precedent for the quotient plane of arc orbits and Hermitian unitals. Exact overlap with the claimed new identity remains unresolved, not disproved.
- **P4:** Correct the zero exclusion and use weighted coefficient counts for general group-ring elements; the norm and Gauss-sum normalizations are correct.
- **P5:** The norm/conic proof is valid. Restrict conic-labelled remarks to odd s and say squaring preserves F setwise.
- **P6:** Complete the final congruence step with j≤2e, hence ⌈j/2⌉≤e and N≡s+1≡1 modulo the required prime power.
- **P7:** The classification and Hermitian form check out. The p=5 common-residue solution space has dimension 16; the claimed 15 needs an additional stated normalization or correction.
- **P8:** No error found in the invariant-plane proof of Corollary 1.4.
- **P9:** One MAJOR evidence gap: the decisive 314 infeasibility results require the supplementary archive. Also define whether the symmetry-breaking Boolean belongs to S or X, and replace the field-automorphism order 2 by 4 for F₈₁.
- **P10:** Clarify that index-three orbits need not be two-intersection sets merely because s≡1 mod 3, and add CD01’s pages 455–464. No prohibited claim of formal verification or peer review was found.

Independent calculations reproduced **12,090 projected vectors in 314 orbits**, the exhaustive counts **14,26,48** for s=2,3,4, and the stated s=4 and s=16 orbit types. I did not rerun the full s=9 lifts or the 2³¹ search for p=5, and consulted no other reviewer. Task #21 is ready for review.