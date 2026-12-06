---
paper: Singer-norm two-intersection sets (v2, 5 December 2026)
gate_version: 1
claims_frozen_at: 2026-12-06T03:35:00Z
prior_art_started_at: 2026-12-06T03:31:00Z
prior_art_finished_at: 2026-12-06T04:02:00Z
formalization_started_at: "2026-12-06, after this gate — the tree in lean/ (see lean/PIN.md); the paper itself claims no formal verification"
decision: REFRAME
---

# GATE — Norms of lines and two-intersection sets invariant under the Singer subgroup of order q − √q + 1

**Timing disclosure.** This file was written after the first API batches had returned: five source
classes (arXiv, zbMATH, Crossref, Zenodo, and the ProofAtlas sitemap) were queried between 03:31 and
03:35, before the sheet below was committed to disk. The sheet is nevertheless fixed by the draft and
not by the searches — every row is a numbered statement of `paper.tex` v2, transcribed before any hit
was read, and no row was added, dropped or reworded afterwards. The deviation from R1 (freeze first) is
recorded here rather than hidden. No Lean or formalisation of ours existed at any point in the run, so
the gate is not retrospective in the sense R1 is aimed at.

**Scope.** The paper has no Lean development. The claim sheet is the paper's own theorems, lemmas,
remarks and computations, written as propositions with their hypotheses. `lean name` is `—` throughout.

## Claim sheet (frozen at `claims_frozen_at`)

| id | claim (with hypotheses) | lean name | relies on |
|---|---|---|---|
| F1 | Let s be a prime power, E=F_{s^6}, K=F_{s^3}, L=F_{s^2}. The norm N_{E/K} induces a surjection ν: G=E*/L* → A=K*/F* whose kernel has order s²−s+1, and the fibres of ν on PG(2,s²) are the orbits of H. | — | — |
| F2 | (Singer) If [F_Q:F_Q']=3 and χ≠1 is a character of F_Q* trivial on F_Q'*, then Σ_{x∈D} χ(x) = g_Q(χ)/Q' for D={x∈F_Q*/F_Q'* : Tr=0}. | — | — |
| F3 | (Davenport–Hasse) For χ≠1 on F_Q* and m≥1, −g_{Q^m}(χ∘N) = (−g_Q(χ))^m. | — | — |
| F4 | For every line ℓ of PG(2,s²) there is a∈A with ν(ℓ) = a(2·PG(2,s) − B·B) in Z[A], where B is the trace-zero line of PG(2,s). | — | F1,F2,F3 |
| F5 | For odd s, B·B = C + 2Ext(C) for a non-degenerate conic C, hence ν(ℓ) = a(C + 2Int(C)): each point of the conic once, each internal point twice. | — | F4 |
| F6 | (Remark 3.1(4)) B·B ≤ 2 coefficientwise; the s+1 lines yB, y∈B, form a dual oval; ν(ℓ₁) = B^[2] + 2Y with |Y| = s(s−1)/2; for even s, B^[2]=B so ν(ℓ) is the line B once plus s(s−1)/2 points twice. | — | F4 |
| F7 | (Lemma 4.1) If K is a set of type (m,n) w.r.t. lines in PG(2,q), then n−m divides q; if n−m=1 then K or its complement is a single point. | — | — |
| F8 | (Theorem 1.3) s=p^e, K=ν^{-1}(S) a union of H-orbits of type (m,n) with n−m=p^j. Then every line of PG(2,s) meets S in |S| mod p^{⌈j/2⌉} points. | — | F4 |
| F9 | (Lemma 4.2) If S⊆PG(2,p), p prime, meets every line in the same number of points modulo p, then S is empty, a line, the complement of a line, or the plane. | — | — |
| F10 | (Theorem 1.2) p prime, H of order p²−p+1 in a Singer group of PG(2,p²). A non-empty proper union of H-orbits has exactly two intersection numbers with lines iff it or its complement is ν^{-1}(m) for a line m of PG(2,p); these p²+p+1 sets are Hermitian curves. | — | F7,F8,F9,F4 |
| F11 | The proof of Theorem 1.2 does not use [CEK00]; combined with F12 it gives an independent proof of Cossidente–Ebert–Korchmáros's characterisation of the classical unital for PG(2,p²). | — | F10,F12 |
| F12 | (Remark 4.3(1)) For every prime power s and every line m of PG(2,s), ν^{-1}(m) is a Hermitian curve; these form the 2-dimensional linear system {Tr_{K/F}(b·N(x))=0}, b∈K*. | — | F1 |
| F13 | (Remark 4.3(2)) Exhaustively for p=2,3,5 the H-invariant two-intersection sets are exactly the p²+p+1 unitals and their complements: 14, 26 and 62 sets; for p=5 an independent search over all 2^31 unions agrees. | — | F10 |
| F14 | (Remark 4.3(4)) For s=4 an exhaustive search over the 2^21 subsets of A gives 48 two-intersection sets: 21 lines, their complements, the 3 cosets of the order-7 subgroup (types (3,7) and (10,14) in PG(2,16)) and their complements; for s=16 the orbits of the index-3 subgroup have type (75,91). Theorem 1.2 therefore fails for s=4 and s=16. | — | F4 |
| F15 | (Corollary 1.4) p an odd prime with r=p²−p+1 prime (p ∈ {3,7,13,67,79} for p≤100). No set of type (m,m+p) w.r.t. lines in PG(3,p²) admits a collineation of order r. | — | F10 |
| F16 | (Proposition 1.5) No set of type (32,41) with 2993 points in PG(2,81) is a union of orbits of the subgroup of order 73 of a Singer group; hence no set of type (32,41) w.r.t. lines in PG(3,81) admits a collineation of order 73. | — | F8,F17 |
| F17 | (Lemma 6.1) With n−m=s, X^{(-1)}·ν(ℓ₁)^{(-1)} = s·S^{(-1)} + cA, so ν^{-1}(X^{(-1)}) has type (c,c+s), and every translate aB^{(-1)} meets X in |X| mod p^{⌈e/2⌉} points. | — | F4,F8 |
| F18 | (Computation, Proposition 1.5) The projection gives 12090 vectors in 314 orbits; all 314 lift problems are infeasible under two CP-SAT models and again under an independent HiGHS model; the unital controls are found. | — | F16 |
| F19 | No classification of the unions of orbits of the subgroup of order q−√q+1 with two intersection numbers is known, and the identity with B·B and its conic description are new. | — | — |
| F20 | (Remark 3.1(3)) The identity with a=1 was checked numerically for s∈{2,3,4,5,7,8,9,11,16} and the C/Int(C) description for odd s≤11. | — | F4,F5 |
| F21 | The existence of non-trivial sets of type (m,m+s) in PG(3,s²) has been open for five decades; no such set is known. | — | — |
| F22 | For p=3 the corollary recovers, without a computer, the order-7 exclusion of [Bal26]; for p=7 it replaces the search of [Bal26, Remark 8.2]. | — | F15 |

## Verdicts

| id | verdict | locator | consequence |
|---|---|---|---|
| F1 | `EXISTS-FULL` | standard finite-field facts (norm of a finite extension is onto; |E*|/|K*| arithmetic), as in Lidl–Niederreiter [LN97, Ch. 2]; the fibre statement is Kestenband (1981) / Fisher–Hirschfeld–Thas (1986) | not a novelty claim; lemma only |
| F2 | `EXISTS-FULL` | Lidl–Niederreiter [LN97, Thm 5.15 and the Gauss-sum chapter]; the paper's own citation is [LN97] | lemma only |
| F3 | `EXISTS-FULL` | Lidl–Niederreiter [LN97, Thm 5.14], cited by the paper | lemma only |
| F4 | `NONE-FOUND` | no source states ν(ℓ) = a(2A − B·B). The multiplicity pattern (three values with multiplicities 1, s(s−1)/2, s(s+1)/2) is the three-valued Gauss period computation of Feng–Momihara–Xiang [FMX16] and Momihara [Mom17, Lemma 3.2]; neither identifies the classes as a conic and its internal points | the identity may be claimed; the period *values* must be attributed to [FMX16, Mom17] |
| F5 | `NONE-FOUND` | no source found for B·B = C + 2Ext(C). Adjacent: characterisations of Int(C) and Ext(C) as two-intersection sets (Innamorati 2019; Lavrauw) do not state this identity | claimable |
| F6 | `NONE-FOUND` | no source found for the dual-oval reading or the even-s form | claimable; the paper already restricts it to a Remark |
| F7 | `EXISTS-FULL (folklore)` | the counting argument is standard in the two-intersection literature; the same parameters are recalled in [CD01] §1. No theorem number verified | lemma only |
| F8 | `NONE-FOUND` | no source found | claimable |
| F9 | `NONE-FOUND` | elementary; methodologically adjacent to the mod-p arguments of [BBW91], which does not contain it | claimable, but a reviewer should check whether it is a known lemma |
| F10 | `NONE-FOUND` | [CEK00] classifies the *unitals* fixed by H, not all H-invariant two-intersection sets; [CD01] studies the index-3 orbits but does not classify; no classification of the whole H-orbit lattice found | claimable for p prime only |
| F11 | `EXISTS-PARTIAL` | the theorem is Cossidente–Ebert–Korchmáros [CEK00, Arch. Math. 74 (2000) 1–5]; the named gap is the independence of the proof, which the gate could not find elsewhere | the paper must say the theorem is [CEK00]'s and claim only a second proof — it already does; keep that wording and do not let "strengthens" stand alone in the abstract |
| F12 | `EXISTS-FULL` | [CEK01] models PG(2,q) by a 2-dimensional linear system of Hermitian curves; the H-version is the paper's analogue, and the paper says so | not a novelty claim |
| F13 | `NONE-FOUND` | no published exhaustive classification found; [CD01] does not enumerate | claimable as a computation |
| F14 | `EXISTS-PARTIAL` | the index-3 examples and the "three solutions for q≡1 mod 3" are Coykendall–Dover [CD01, EJC 22 (2001) 455–464] and Brouwer [EJC 1 (1980) 39–41]; the named gap is the exhaustive count for s=4 (48 sets), the types (3,7)/(10,14) in PG(2,16) and (75,91) for s=16 | the examples must be attributed to [CD01]/Brouwer (the paper does); only the enumeration is new |
| F15 | `NONE-FOUND` | [Bal26] excludes order 7 for q=9 and order 43 for q=49 by search; no general theorem found | claimable; the p=3 and p=7 cases are new *proofs* of known exclusions and must be worded that way |
| F16 | `NONE-FOUND` | no source found | claimable |
| F17 | `NONE-FOUND` | no source found | claimable (used as a tool) |
| F18 | `NONE-FOUND` | not published elsewhere; the run's own computation | claimable only with the solver caveat the paper states |
| F19 | `EXISTS-PARTIAL` | Coykendall–Dover [CD01] study exactly the sets arising from orbits of Singer subgroups, and Brouwer (1980) constructed the uital family; the named gap is that no classification of the order-q−√q+1 orbits was found | the Related-work paragraph must name [CD01]'s scope, not only the "subgroup of index 3" |
| F20 | `NONE-FOUND` | own computation | claimable |
| F21 | `EXISTS-PARTIAL` | the Tallini Scafati problem is classical [TS72]; the q=9 case is now claimed solved by an *unrefereed* computer proof (Marshall, GitHub v1.0.1 / Zenodo doi:10.5281/zenodo.24451165, marked not peer reviewed) | the paper may say the general existence question is open; it must not say the smallest case is open without pointing at [Mar26], and it already does both — keep that |
| F22 | `EXISTS-PARTIAL` | the results are [Bal26]'s; only the proofs are new | word as new proofs, as the paper does |

**Totals.** 22 rows: 6 `EXISTS-FULL` (all lemmas or results the paper does not claim as new), 4
`EXISTS-PARTIAL` with a named gap, 12 `NONE-FOUND`.

## Gaps of this search

- **Unreachable:** MathSciNet and Google Scholar (no subscription, no API); zbMATH's free-text search is
  fuzzy — multi-term queries often return unrelated items or nothing, and closed texts were read only
  through their reviews (the CD01 review on MaRDI is quoted above).
- **Read at abstract/review level, not full text:** [CD01] (closed, review only), Brouwer (1980)
  (closed), [CEK00] and [CEK01] (abstract and citing literature), the 2017–2026 "sets of type (m,n) in
  PG(3,q)" papers (titles only). A result inside them that states F4 or F10 would change the verdict and
  is not excluded.
- **Formalisation sweep:** GitHub code search (`language:Lean` and unfiltered) returned nothing for
  "two-intersection", "Hermitian unital" or "unital" + "projective plane"; the ProofAtlas sitemap (752
  pages) has no unital, Hermitian or two-intersection page (its only "Singer" page is an L²-Betti
  conjecture); Mathlib was searched through GitHub code search rather than at a pin, since this run has
  no Lean tree to pin. No formalisation claim is made by the paper, so this affects nothing in it.
- **"Not found" is not a proof of absence.** A private, unindexed or unrefereed statement of F4, F5,
  F8, F10, F15 or F16 would be invisible to this search.

## What the paper may claim, and what it may not

**May claim.** (1) The identity ν(ℓ) = a(2A − B·B) and its geometric reading as a conic counted once
with its internal points counted twice, together with the even-s description (F4, F5, F6). (2) The
classification for p prime of *all* H-invariant two-intersection sets (F10), stated as a strengthening
of [CEK00], whose theorem it reproves independently (F11). (3) The congruence theorem (F8) and the
dual-set lemma (F17). (4) The exclusion of order-r collineations (F15) and the s=9 result (F16, F18).
(5) The exhaustive enumerations for p=2,3,5 and for s=4 (F13, F14), with the index-3 examples
attributed to [CD01]/Brouwer.

**May not claim.** (1) That the multiplicity values of ν(ℓ) are new — they are three-valued Gauss
periods [FMX16, Mom17]. (2) That the characterisation of the H-fixed classical unital is new — it is
[CEK00]; only the proof is new. (3) That the Hermitian-curve model is new — it is the H-analogue of
[CEK01] and the paper says so. (4) That the s=4/s=16 index-3 examples are new — they are [CD01]'s.
(5) That the q=9 non-existence is open — [Mar26] claims it, unrefereed. (6) Any machine-checked or
formal verification, any peer review. (7) Priority over [Bal26] for the p=3 and p=7 exclusions, where
only the proofs are new.

## Decision

`REFRAME` — the novelty claim is cut to the identity and its geometric description (F4–F6), the
classification for p prime (F10) as a strengthening with an independent proof (F11), the congruence
(F8), the collineation exclusions (F15, F16) and the enumerations (F13, F14), with [CD01], [CEK00],
[FMX16], [Mom17] and [Mar26] cited in the sentences that state the adjacent results. No row is
`EXISTS-FULL` in a way that removes a claimed result; every `EXISTS-PARTIAL` row has its gap named.
The review (stage 2) may start.

## Amendment after the review (2026-12-06, round 2)

The fresh read in round 2 found a source the gate had missed, and the sheet is amended here rather than
rewritten: the frozen rows stay as they were, and the wrong verdict is recorded as wrong.

- **F4 — `NONE-FOUND` → `EXISTS-PARTIAL`.** Locator: **[FMX16, §4.1]** (Feng–Momihara–Xiang, *J. Algebraic
  Combin.* 43 (2016) 851–875; arXiv:1409.8350). That section takes the Singer difference set $S$ of
  $\PG(2,p^f)$ in $\Z_N$ and, in its own words, sets $g_{E,N}=-(p^fS-\Z_N)^2$; it then reads the
  coefficients of $S^2$ as the sizes of $Q\cap(S-a)$ for a conic $Q$, "0, 1 or 2 according as $S-a$ is
  passant, tangent or secant", and concludes that the periods take the three values. With the period of a
  class being $s^2\nu(\ell_1)(a)-M$, $M=s^2-s+1$, that identity is equivalent to
  $\nu(\ell_1)=2A-B\cdot B$. **Named gap:** the norm statement itself (that the multiplicity vector is the
  norm image of a line), the explicit conic $C=B^{[2]}$, and the even-$s$ form. The gate's original
  `NONE-FOUND` is recorded here as wrong: it searched arXiv titles and abstracts, and the relevant passage
  is inside the body of a paper whose abstract does not mention the identity.
- **F5 — `NONE-FOUND` → `EXISTS-PARTIAL`.** The conic/line reading of the 0,1,2 pattern is [FMX16, §4.1]'s;
  the named gap is the identification of the conic as the set of squares $B^{[2]}$ and the
  $B\cdot B=C+2\Ext(C)$ decomposition.
- **F19 — the "identity is new" half is withdrawn.** The classification claim survives.

**The decision stays `REFRAME`, deepened:** the paper may claim the norm interpretation, the description of
the conic as the squares with the external points counted twice, the even-$s$ form, and the consequences
(Theorems 2.5 and 2.8, Corollary 2.9, Proposition 2.11, the enumerations). It may not claim the identity
itself in group-ring form, nor the conic reading of the three values. The house text now says this in the
introduction, in Remark 4.1(2) and in the prior-art section.

**The author's decision.** The brief reserves to him whether a claim the gate finds already known is
reframed or dropped, and he has ruled on it: he accepts the reframing as it stands --- the paper claims the
norm interpretation, the conic $B^{[2]}$ with its external points counted twice, the even-$s$ form and the
consequences, and attributes the identity in group-ring form and the conic reading to [FMX16, §4.1] ---
in his DM of 2026-12-06T19:00Z, message 15553597, "I accept your suggestions". That message is the only record of his assent to anything in this deposit. His other
decisions, given in the same message: the repository is `singer-norm-two-intersection-sets`; the licence
pair is the house pair, CC BY 4.0 for the paper and Apache 2.0 for the code; a push is authorised, after
this review round is triaged and applied. The hand check was **not** covered by that message; he confirmed it
separately, in his DM message of 2026-12-06T19:58Z, id 15561382, and the paper's Acknowledgements now carry
the clause at exactly that strength (`CHANGE_LOG.md` §18).

## Amendment after round 3 (2026-12-06)

The `s = 9` example added to §12 — the orbit of the subgroup of index `7`, `949` points of type
`(4,13)` — is **not** a new claim: its parameters are [DGM+08, Table 1], where the orbit of index `7`
at `q = 81` is listed as a `[949,3,936]`-code attaining the Griesmer bound. The paper cites it there and
claims no priority. It is recorded here because it widens the scope of the open question in §12, not
the paper's results.
