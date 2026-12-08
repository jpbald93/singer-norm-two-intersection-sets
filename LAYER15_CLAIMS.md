# LAYER 15 — claim by claim against the cited sources

Paper: `paper/PAPER.md` at commit `af3c5a9` (tag `v1.18.0`). Audit date 2026-12-07. Sources were
re-opened for this audit only where marked `[re-read]`; the rest stand on `SCOUT.md` (search of
2026-12-06, raw responses in `scout/raw/`) or on `NOVELTY_FULLTEXT.md` (the pass of to-day).

**Evidence levels.** `[re-read]` — the passage was read today and is quoted from the copy in hand.
`[record]` — read earlier and summarised in `SCOUT.md` or `NOVELTY_FULLTEXT.md`, not re-opened.
`[secondary]` — the source is closed and the statement is taken from a named review.
`[not found]` — searched, nothing on the claim; that is not proof of absence, and the search universe
is `SCOUT.md` §1 (29 queries, nine source classes) plus `NOVELTY_FULLTEXT.md` (twelve queries).

**Verdicts.** `EXISTS-FULL` — the claim is in the literature as stated. `EXISTS-PARTIAL` — a weaker,
special or differently-counted form exists and is cited. `NONE-FOUND` — no source found; the paper's.

| id | claim (paper locus) | nearest prior work, with the words held | verdict | evidence |
|---|---|---|---|---|
| L15-01 | The identity `ν(ℓ) = a(2A − B·B)` in the group ring `Z[K^*/F_s^*]`, and the reading of the multiplicities `0,1,2` through a conic (§1.2, Thm 2.4, §11) | Feng–Momihara–Xiang, *Three-valued Gauss periods…*, JCTA 43 (2016) 851–875, §4.1: the Gauss-sum relation `g_{E,N} = −(sB − Z_N)²`, from which the same multiplicities follow. The paper cites it and claims only the norm interpretation (§1.2 "What is not claimed") | `EXISTS-FULL` for the identity in Gauss-sum form — **and the paper says so**; the norm reading is `NONE-FOUND` | `[record]` (paywalled; the subject is confirmed by the review record and by arXiv:1409.8350) |
| L15-02 | The explicit description of the conic as the set `B^{[2]}` of squares counted once with its external points counted twice (§1.2, Rem. 4.1) | FMX16 read the three values off the intersection of a line with a conic; the conic as an object is the literature's "Singer conic" (Hung–Kang 2026, zbMATH). The *explicit identification* `B·B = C + 2 Ext(C)` is not in either | `EXISTS-PARTIAL` — the conic and the values are known, the identification is not | `[record]` + `[re-read]` (`NOVELTY_FULLTEXT.md` N-a1, N-a4) |
| L15-03 | The even-`s` form: a line counted once with `s(s−1)/2` points counted twice (§1.2, Rem. 4.1) | Nothing. FMX16, Momihara 2017 and Momihara–Xiang 2022 are all odd-`q` Gauss periods; no source states the characteristic-two form | `NONE-FOUND` | `[record]` (queries zbMATH 3, arXiv 12) |
| L15-04 | The congruence: `n−m = p^j` ⇒ every line of `PG(2,s)` meets `S` in `|S| mod p^{⌈j/2⌉}` points (Thm 2.5) | Blokhuis–Brouwer–Wilbrink work modulo `p` in the `p`-ary code of the plane; Coykendall–Dover have the index-3 examples; neither states a congruence of this shape on the quotient plane. No source found | `NONE-FOUND` | `[record]` (`SCOUT.md` §2) |
| L15-05 | The classification: for `p` prime, the `H`-invariant two-intersection sets of `PG(2,p²)` are exactly the Hermitian curves that are unions of orbits and their complements (Thm 2.8) | Cossidente–Ebert–Korchmáros 2000 characterise the `H`-fixed classical unital; the paper says so and claims a second, independent proof for `p` prime. Coykendall–Dover's index-3 construction is the nearest thing to a competing family (it produces two-intersection sets for `s = 4, 16, 25, 64`, not for `s = p`), and the paper's congruence plus Lemma 2.7 is what excludes it in the prime case | `EXISTS-PARTIAL` — the unital half is CEK00's; the classification by the congruence is the paper's | `[record]` (`SCOUT.md` §2, CD01 review quoted there) |
| L15-06 | No set of type `(m,m+p)` w.r.t. lines in `PG(3,p²)` admits a collineation of order `p²−p+1`, `p` odd prime with `p²−p+1` prime (Cor. 2.9) | Nothing for the general statement. At `p = 3` and `p = 7` the exclusions are [Bal26]'s, by search; the paper says its proof recovers them and claims no new exclusion there | `NONE-FOUND` for the theorem; the `p=3,7` instances are `EXISTS-FULL` and conceded | `[record]` |
| L15-07 | No set of type `(32,41)` with 2993 points in `PG(2,81)` is a union of orbits of the order-73 subgroup; hence no order-73 collineation for `(32,41)` in `PG(3,81)` (Prop. 2.11) | Nothing. Marshall's non-existence is `q = 9`, type `(2,5)`, a different case | `NONE-FOUND` | `[record]` |
| L15-08 | The `H`-orbits are complete `(s²−s+1)`-arcs (except `s = 2`) (Lemma 2.10's context, §1.1) | Kestenband 1981; Fisher–Hirschfeld–Thas 1986 | `EXISTS-FULL` | `[record]` |
| L15-09 | The Hermitian curves invariant under `H` are unions of `s+1` orbits (§1.1) | Kestenband 1981 | `EXISTS-FULL` | `[record]` |
| L15-10 | The index-3 examples and their types `(3,7)`, `(10,14)`, `(75,91)` (Rem. 6.1(4)) | Coykendall–Dover 2001 and Brouwer 1980; the paper concedes them and claims only the exhaustive count for `s = 4` | `EXISTS-FULL` for the examples; as two-weight codes they are the classical semiprimitive case (Baumert–McEliece [BM72]; Schmidt–White [SW02]), which the paper now says; the `s=4` count is the paper's | `[record]`, `[secondary]` (CD01 through its review) |
| L15-11 | The parameters: a non-trivial line-type set forces `q = s²` odd, `n−m = s`, `m = (s−1)²/2` up to complementation (§1.1) | Tallini Scafati 1972/76, the `d`-subspace theorem at `d = 1` | `EXISTS-FULL` | `[record]` (`SCOUT.md`; the source is not re-read here) |
| L15-12 | No non-trivial such set is known; the existence question has been open for five decades (§1.1, §8) | Marshall 2026 (unrefereed) excludes `q = 9`; [Bal26] restricts `q = 9,25,49`; nothing constructs one. The 2017–2026 literature on `(m,n)` sets in `PG(3,q)` counts intersections with **planes**, not lines, and constructs none (`NOVELTY_FULLTEXT.md` N-b1 to N-b8) | `NONE-FOUND` — no source constructs such a set, so "none known" is supported; no source states the question's status as an open problem, which is why the sentence needs the qualifier of L15-F1 | `[re-read]` (`NOVELTY_FULLTEXT.md` §b, Innamorati 2024 full text) |
| L15-13 | The quotient model `PG(2,s)` by the `H`-orbits is the `H`-analogue of the CEK01 model by Hermitian curves (Rem. 6.1(1)) | Cossidente–Ebert–Korchmáros 2001 for the `(q+1)²` model; Coykendall–Dover 2001 for the same quotient of arc orbits | `EXISTS-PARTIAL` — the model exists (CD01), the norm identification of it with `PG(2,s)` is the paper's | `[record]`, `[secondary]` |
| L15-14 | `B·B`'s character values and the two-weight codes / srg correspondence (§1.1, §11) | Calderbank–Kantor 1986; Schmidt 2002; Schmidt–White 2002; the survey Momihara–Wang–Xiang 2019 | `EXISTS-FULL` (the correspondence), used as background | `[record]` |
| L15-15 | Sets of type `(a,b)` from subgroups of `ΓL(1,p^R)` (§11) | Hamilton–Penttila 2001 | `EXISTS-FULL`, cited as background | `[record]` |
| L15-16 | The exhaustive counts `14, 26, 48, 62` for `p ≤ 5`, `s = 4` (Rem. 6.1(2)) | Nothing; these are the paper's enumerations, re-run from the archive (`VERIFICATION.md` §2) | `NONE-FOUND` (a computation, not a literature claim) | `[re-read]` (`rerun_classify_all.log`) |
| L15-17 | The `s = 9` computations: 12090 vectors in 314 orbits, 314 infeasible lifts (Prop. 2.11's proof, §7) | Nothing; the paper's own computation, re-run with an independently written MIP model | `NONE-FOUND` | `[re-read]` (`liftlogs/`, `VERIFICATION.md` §2) |
| L15-18 | The `q = 9` case is singled out in Ihringer's survey (§1.1) | Ihringer, *A survey of Cameron–Liebler sets and low degree Boolean functions…*, arXiv:2411.16288, §5.2 | `EXISTS-FULL` | `[record]` |
| L15-19 | The Baer-subplane family: for `s = t²`, `ν⁻¹(aU)` has type `(t+1, s+t+1)` (Prop. 2.12, added in the v1.19.2 round) | Davydov–Giulietti–Marcugini–Pambianco 2008, Table 1, lists the `s = 9` orbit as a `[949,3,936]_{81}` code; the subfield orbits of Singer groups are classical in Coykendall–Dover's quotient model; no source found states the general type for every square `s` | `EXISTS-PARTIAL` — the `s = 9` case is in print; the paper claims the derivation and the general statement in this framework, not priority | `[record]` (`NOVELTY_FULLTEXT.md`; DGM+08 as cited in §12, §13) |

## The priority sentence

§12 claims as new: the norm interpretation of the identity, the description of the conic as `B^{[2]}`
with the external points doubled, the congruence (Theorem 2.5), the classification for `p` prime
(Theorem 2.8) and the applications (Corollary 2.9, Proposition 2.11, the computations). Since v1.19.4 the
even-`s` reading is stated as the second clause of Theorem 2.4 and is not a separate novelty claim, and
the index-3 sets are named as the classical semiprimitive case ([BM72], [SW02]), so only the exhaustive
count for `s = 4` is claimed in that family.

The audit supports that list, with the two concessions the paper already makes: the identity in
Gauss-sum form and the reading of the three values through a conic are FMX16's (L15-01, L15-02), and
the `p = 3, 7` instances of Corollary 2.9 are [Bal26]'s exclusions by other means (L15-06). The Baer-subplane family added at v1.19.2 is the subfield family (L15-19): its `s = 9` member is in [DGM+08, Table 1], and the paper says so and claims no priority. Two rows
are weaker than the paper's wording suggests and are corrected in the text:

| finding | what the pass shows | disposition |
|---|---|---|
| L15-F1 | "whose existence has been open for five decades" (§1.1, and the abstract) is a statement about the **line-type** problem, while every 2017–2026 paper on "sets of type (m,n) in PG(3,q)" is about **plane** intersections. Nothing in that literature bears on the paper's question, and none of it constructs an example — but the sentence as it stands invites the opposite reading, and a reader who checks it against the recent literature will find a busy field and conclude the claim is stale | **wording corrected, not weakened**: §1 and §11 now say that the recent activity counts intersections with planes, and that for intersections with lines no non-trivial example is known. No numbered statement changes |
| L15-F2 | The conic is a named object ("Singer conic") and the paper describes it without the name (L15-02), so the description cannot be found by search | **one clause added** in §1.2 and §11 naming it, with the source, and no change to what is claimed |

## What this layer does not establish

- That no source contains the identity or the even-`s` form. "Not found" over 41 logged queries is
  not absence; MathSciNet and Google Scholar were unreachable, and a private or unrefereed statement
  would be invisible.
- That every citation's *locator* is right. The [Bal26] locators were wrong at v1.17.0 and were
  fixed; the locators of the other nineteen references were checked by quoted text in `SCOUT.md`
  and are not re-checked here.
- Anything about the truth of the cited results. A row says what a source states, not that it is
  true.
