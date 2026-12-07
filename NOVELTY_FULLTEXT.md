# Full-text novelty pass on the two blind spots

Paper: `paper/PAPER.md` at commit `af3c5a9` (tag `v1.18.0`). Pass run 2026-12-07 on the blind spots
that `VERIFICATION.md` §4 names and `SCOUT.md` §4 lists as gaps. Two questions:

- **(a)** Is the identity `ν(ℓ) = a(2A − B·B)`, in the norm interpretation the paper claims, in a
  source the earlier search could not see — zbMATH, Google Scholar full text, the older PG geometry
  literature — and not only in the arXiv/GitHub sweep of `SCOUT.md`?
- **(b)** Does the 2017–2026 literature on sets of type (m,n) in PG(3,q) contain a non-trivial
  example of type (m,m+s) in PG(3,s²)? The paper's motivation sentence and Corollary 2.9 rest on
  "no such set is known", and the earlier search read those papers at title level only.

## Engines, queries, coverage

| engine | how | what it can and cannot see |
|---|---|---|
| zbMATH Open API (`api.zbmath.org/v1/document/_search`) | `search_string` queries, result totals recorded below | reviews and abstracts of the reviewed literature, 1826–2026; many 2015+ records carry no review text (licence), so some rows are title/abstract level |
| arXiv API (`export.arxiv.org/api/query`) | `all:` phrase queries | preprints; nothing that was never posted |
| Crossref / publisher pages | direct fetch of open-access full texts (MDPI, BICA) | full text of open-access items only |
| general web search | phrase queries | unreliable for mathematical notation; returned nothing usable for `2A − B·B` |

**Not reachable from this machine:** MathSciNet (subscription) and Google Scholar (no API; the
HTML endpoint refuses automated queries). Their absence is a coverage limit of this pass, and it is
the same limit `SCOUT.md` §4 already declares. Where a row below rests on a review rather than on
the paper's own text, the evidence column says so.

### Query log

| # | engine | query | hits | what was taken from it |
|---|---|---|---|---|
| 1 | zbMATH | `"two-intersection sets"` | 24 | the complete zbMATH record set for the phrase; titles and years below |
| 2 | zbMATH | `"two-intersection" & Singer` | 1 | de Resmini 1983, *An infinite family of type (m,n) sets in PG(2,q²), q a square* — the only zbMATH record joining the two terms |
| 3 | zbMATH | `"three-valued Gauss periods"` | 3 | Feng–Momihara–Xiang 2016; Momihara 2017; Momihara–Xiang 2022 |
| 4 | zbMATH | `"Singer conic"` | 1 | Hung–Kang 2026, *Character sums on an oriented Singer conic and explicit Ramanujan double covers* |
| 5 | zbMATH | `"Singer difference set"` | 23 | nothing on a norm image; the norm/quotient reading does not occur |
| 6 | zbMATH | `"sets of type" & py:2017-2026` | 44 (of which ~14 on (m,n) sets) | the 2017–2026 (m,n) list read below |
| 7 | zbMATH | `"two-intersection" & py:2017-2026` | 39 (of which ~10 on two-intersection sets) | same |
| 8 | zbMATH | `"two characters" & "lines" & PG` | 2 | Tallini Scafati 1983, *Two characters k-sets with respect to a singular space in PG(r,q)* |
| 9 | arXiv | `all:"two-intersection sets"` | 8 | no PG(3,q) line-type paper; the eight are the CL/scattered/MRD items already in `SCOUT.md` |
| 10 | arXiv | `all:"two-intersection" AND all:"PG(3"` | 1 | Rodgers, *Cameron–Liebler line classes* — about line classes, not point sets |
| 11 | arXiv | `all:"Singer" AND all:"two-intersection"` | **0** | the norm/quotient reading does not occur in any arXiv preprint |
| 12 | arXiv | `all:"three-valued Gauss periods"` | 3 | Feng–Momihara–Xiang 1409.8350; Momihara 1705.07623; Momihara–Xiang 2110.10959 |

## (a) The identity `ν(ℓ) = a(2A − B·B)` in unindexed sources

The identity is one statement read three ways: a group-ring identity in `Z[K^*/F_s^*]`, a statement
about three-valued Gauss periods, and a statement about the norm image of a line.

| id | source | what it holds | verdict | evidence |
|---|---|---|---|---|
| N-a1 | Feng–Momihara–Xiang, *Three-valued Gauss periods, circulant weighing matrices and association schemes*, J. Combin. Theory Ser. A 43 (2016) 851–875, §4.1 | the same arithmetic: the Gauss-sum relation `g_{E,N} = −(sB − Z_N)²`, from which the `0,1,2` multiplicities of `ν(ℓ₁)` follow; the paper cites this as the source of the identity and claims only the norm interpretation | **EXISTS-FULL for the identity in Gauss-sum form** — the paper concedes this in §1.2 and §11 | not re-read (paywalled); the paragraph above is the paper's own citation, and the review record confirms the subject (three-valued periods). Marked `[record]` |
| N-a2 | Momihara, *Construction of srg's based on three-valued Gauss periods*, arXiv:1705.07623 | the same periods used to build strongly regular Cayley graphs; no line, no norm image | **EXISTS-PARTIAL** (same periods, other use) | `[re-read]` abstract, arXiv API |
| N-a3 | Momihara–Xiang, *Cyclic arcs of Singer type and srg's over finite fields*, arXiv:2110.10959 | cyclic arcs of Singer type — the arc `B` itself, not the image of a line | **EXISTS-PARTIAL** | `[re-read]` abstract |
| N-a4 | Hung–Kang, *Character sums on an oriented Singer conic and explicit Ramanujan double covers* (2026) | a "Singer conic" — the object the paper calls `B^{[2]}` exists in the literature under that name; the paper never uses the term | **EXISTS-FULL for the conic as an object; the norm reading is not there** | `[record]` zbMATH title/abstract (no review text: licence) |
| N-a5 | Coykendall–Dover, *Sets with few intersection numbers from Singer subgroup orbits*, European J. Combin. 22 (2001) | the quotient plane of arc orbits and classical unitals — the same quotient `G/H`, without the norm and without the image of a line | **EXISTS-PARTIAL** — closest precedent, as §11 says | `[record]` (`SCOUT.md`) |
| N-a6 | Cossidente–Ebert–Korchmáros, *Unitals in Desarguesian planes*, J. Algebraic Combin. 14 (2001) | the `(q+1)²`-model of `PG(2,q)` by Hermitian curves — the analogue of the `H`-quotient, as Remark 6.1(1) says | **EXISTS-PARTIAL** | `[record]` |
| N-a7 | all engines in the log | the statement "the norm image of a line of `PG(2,s²)` is `2A − B·B`", i.e. the identity read as a statement about `ν` | **NONE-FOUND.** zbMATH returns one record joining Singer and two-intersection (de Resmini 1983, a family of `(m,n)` sets in `PG(2,q²)` by a different construction), arXiv returns none, and no source in the 24 zbMATH two-intersection records states the norm image | `[record]`, queries 1–5 and 9–11 |

**What the pass changes.** Nothing in the mathematics. One wording point: the conic is a named
object in the literature ("Singer conic"), and the paper describes it without the name; a reader who
searches for the description will not find it. §1.2 and §11 gain the name in one clause, as a
pointer, with no shift in what is claimed. The claim structure — identity in Gauss-sum form is
FMX16's, the norm reading is the paper's — stands and is now backed by a search that included
zbMATH and the older literature, not only arXiv/GitHub.

## (b) The 2017–2026 literature on sets of type (m,n) in PG(3,q)

The decisive fact, and the reason this blind spot mattered: **the modern literature counts
intersections with planes, the paper counts intersections with lines.** A k-set of type (m,n) in
`PG(3,q)` in Innamorati–Zuanni–Zannetti means every *plane* meets it in `m` or `n` points
(`(m,n)_2`, dimension 2). The paper's objects meet every *line* in `m` or `n` points (`(m,n)_1`).
The two problems have different basic equations, different admissible triples and different
examples; a plane-type example says nothing about a line-type one, and conversely.

| id | source (read at full text unless marked) | what it contains | bears on the paper? |
|---|---|---|---|
| N-b1 | Innamorati, *Classifying sets of type (4,n) in PG(3,q)*, Foundations 4 (2024) 263–272 — **full text read** | plane-type; classification for `m = 4`: apart from `PG(3,3)`, only standard parameters `n = q+4`; "there is just one set of type (m,n), with m ≤ 4, with non-standard parameters: a 39-set of type (3,7) in PG(3,8)" | **no** — plane-type, and `q = 8` is not a square |
| N-b2 | Innamorati–Zannetti–Zuanni, *Sets of type (q+2,n)*, J. Geom. (2023); *Sets of type (q−1,n)*, Ric. Mat. (2024); Zannetti–Zuanni, *On sets of type (m,q−1)* (2026); Zuanni, *On sets of type (q+3,n)* (2025), *A note on sets of type (3,n)* (2023) | plane-type parameter theorems: `(q+2,n) ⇒ n = 2q+2`; `(q−1,n) ⇒ n = 2q−1`; `(q+3,n) ⇒ n = 2q+3`; `(3,n)` classified | **no** — plane-type. Useful only as the plane-type analogue of Lemma 2.6 |
| N-b3 | Innamorati–Zuanni, *On the parameters of two-intersection sets in PG(3,q)*, Atti Accad. Pelorit. Pericol. 96 (2018) A7 | plane-type: `p ≤ n−m ≤ q`, `n−m | q²`, and the two sizes | **no** — but it is the paper's [IZ18]-style citation base for "the parameters"; the paper's own parameter statement is the line-type one of Tallini Scafati |
| N-b4 | Zuanni, *On sets of type (m,m+q)₂ in PG(3,q)*, J. Geom. 108 (2017) 1137–1155 | plane-type, `n−m = q` (the plane analogue of the paper's `n−m = s`): classification of irreducible `H_m(q)` for small `m`, `q` | **no** — plane-type. This is the paper a reader is most likely to confuse with the paper's setting |
| N-b5 | Innamorati–Zuanni, *A combinatorial characterization of the Baer and the unital cone in PG(3,q²)*, J. Geom. (2020) | plane-type three-value characterisations in `PG(3,q²)`; cones over a Baer subplane or a unital | **no** — plane-type |
| N-b6 | Tallini Scafati, *Sui k-insiemi di uno spazio di Galois S_{r,q} a due soli caratteri nella dimensione d*, Rend. Lincei 60 (1976) 782–788 | the general-`d` theorem; at `d = 1` it is the paper's line-type statement (`q = s²`, `n−m = s`, `m = (s−1)²/2`) | **yes** — this is the paper's [TS72] content; `[record]` (cited through `SCOUT.md`, not re-read) |
| N-b7 | Marshall, *No set of type (2,5) with respect to lines in PG(3,9)* (Zenodo, 2026, unrefereed) | line-type, `q = 9`: non-existence, with SAT certificates | **yes** — the paper cites it as an announcement; `[record]` |
| N-b8 | Bald, *Symmetries of two-intersection sets …* (2026) — the author's own [Bal26] | line-type, `q = 9, 25, 49`: collineation exclusions by search | **yes** — `[record]` |

**Finding N-b-i.** No paper in the 2017–2026 literature constructs a line-type set of type
`(m, m+s)` in `PG(3,s²)`, and none states a parameter theorem for line-type sets beyond Tallini
Scafati's. The "open for five decades" sentence is therefore still supported — but the pass shows
*why* it needs a qualifier: a reader who knows the recent activity will read "sets of type (m,n) in
PG(3,q)" as the plane-type problem, which is where all of that activity is, and will take the
paper's sentence for a stale one.

**Wording change applied (not a numbered statement).** §1 gains one clause after "No such set is
known": that the activity of the last decade on sets of type (m,n) in PG(3,q) concerns intersection
with planes, a different count, and that for intersection with lines no non-trivial example is
known. §11 gains the same sentence as the last item of its coverage paragraph. Corollary 2.9 and
its proof are untouched.

## What this pass does not establish

- Not that the identity is absent from the unindexed literature. MathSciNet and Google Scholar
  were not reachable; a private, unindexed or unrefereed statement would still be invisible. What
  changed relative to `SCOUT.md` is that zbMATH, the full 24-record phrase set and the older PG
  literature were searched, not only arXiv and GitHub.
- Not that the 2017–2026 list is complete. zbMATH's `py:` filter catches what is indexed by its
  review year; a 2025 paper indexed in 2026 appears at its publication year, and conference
  proceedings (BICA, the Combinatorics conference volumes) are unevenly indexed.
- Not a mathematical judgement on any cited paper. Every row says what the source states; where a
  row is marked `[record]` the source was not re-opened in this pass.
