# SCOUT — Norms of lines and two-intersection sets invariant under the Singer subgroup of order q − √q + 1

**Timing disclosure.** The claim sheet is `GATE.md`; it was committed to disk at 03:35 UTC on
6 December 2026, after the first five API batches (03:31–03:35). The rows are the paper's numbered
statements and were not changed by anything the search returned. No Lean file of ours exists.

**Universe.** Nine source classes were queried, in this order, for the object (unions of orbits of the
subgroup of order q−√q+1 of a Singer group, two-intersection sets, the norm map on a line) and for each
named result. Raw responses are kept verbatim in `scout/raw/`. Queries are logged with their hit counts.

## 1. The log, in the order the checks ran

| # | class | query | hits | kept as |
|---|---|---|---|---|
| 1 | arXiv | `all:"two-intersection sets"` | 8 | `arxiv_df7274.xml` |
| 2 | arXiv | `all:Singer AND all:"two-intersection"` | 0 | `arxiv_13247f.xml` |
| 3 | arXiv | `all:"three-valued Gauss periods"` | 3 | `arxiv_4be128.xml` |
| 4 | arXiv | `all:"Hermitian unital"` | 18 | `arxiv_a3108c.xml` |
| 5 | arXiv | `all:"Singer subgroup"` | 3 | `arxiv_2e74cf.xml` |
| 6 | arXiv | `all:"unions of orbits" AND all:"intersection numbers"` | 0 | `arxiv_1af2d3.xml` |
| 7 | arXiv | `all:"difference set" AND all:Singer AND all:norm` | 4 | `arxiv_92f04b.xml` |
| 8 | zbMATH | `two-intersection set` | 49 (of 49) | `zb_twoint.json` |
| 9 | zbMATH | `Singer subgroup two-intersection` | 0 (404) | `zb_singer_twoint.json` |
| 10 | zbMATH | `Hermitian unital characterization Singer` | 0 (404) | `zb_herm_unital.json` |
| 11 | zbMATH | `sets of type (m,m+q) PG(3,q)` — free-text, fuzzy | 75, first 30 read | `zb_e1a175.json` |
| 12 | zbMATH | three further multi-term queries (union of orbits; Singer projection; order q−√q+1 collineation) | 0 | `zb_d9ff1a.json`, `zb_b8fa41.json`, `zb_bf1a80.json` |
| 13 | Crossref | bibliographic: *Norms of lines two-intersection sets Singer* | 2 228 265 (ranked, top 20 read) | `cr_norms.json` |
| 14 | Crossref | bibliographic: *union of orbits Singer subgroup intersection numbers* | 0 returned | `cr_orbits.json` |
| 15 | Semantic Scholar | `two-intersection sets Singer subgroup` | rate-limited (429) | `s2_twoint.json` |
| 16 | Semantic Scholar | `three-valued Gauss periods` | rate-limited (429) | `s2_gauss.json` |
| 17 | Zenodo | `"two-intersection"` | 10 | `zen_twoint.json` |
| 18 | Zenodo | `Singer AND "intersection numbers"` | 5 | `zen_singer.json` |
| 19 | Hexagon | `two-intersection` | 0 | `hexagon_twoint.json` |
| 20 | GitHub code | `"two-intersection"` — `language:Lean` and unfiltered | 0 | shell log |
| 21 | GitHub code | `"Hermitian unital"` — `language:Lean` | 0 | shell log |
| 22 | GitHub code | `"unital" AND "projective plane"` — `language:Lean` | 0 | shell log |
| 23 | atlas-lean | `"two-intersection"` in `facebookresearch/atlas-lean` | 0 | shell log |
| 24 | Mathlib | searched through GitHub code search (no local pin in this run: there is no Lean tree to pin) | 0 | shell log |
| 25 | ProofAtlas | `sitemap.xml`, 752 pages, grep for unital / Hermitian / two-intersection / Singer | 1 page, unrelated (an L²-Betti conjecture) | `proofatlas_sitemap.xml` |
| 26 | web | *Coykendall Dover Sets with few intersection numbers from Singer subgroup orbits* | 7 substantive | shell log |
| 27 | web | *"internal points of a conic" Singer subgroup norm image of a line PG(2,q²)* | 6 substantive (André/Baer-plane conics) | shell log |
| 28 | GitHub API | `LeeMarshall1113/pg39-type25` | exists, last push 2026-11-23, 0 stars | `marshall_repo.json` |
| 29 | MaRDI/zbMATH review | review of [CD01] read in full | 1 | quoted below |

## 2. Competitor reads

**[CD01] Coykendall–Dover, *Sets with few intersection numbers from Singer subgroup orbits*, European J.
Combin. 22 (2001) 455–464.** Closed; read through the zbMATH/MaRDI review: "the authors investigate
certain sets with few intersection numbers, namely Singer subgroup orbits. By a detailed algebraic and
geometric analysis they show that the system analyzed in A. E. Brouwer [Eur. J. Comb. 1, 39–41 (1980)]
can actually get three distinct solutions for q = p^{2n}, p prime and q ≡ 1 (mod 3). From a geometric
point of view, they introduce a particular incidence structure whose points are complete arcs of PG(2,q)
and whose blocks are classical unitals with inclusion as incidence. This incidence structure turns out to
be isomorphic to PG(2,√q) and represents the main tool of their investigation." This is the same quotient
model and the same index-3 examples the paper uses in Remark 4.3(4); the paper cites [CD01] there and in
the Related-work paragraph. It is not a classification of all H-invariant two-intersection sets, so F10
survives; F14 is `EXISTS-PARTIAL`.

**Brouwer (1980), Eur. J. Comb. 1, 39–41.** The source of the index-3 construction, cited through [CD01].

**[CEK00] Cossidente–Ebert–Korchmáros, Arch. Math. 74 (2000) 1–5.** Characterises the unital fixed by H as
classical. F11 is therefore `EXISTS-PARTIAL`: only the independence of the paper's proof is new.

**[CEK01] Cossidente–Ebert–Korchmáros, J. Algebraic Combin. 14 (2001) 119–125.** Models PG(2,q) by a
2-dimensional linear system of Hermitian curves of PG(2,q²). Remark 4.3(1) is the H-analogue of it, and
the paper says so; F12 is `EXISTS-FULL`.

**[FMX16] Feng–Momihara–Xiang, J. Algebraic Combin. 43 (2016) 851–875** and **[Mom17] Momihara,
arXiv:1705.07623.** The three-valued Gauss periods of index s²+s+1 of F_{s⁶}, with the three values and
their classes; the paper states the values as theirs (Remark 4.3(2)). Neither identifies the classes as a
conic and its external/internal points, nor states the identity with B·B. F4/F5 are `NONE-FOUND` for the
identity, `EXISTS-PARTIAL` for the values.

**[Mar26] Marshall, `github.com/LeeMarshall1113/pg39-type25` v1.0.1, doi:10.5281/zenodo.24451165.**
Unrefereed computer-assisted non-existence proof for q=9; the repository exists (last push 2026-11-23)
and the paper cites it as "(not peer reviewed)". F21 is `EXISTS-PARTIAL`.

**The 2017–2026 literature on sets of type (m,n) in PG(3,q).** zbMATH returns *On sets of type (m,m+q)₂ in
PG(3,q)* (2017), *On standard two-intersection sets in PG(r,q)* (2018), *A note on sets of type (3,n) in
PG(3,q)* (2023), *Sets of type (q+3,n) in PG(3,q)* (2025) and *On sets of type (m,q−1) in PG(3,q)* (2026).
Titles only; the subscript 2 in the 2017 title means "with respect to planes", and the others concern
types outside the Tallini Scafati range n−m=s. None was read in full, and one of them containing a
non-trivial example of type (m,m+s) would defeat F21 and the motivation of Corollary 2.9. This is the
largest single gap of the search and is recorded as such.

## 3. Verdicts

The 22 rows, their verdicts, their locators and the consequences are in `GATE.md`. Totals: 6
`EXISTS-FULL` (all lemmas or results the paper does not claim), 4 `EXISTS-PARTIAL` with a named gap, 12
`NONE-FOUND`.

## 4. Gaps of this search

- MathSciNet and Google Scholar were not reachable (no subscription, no API). Semantic Scholar
  rate-limited both queries; Crossref returns millions of ranked rows and only the top twenty were read.
- zbMATH's free-text search is fuzzy: three multi-term queries returned nothing or unrelated items, and
  the `sets of type` query returned a mixture of geometry and unrelated analysis.
- [CD01], Brouwer (1980), [CEK00], [CEK01] and the 2017–2026 PG(3,q) papers were read at
  review/abstract/title level, not in full text.
- The formalisation sweep is a code-search sweep, not a pinned-tree sweep: there is no Lean tree in this
  run. ProofAtlas was checked through its sitemap only, not through page bodies.
- **"Not found" is not a proof of absence.** A private, unindexed or unrefereed statement of F4, F5, F8,
  F10, F15 or F16 would be invisible here.

## 5. What the paper may claim, and what it may not

**May claim.** The identity ν(ℓ)=a(2A−B·B) and its conic-with-internal-points reading, in both parities
(F4–F6); the classification of *all* H-invariant two-intersection sets for p prime (F10), as a
strengthening of [CEK00] whose theorem it reproves independently (F11); the congruence (F8); the
collineation exclusions (F15, F16) with the s=9 computation (F18); the dual-set lemma (F17); and the
exhaustive enumerations for p≤5 and s=4 (F13, F14).

**May not claim.** The multiplicity values (three-valued Gauss periods, [FMX16], [Mom17]); the unital
characterisation itself ([CEK00]); the Hermitian-curve model ([CEK01]); the index-3 examples ([CD01],
Brouwer); that q=9 is open ([Mar26], unrefereed); any machine or formal verification; any peer review;
and priority over [Bal26] for the p=3 and p=7 exclusions, where only the proofs are new.
