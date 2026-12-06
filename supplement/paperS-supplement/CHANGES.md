# Changes in v2 (5 December 2026)

The original v1 files are kept unchanged in `backup/` next to this folder.
`singer-norm-paper-v2-changes.pdf` marks every change: additions in blue, deletions in red.

## Corrections

- **Corollary 1.4.** As stated, the corollary was false, because trivial examples are fixed by g: the
  plane π₀ has type (1, p²+1) and the fixed point has type (0, 1). It now reads "p an odd prime … no set of
  type (m, m+p)". A sentence after it explains why the condition is needed. The proof states its
  hypotheses (p odd, K non-trivial); for p = 2 the old proof failed, since r = 3 divides q − 1. The
  abstract now says "s an odd prime".
- **Lemma 4.1 / Theorem 1.2.** Lemma 4.1 gives n − m ∈ {1, p, p²}, but the proof only treated {p, p²}.
  Lemma 4.1 now also proves that a set of type (m, m+1) is a point or the complement of a point. The proof
  of Theorem 1.2 uses this to exclude n − m = 1, because neither set is a union of H-orbits.
- **Theorem 1.2, converse.** The proof now shows directly that ν⁻¹(aB) is the set of isotropic points of
  a non-degenerate Hermitian form, instead of citing Cossidente–Ebert–Korchmáros [CEK00]. The
  "strengthens CEK" claim is therefore no longer circular, and Theorem 1.2 gives an independent proof of
  their characterisation for PG(2,p²). This is said after Theorem 1.2 and in the abstract.
- **Lemma 4.2, case c = 1.** Added the step showing why some line lies in S: otherwise
  (p+1)|S| = p²+p+1, which is impossible.
- **§4.** The coefficient of ν(c)^{−1} in F is now the coefficient of ν(c), as the paper's own convention
  in §2 requires.
- **Lemma 6.1.** "every line aB^{(−1)} of PG(2,s)" is now "every translate aB^{(−1)}", since these
  translates are not lines.
- **§5, first paragraph.** It now says that the Tallini Scafati parameters apply to non-trivial sets, and
  lists the trivial examples.

## New material

- **Remark 4.3(4) and §7.** Theorem 1.2 does not extend to all prime powers. For s = 4 an exhaustive search
  gives 48 H-invariant two-intersection sets:
  - the 21 lines and their 21 complements;
  - the 3 orbits of the index-3 Singer subgroup (91 points, type (3,7) in PG(2,16));
  - the complements of those 3 orbits (type (10,14)).

  For s = 16 these orbits have type (75,91). They are consistent with Theorem 1.3. The first question in §7
  is reformulated accordingly. The abstract and the text after Theorem 1.2 mention this.
- **Remark 3.1(4).** Theorem 1.1 implies B·B ≤ 2. So the lines yB form a dual oval and ν(ℓ₁) = B^[2] + 2Y
  for every s. For odd s this is the conic description; for even s, B^[2] = B, so the image of a line is a
  line counted once plus s(s−1)/2 points counted twice. The abstract and the text after Theorem 1.1 mention
  this.
- **Remark 3.1(3).** With one primitive element (u = w^{s³+1}) the identity holds with a = 1. This was
  checked for s ∈ {2,3,4,5,7,8,9,11,16}.
- **Remark 4.3(1).** The H-invariant Hermitian curves form a 2-dimensional linear system. This is compared
  with the model of PG(2,q) in [CEK01], which is cited in the related-work paragraph.
- **Remark 4.3(2).** A brute-force search over all 2^31 subsets confirms the 62 sets for p = 5. The note
  also says why the mod-5 search was enough.
- **Proposition 1.5, proof.** New paragraph "Independent re-computation":
  - separately generated data;
  - meet-in-the-middle enumeration, again 12090 vectors in 314 orbits;
  - all 314 lifts infeasible with the MIP solver HiGHS, with a unital control;
  - a note that no infeasibility certificates are produced.

  The CaDiCaL sentence was adjusted.

## Minor

- Theorem 1.1: a ∈ F*_{s³}/F*_s, not F*_{s³}.
- [FMX16]: added volume and pages (J. Algebraic Combin. 43 (2016) 851–875). Added [CEK01]
  (J. Algebraic Combin. 14 (2001) 119–125).
- Section titles with mathematics use \texorpdfstring, so the PDF bookmarks build without warnings.
- Date "Revised draft, 5 December 2026"; the acknowledgement also covers the revision.

## Supplement

- `code/`: the docstrings of `classify_H.py`, `lift81b.py` and `proj_mod9.py` now use the paper's numbering
  (Theorems 1.2 and 1.3) instead of "Theorem A/A′/C". `classify_H.py` notes why the mod-p search suffices.
  No code was changed.
- New folder `check/`, which holds the independent re-computation behind the new statements, with logs.
  See `check/README.md`.
- `README.md` describes `check/`. `SHA256SUMS` was regenerated.
