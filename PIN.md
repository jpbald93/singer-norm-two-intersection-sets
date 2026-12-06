# PIN

**Paper.** "Norms of lines and two-intersection sets invariant under the Singer subgroup of order
q − √q + 1", Josh Bald, 6 December 2026, house format, 15 pages.

**A Lean tree, partial.** `lean/` is a Lean 4 + Mathlib tree pinned at toolchain `v4.25.0` and Mathlib
`1ccd71f89cbbd82ae7d097723ce1722ca7b01c33`; it formalises the setup of §2, proves Lemma 1.5 in full,
Lemma 1.6 in the representative form for every prime power in the base, Lemma 1.7 in the case
m = 2 over odd characteristic (the quadratic-extension model, both fibre counts, and the relation
itself), and the counting step of Theorem 1.1 (the trace has exactly q^2 zeros, so s^4 over L = F_{s^2}
and s^2 over F_s; the trace-zero units number q^2 - 1 and form q + 1 classes modulo F_q^*, the line of
s^2 + 1 points), and the Fourier inversion on a finite abelian group in the form the proof of Theorem 1.1
uses (two integer-valued functions with the same character sums at every nontrivial character and the same
augmentation are equal), and instantiates it at A = E*/F_s* together with the identity that the character
of the norm image of a set is the character sum over the set — the step psi(nu(l_1)) = sum over l_1 of chi.
It proves nothing else of Theorem 1.1 itself. Its own pins, build, axiom audit
and tamper result are in `lean/PIN.md` and `lean/RECEIPT.txt`,
and `lean/COVERAGE.md` is the statement sheet. The fifteen-layer battery does not apply to the paper, and
to the tree only in part (gate, axiom audit, tamper, unused-variable check, name anchors). The pins below
identify the text, the archive and the tools that produced them.

## The author's input

| item | value |
|---|---|
| revised supplement archive, as received | `singer-norm-supplement-v2.zip`, 1575750 bytes |
| sha256 of that archive | `06646e4a6990a4b888813aa75476ff9ac4ab432fa5112f96a011b8a0faeaa049` |
| unpacked tree | `paperS-supplement/`, 63 files |
| the tree's own check | `sha256sum -c SHA256SUMS` → 63/63 OK (run at the start and again after the copy) |
| revised paper, as received | `singer-norm-paper-v2.pdf`, 340323 bytes, sha256 `bc204ce9a3d3ed9172b856454e31f30faa556daa0ff06eab2dc12cfa13e64023` |
| marked-changes PDF | `singer-norm-paper-v2-changes.pdf`, sha256 `4179537b0a9cf3bac070d2e9d5d4617a2f4ea07eb334bf37c398031cbe55ae30` |

The author's originals are in `draft/` and `supplement/` and are not modified by this run.

## The build

| item | value |
|---|---|
| source | `paper/PAPER.md`, sha256 `832065fea435a938ac25712bcbe2397fbbce8bfbc3087fade307079b1c6fde8e` |
| typeset source | `paper/paper.tex`, sha256 `4dea0e6773b16fcf84ddc016443cdb053dcb55f8cd10ad9057b29a09f1a253b5` |
| PDF | `paper/Norms of Lines and Singer-Invariant Two-Intersection Sets.pdf`, 188694 bytes, sha256 `15a17f9fbd270c632ada5d3b36678950f3cf07c0821e404cbf14e845df39a3c6` |
| build script | `paper/build_singer.py`, sha256 `124593e6ddc2ea04fa7d0cf91e4653f5e7915549638d1aff37cb10c91a3cad40` |
| format gate | `paper/check_paper_format.py`, sha256 `3ceca7b058f4b0ca077c4c69b0cc24e85681b00a9214349fe6e1ade8f6cbd5ad` |
| xelatex | XeTeX 3.141592653-2.6-0.999995 (TeX Live 2023/Debian) |
| pandoc | pandoc 3.1.3 |
| python | Python 3.12.3 |
| fonts | Latin Modern Roman / Latin Modern Sans (OTF), DejaVu Sans Mono (Scale 0.86) |

## The recomputation

| item | value |
|---|---|
| numpy | 2.5.4 |
| galois | 0.4.12 |
| highspy (HiGHS) | installed |
| gcc | 13 |
