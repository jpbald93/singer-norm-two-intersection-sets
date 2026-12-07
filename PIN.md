# PIN

**Paper.** "Norms of lines and two-intersection sets invariant under the Singer subgroup of order
q − √q + 1", Josh Bald, 6 December 2026, house format, 16 pages.

**A Lean tree, partial.** `lean/` is a Lean 4 + Mathlib tree pinned at toolchain `v4.25.0` and Mathlib
`1ccd71f89cbbd82ae7d097723ce1722ca7b01c33`; it formalises the setup of §2, proves Lemma 1.5 in full,
Lemma 1.6 in the representative form for every prime power in the base, Lemma 1.7 in the case
m = 2 over odd characteristic (the quadratic-extension model, both fibre counts, and the relation
itself), and the counting step of Theorem 1.1 (the trace has exactly q^2 zeros, so s^4 over L = F_{s^2}
and s^2 over F_s; the trace-zero units number q^2 - 1 and form q + 1 classes modulo F_q^*, the line of
s^2 + 1 points), and the Fourier inversion on a finite abelian group in the form the proof of Theorem 1.1
uses (two integer-valued functions with the same character sums at every nontrivial character and the same
augmentation are equal), instantiates it at A = E*/F_s* together with the identity that the character
of the norm image of a set is the character sum over the set — the step psi(nu(l_1)) = sum over l_1 of chi —
and, since 6 December, the coefficient side of the identity: B.B and 2A - B.B as coefficient functions on a
finite abelian group, their augmentations |B|^2 and 2|A| - |B|^2, their character sums psi(B)^2 and
-psi(B)^2, the statement that those two invariants determine 2A - B.B, the line B of PG(2,s) at K = F_{s^3}
with its s+1 points, and the augmentation 2(s^2+s+1) - (s+1)^2 = s^2+1 of the paper's element. Since the
same day it also proves the character transport (Transport.lean): chi_E = chi_K o N as a multiplicative
character of E, nontrivial because the norm is onto K and trivial on F_{s^2}^*, psi_E = psi o Tr_{E/K}, the
matching of the additive characters through the trace chain Tr_{K/F}(Tr_{E/K} x) = Tr_{B/F}(Tr_{E/B} x), and
g_E = -g_K^2 at the quadratic extension E/K, so that line_sum_identity_transport gives the line-sum identity
with no character hypotheses left. (In the course of that, the hypothesis of Singer's lemma was corrected:
the equation psi (tr3 x) = psi x is not "psi factors through the trace" and made the lemma vacuous in odd
characteristic; it is now the character of the subfield composed with the trace, which is what the proof
uses and what the paper's sentence says.) Since 7 December it also carries the norm image across:
`TransportLine.lean` gives the coefficient function of nu(l_1) on K*/F_s* (character sums -(psi(B))^2,
augmentation s^2+1) and identifies it with 2A - B.B by Fourier inversion; `TransportGeneral.lean` gives a
general line c l_1: the fibre count of nu(c l_1) is the shift of that function by the class of nu(c)
(`mulShift`, with `sum_mulShift` and `mulShift_char`, and `normClass_mul` for the multiplicativity of the
norm class), so nu(c l_1) = nu(c)(2A - B.B). That is Theorem 1.1 for every line, the lines of PG(2,s^2)
being the sets c l_1. Theorem 1.3 is partial: `Congruence.lean` has the group-ring layer of its proof
(the product `conv` with `sum_conv` and `conv_char`, `lineCount` = F = S . nu(l_1)^(-1) with
`lineCount_eq_count` and `char_lineCount`, F = mA + p^j X, the bound max{0, j-2e+2v} + (e-v) >= j/2, and
the final step `congruence_final`), and `Padic.lean` has the p-adic step at a prime (`padic_step`:
v(psi T) >= ceil(j/2), `padic_step_div`, `ceil_half_le`, and p not dividing N as `not_p_dvd_card` /
`card_coprime_p`). What remains is the construction of that valuation for Z[zeta_N] (unramified p; Mathlib
covers only p | n) and Lemma 1.4's n - m | q. The m = 2 case of Lemma 1.7 is over odd q only.
Its own pins, build, axiom audit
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
| source | `paper/PAPER.md`, sha256 `301586f7a2be27fe9161e81cdce494f9465a14f7da1433c1272b3579a5004f7f` |
| typeset source | `paper/paper.tex`, sha256 `525169dde70cd6e2f76ab2075e08e0cf8977e114ff59886df30d6519177b1543` |
| PDF | `paper/Norms of Lines and Singer-Invariant Two-Intersection Sets.pdf`, 198345 bytes, sha256 `ddbf5d13a91bb8b6307fc8b6ff2ba52681883365c7b7e1a316dab1215f3e80e2` |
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
