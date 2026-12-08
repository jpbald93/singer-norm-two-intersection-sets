# PIN

**Paper.** "Norms of lines and two-intersection sets invariant under the Singer subgroup of order
q − √q + 1", Josh Bald, 7 December 2026, house format, 21 pages, 14 numbered sections plus the unnumbered Acknowledgements.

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
being the sets c l_1 -- for odd s: every declaration behind it carries `p != 2`, and B is the trace-zero
line, an arbitrary line B = b B_0 following by the group-ring shift 2A - (b B_0)^2 = b^2 (2A - B_0^2),
which is not a declaration (layer 14, L14-F2 and F3). Theorem 1.3 is partial: `Congruence.lean` has the group-ring layer of its proof
(the product `conv` with `sum_conv` and `conv_char`, `lineCount` = F = S . nu(l_1)^(-1) with
`lineCount_eq_count` and `char_lineCount`, F = mA + p^j X, the bound max{0, j-2e+2v} + (e-v) >= j/2, and
the final step `congruence_final`), and `Padic.lean` has the p-adic step at a prime (`padic_step`:
v(psi T) >= ceil(j/2), `padic_step_div`, `ceil_half_le`, and p not dividing N as `not_p_dvd_card` /
`card_coprime_p`). `ValuationZN.lean` then builds the valuation at a height-one prime of any Dedekind domain
(`heightOneVal`, multiplicative and non-negative), runs the step on it (`padic_step_dedekind`), and
proves Phi_N separable mod p when p does not divide N (`separable_cyclotomic_zmod`). `DedekindStep.lean`
then formalises Dedekind's factorisation step itself: Kummer-Dedekind gives ramification index 1 at a prime
over p when the reduction of the minimal polynomial of a generator is separable
(`ramificationIdx_eq_one_of_separable_minpoly`), the valuation is identified with that index
(`count_coe_eq_count_normalizedFactors`, `heightOneVal_eq_ramificationIdx`), and
`heightOneVal_algebraMap_eq_one_of_separable_minpoly` / `heightOneVal_eq_one_of_adjoin_eq_top` give
v_p(p) = 1 at every prime over p. `Lemma14.lean` carries the divisibility of Lemma 1.4: a finite projective
plane of order q as a structure (`Plane`), the counting identities for a point outside the set
(`sum_hit_eq_card`) and on it (`sum_hit_eq_card_add`), and `lemma14_divisibility`, n - m | q when every
line meets K in m or in n > m points and both occur. What remains is the cyclotomic identification
O_K = Z[zeta_N] for general N, which Mathlib has for prime-power levels only, the second sentence of
Lemma 1.4 (n - m = 1 forces K or its complement to be a single point), and the instantiation of the plane at
PG(2,q). The m = 2 case of Lemma 1.7 is proved at every q, over odd q in `lean/SingerNorm/HasseDavenport.lean`
and over q = 2^n in `lean/SingerNorm/HasseDavenportEven.lean`; the general m is not formalised.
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

## The battery

Layers 4–9 were run on the pinned tree on jack (2026-12-07): `~/leancheck/runall.sh singer_run --fast`
plus `gapcheck.py` for the ablation and the bridge inventory. The numbers are 274 ablation jobs with 2
hypotheses UNUSED, 446 conclusion mutants with 443 killed, 3 timeout, 0 survived, and 0 contradictory
hypothesis sets in 211 probes. The witness half of layer 5 was run the same night, without `--fast`:
129 of the 211 theorems certify that their hypotheses are inhabited, 82 do not; 85 of the original 110
were blocked by one missing instance (`GaloisField` has no `Fintype` at the pin), and 28 of those are now
closed by `Fintype.ofFinite` (`verification/galois/GALOIS_WITNESS.lean`), the remaining 57 needing a
character, an element of prescribed trace or norm, or a quotient of units. `lemma14_divisibility` carries
three hand-written mutants, all rejected. The tree is untouched at
`ed6783d`. Raw records in `verification/battery/`, the write-up in `LEAN_BATTERY.md` and
`verification/battery/SAT_REPORT.md`.

## The build

| item | value |
|---|---|
| source | `paper/PAPER.md`, sha256 `6ddc80929ef1e24a6f8d398a3f37ab272eaa37454746a1a0afb432bf128ba5be` |
| typeset source | `paper/paper.tex`, sha256 `ad9334777c2f25f57c9e1d4cdf8785224c256e49ae143a414d73539dae96063f` |
| PDF | `paper/Norms of Lines and Singer-Invariant Two-Intersection Sets.pdf`, 21 pages, 233192 bytes, sha256 `832a7a4dbaf7ed4b23287babc35443f8f3879361cb10ec3d0185da2c982de570` |
| build script | `paper/build_singer.py`, sha256 `794cbc5c207a4ef7946816d0c5bba4cf83505c7a1937e1893f08781f3d5931cc` |
| format gate | `paper/check_paper_format.py`, sha256 `77d7efeee6abd1fea57c4f2d7e86e9ef3bb0ebc411a445a1791f0fa33418e24d` |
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
