# CHANGE LOG

## 1. What the author's v2 changed (from the author's `CHANGES.md`, 5 December 2026)

*Corrections.* Corollary 1.4 was false as stated (trivial examples — the plane π₀ of type (1,p²+1) and
the fixed point of type (0,1) — are fixed by g); it now excludes sets of type (m, m+p) and carries a
sentence explaining the condition, and the abstract says "s an odd prime". Lemma 4.1 now also proves that
a set of type (m,m+1) is a point or the complement of a point, and Theorem 1.2 uses that to exclude
n−m=1. The converse in Theorem 1.2 now exhibits the Hermitian form directly instead of citing
Cossidente–Ebert–Korchmáros, so the "strengthens CEK" claim is no longer circular. Lemma 4.2 (case c=1)
gained the step that some line lies in S; §4's coefficient of ν(c)^{−1} became the coefficient of ν(c);
Lemma 6.1 says "every translate" rather than "every line"; §5's first paragraph names the trivial sets.

*New material.* Remark 4.3(4) and §7: exhaustive search for s=4 (48 H-invariant two-intersection sets:
21 lines and their complements, 3 orbits of the index-3 Singer subgroup of type (3,7), 3 complements of
type (10,14)), and the type (75,91) for s=16. Remark 3.1(4): B·B ≤ 2, the dual oval, and the even-s form.
Remark 3.1(3): the identity with a=1 for s ∈ {2,3,4,5,7,8,9,11,16}. Remark 4.3(1): the 2-dimensional
linear system and its comparison with [CEK01]. Remark 4.3(2): the 2^31 brute-force check for p=5.
Proposition 1.5: the "Independent re-computation" paragraph, and the CaDiCaL sentence adjusted.

*Minor.* Theorem 1.1's hypothesis a ∈ F*_{s³}/F*_s; [FMX16] volume and pages; [CEK01] added; section
titles with mathematics use \texorpdfstring; date "Revised draft, 5 December 2026".

*Supplement.* Code docstrings now use the paper's numbering; new `check/` folder (independent
re-computation) with logs; README describes it; SHA256SUMS regenerated (63 files).

## 2. What this run changed (house format, and two review corrections)

**2a. The two corrections taken from the pre-review.**

1. *Proof of the congruence (Theorem 2.5).* The v2 text derived T(a) ≡ |S| (mod p^f) from
   N·T(a) ≡ |S|(s+1) (mod p^f) with the words "as N ≡ s+1 ≡ 1 (mod p)". That congruence modulo p does not
   justify a division modulo p^f. The proof now says: by Lemma 2.6, p^j divides q = p^{2e}, so j ≤ 2e and
   f = ⌈j/2⌉ ≤ e; hence s² ≡ 0 (mod p^f), N ≡ s+1 (mod p^f) and p ∤ N, so division by N is valid. The
   conclusion is unchanged; only the justification was missing. (Reviewer P6, MINOR.)
2. *The s=9 consequence (end of the proof of Proposition 2.11).* "73 ∤ 2" is the argument for q = p², not
   for q = 81, where |Aut(F_81)| = 4; the sentence now reads "73 ∤ 4 = |Aut(F_81)|". The conclusion is
   unchanged. (Reviewer P9, MINOR.)

**2b. Presentation, house format.** The paper was rebuilt as `paper/PAPER.md` → `paper.tex` → PDF in the
house preamble (11pt article, 1in, xelatex with Latin Modern, booktabs/longtable/fvextra/hyperref, no
version token, date only). Sections were cut to the house spine — thirteen numbered sections from
Introduction to Data, code and reproducibility, with Acknowledgements and use of AI unnumbered — the main
statements were given names (Theorem 2.4 *the norm image of a line*, 2.5 *the congruence*, 2.8 *the
classification*, Corollary 2.9, Lemma 2.10, Proposition 2.11) and numbered by LaTeX, the abstract was
shortened to 238 words, and three sections were written for this build: *Verification* (what was checked,
by whom, and what was not), *Prior art and what is new* (the gate's two lists in prose, with the priority
sentence), and *Limits and open cases* (the solver-certificate limit, the finite range of the
enumeration, and the search gaps). *What is not claimed* was added to the introduction.

**2c. What was not changed.** The mathematics of the author's v2 is unchanged apart from 2a; the
supplementary archive is included byte-identical (`supplement/SHA256SUMS` verifies, 63 files); no sentence
claims formal verification, a Lean development or peer review; and the hand-check clause is absent
because the author has not confirmed a hand check for this paper.

## 3. What the second review round changed

The fresh read (GPT-6.2) found a source the novelty gate had missed and eleven points in all; the
dispositions are in `REVIEW_TRIAGE.md` §3b. What changed in the text:

- **The identity's credit.** [FMX16, §4.1] already contains the group-ring identity
  $g_{E,N}=-(sB-\Z_N)^2$ and the reading of the $0,1,2$ pattern through a conic, and the period of a class
  is $s^2\nu(\ell_1)(a)-M$. The introduction, Remark 4.1(2) and the prior-art section now say so, and the
  paper claims the norm interpretation, the conic $B^{[2]}$ with its external points counted twice, the
  even-$s$ form and the consequences — not the identity itself. The gate is amended accordingly.
- **The index-3 parameters** are no longer claimed as new: the types $(3,7)$, $(10,14)$ and $(75,91)$ are
  parameters of [CD01]'s and Brouwer's known orbits; the exhaustive count for $s=4$ remains new.
- **The order-7 and order-43 exclusions** of [Bal26] are described as recovered by new proofs, not as new
  exclusions.
- **Machine-verification wording.** "We verified Theorem 2.8 by exhaustive computation" became a numerical
  check at three primes; "infeasible" became "CP-SAT/HiGHS report infeasible"; the verification section was
  retitled "Verification of the computations" and rewritten to say what is a finite check and what is not.
- **The projection.** The proof of Proposition 2.11 now says that the enumeration keeps the vectors
  satisfying the full bound $224\le\ldots\le287$ for every translate, and that the congruences alone leave
  more.
- **Small corrections.** The even-$s$ remark now says the image of $\ell_1$ (not of every line) is $B+2Y$;
  the tested values $s\in\{2,3,4,5,7,8,9,11,16\}$ are listed in the data section; the review paragraph no
  longer claims a categorical guarantee about dispositions.

## 4. The author's decisions (6 December 2026)

The house-format text is set to the reframing of §3 — that the identity ν(ℓ)=a(2PG(2,s)−B·B) is
[FMX16, §4.1]'s in Gauss-sum form, and that the paper claims the norm interpretation, the conic B^[2] with
its external points counted twice, the even-s form and the consequences. He accepts that reframing as it
stands, in his DM of 2026-12-06T19:00Z, message 15553597, "I accept your suggestions". That message is the only record of his assent relied on anywhere in this deposit; it
also gives the other decisions the brief reserved to him:

- **repository name:** `singer-norm-two-intersection-sets`;
- **licence pair:** the house pair — CC BY 4.0 for the paper and the records, Apache 2.0 for the code;
- **push:** authorised, once this review round (Opus 5.5, task #27) has been triaged and applied and the
  records no longer attribute to him any acceptance that message does not cover;
- **hand check:** *not* covered by that message — it was open then; he confirmed it later (id 15561382, §18).

## 5. Round 3: full-paper reviews, and the Lean tree (6 December 2026)

This round ran two further reviews of the whole text, by Astra and by Opus 5.5, and applied the
corrections. They were part of the pipeline's own review stage, not a request of the author's, and no
formalisation of Theorems 1.1 and 1.3 was asked for at this point; the Lean work of §§6–17 was done later,
on his successive instructions in the task thread ("Finish |H| next", "Start on Theorem 1.1", …). Astra
reported and its three findings are applied below; Opus 5.5 did not report (two attempts, and the gap is
recorded in `REVIEW_TRIAGE.md` §4).

*Text changes made in this round.*

1. The abstract and §1 now restrict the independent proof of [CEK00]'s characterisation to the planes
   `PG(2,p^2)` with `p` prime. The necessity argument uses the prime-plane lemma; the Hermitian-form
   argument in the proof of Theorem 1.2 gives the converse only, so the unrestricted sentence claimed
   more than the paper proves. (Reported by Astra, MAJOR.)
2. Lemma 1.6 (the dual set) now defines `F = S·ν(ℓ_1)^(-1)` in its statement; `F` was defined only in
   §5, after the lemma. (Astra, MINOR.)
3. §12 no longer asks whether every `H`-invariant two-intersection set is of the kinds listed for
   `s = 4` and `s = 16`. At `s = 9` the subgroup of index `7` has an orbit of `73·13 = 949` points of
   type `(4,13)`, which the section now states, with the computation projected to `Z_7`
   (`b_0 = 4`, `b_1 = 1`, projections `(4,13,…,13)`) and the reference [DGM+08, Table 1], where the
   parameters appear. The general question is now to classify all `H`-invariant two-intersection sets.
   (Astra, MAJOR; the numbers were verified for this run against the author's `D81.pkl`, giving the two
   values `4` and `13` on `949` points.)
4. §1 and §12 now describe the Lean tree in `lean/`: what it formalises (part of the setup of §2),
   what it does not (Theorems 1.1 and 1.3), and that no theorem of the paper is machine-checked. The
   claim is scoped to the tree's coverage table.

*The Lean tree.* `lean/` is a Lean 4 + Mathlib development, pinned at toolchain `v4.25.0` and Mathlib
`1ccd71f8`, that formalises the units of `F_s`, `F_{s^2}`, `F_{s^3}` inside `F_{s^6}`, the norm
`x ↦ x^(s^3+1)`, its constancy on `F_{s^2}`-cosets modulo `F_s`, the induced homomorphism `G → A` and
its kernel `H`. It builds clean, its fourteen declarations use only `[propext, Classical.choice,
Quot.sound]`, and five planted defects are rejected. It proves no theorem of the paper; `COVERAGE.md`
records that statement by statement.

## 6. Lean, stage 2 (6 December 2026)

At the author's instruction the build continued past the setup. Added: `mem_fibre_iff`, the statement that
the fibre of `ν` over the class of `x` is exactly the coset `x·H` — the second half of Lemma 1.5 — proved
without any cardinality hypothesis, by the standard group argument (`ν z = ν x` iff `x⁻¹z ∈ ker`). The tree
is now fifteen declarations; the gate, the axiom audit (all on `[propext, Classical.choice, Quot.sound]`)
and the five-defect tamper test all pass unchanged, with zero warnings.

What remains for Lemma 1.5 is the count `|H| = s²−s+1`, which needs `|F_{s^k}^*| = s^k−1` for `k = 1,2,3` —
the fixed points of `x ↦ x^{s^k}` in `F_{s^6}` being the intermediate fields — and then the surjectivity of
`ν`. That is the next piece; Theorems 1.1 and 1.3 are still not formalised, and the paper says so.

## 7. Round 4: Opus 5.5's review (6 December 2026)

Opus 5.5's report arrived after the round-3 hand-back (two earlier attempts had stalled; the third posted).
Nine of its ten findings were applied or already fixed, one was rejected with the archive's logs as
evidence; the row-by-row record is `REVIEW_TRIAGE.md` §6.

*Text changes.* The abstract now qualifies "open for five decades" with the announced `q=9` exclusion, and
its list of exceptions becomes `s = 4, 16, 25, 64`; §1.1 and §11 align their descriptions of [Bal26]; §1.2
says "reported infeasible … no solver certificate is supplied" instead of stating infeasibility as fact and
correctly names the second CP-SAT model; §1.3 and the acknowledgements start the hand-proved range at §3;
Remark 6.1(3) is weakened to "give no contradiction"; Remark 6.1(4) and §12 record the index-3 examples at
`s=25` and `s=64` and the three-valued cases at `s=7` and `s=13`; §9 describes the modular `p=5` search in
`classify_H.py`; §10 says all 314 lift problems completed in the re-run.

*The new mathematical content.* The `s=25` and `s=64` types were recomputed for this deposit from
`D = 2A − B·B`, built with the paper's own trace construction in `GF(p^{3e})`, and checked against the
congruence (`217 ≡ 7, 12 mod 5`; `1387 ≡ 19, 27 mod 8`), with `s=4` and `s=16` reproducing the known
`(3,7)` and `(75,91)` as controls and `s=7`, `s=13` giving the three-valued `(13,16,21)` and `(49,57,64)`.

## 8. Lean, stage 3: the cardinalities (6 December 2026)

The `|H| = s²−s+1` step needed the number of `n`-th roots of unity in a finite field's unit group, which
Mathlib does not have (only `IsCyclic.card_pow_eq_one_le`). Three declarations were added:

* `card_pow_eq_one_eq_gcd` — in a cyclic group the solutions of `x^n = 1` number `gcd n |G|`, by counting
  the elements of each order (`IsCyclic.card_orderOf_eq_totient`) and summing totients;
* `card_roots` — the same for `E^*`, giving `gcd n (s^6−1)`;
* `card_unitsPow` — `|F_{s^k}^*| = s^k−1` for `k | 6`, the three field cardinalities the count needs.

The tree is now nineteen declarations, gate and tamper unchanged, all declarations on the three standard
axioms. `|H|` itself is still open: what remains is the quotient-cardinality identity
`|H| · |F_{s^2}^*| = |P|` for the preimage `P` of `F_s` under `ν` — i.e. `|P| = gcd((s³+1)(s−1), s^6−1)
= (s³+1)(s−1)` and `(s²−1)(s²−s+1) = (s³+1)(s−1)` — together with surjectivity of `ν` onto `F_{s^3}^*`.

## 9. Lean, stage 4: `|H| = s²−s+1` proved (6 December 2026)

The count is done. Added to the tree: `P`, the preimage of `F_s^*` under the norm; `card_P`, which shows
`|P| = gcd((s³+1)(s−1), s⁶−1) = (s³+1)(s−1)` by identifying `P` with the roots of `x^((s³+1)(s−1)) = 1`
and applying the root count; `card_H_mul`, the first-isomorphism-theorem identity `|P| = |H|·|F_{s²}^*|`
for the map `P → E^*/L^*`; and `card_H`, which cancels `s²−1` and proves `Nat.card H = s²−s+1` for
`s ≥ 2`.

**Lemma 1.5 is now formalised in full** — the induced homomorphism, its kernel `H`, the fibres, and the
order of `H`. The tree is twenty-seven declarations, gate PASS, all on `[propext, Classical.choice,
Quot.sound]`, tamper 5/5, one lint warning.

Because a theorem is now machine-checked, the paper's wording changed: §1 and §10 say that Lemma 1.5 is
proved in the Lean tree and that, apart from it, no theorem of the paper is machine-checked. The format
gate still passes (the claim is scoped to the tree and points at `lean/COVERAGE.md`).

## 10. Lean, stage 5: Lemma 1.6 (Singer's lemma) (6 December 2026)

Josh picked "Start on Theorem 1.1" on the stage-4 hand-back. Theorem 1.1 itself needs general
multiplicative-character Gauss sums and the Hasse–Davenport relation; Mathlib has neither. What can be
built without them is the first analytic input of its proof, Lemma 1.6.

Added to the tree, in a new file `lean/SingerNorm/Singer.lean`:

- `tr3`, the relative trace `F_{s^6} → F_{s^2}` as `x + x^q + x^(q²)`, `q = p^(2e)`, with `tr3_add`;
- `Kset`/`Kadd`, the subfield `F_{s^2}` as a set of fixed points and as an `AddSubgroup`, with
  `add_mem_Kset`, `mul_mem_Kset`, `inv_mem_Kset`, `neg_mem_Kset`;
- `card_Kset`, the count `|F_{s^2}| = p^{2e}`, obtained by splitting off `0` and applying the existing
  `card_unitsPow` to the units;
- `tr3_mem_Kset` and `tr3_mul` (`tr3 (c·x) = c·tr3 x` for `c` in the subfield);
- `gauss`, and `singer_sum`.

`singer_sum` is Lemma 1.6 in the representative form: for `χ` a nontrivial multiplicative character of
`F_{s^6}` trivial on `F_{s^2}^*`, and `ψ` an additive character that factors through the trace and is
nontrivial on `F_{s^2}`,

  `∑_{x : tr3 x = 0} χ x  =  ((q−1)/q) · ∑_x χ x ψ x`.

The proof is the paper's: orthogonality of `ψ` over the additive group of the subfield, the substitution
`x ↦ c x`, and `χ(c) = 1` on the subfield. It does **not** cover the division by `q−1` that turns the
element sum into the sum over the line `D = E^*/K^*`, nor the Hasse–Davenport relation (Lemma 1.7), nor
the Fourier inversion; so Theorem 1.1 is still not formalised and the paper does not claim it.

**What the paper now says.** §1 and §10 say that Lemma 1.5 is proved in the tree and that Lemma 1.6 is
proved in the representative form in which Theorem 1.1's proof uses it, and that, apart from those two
statements, nothing in the paper is machine-checked. The counts in §10 changed from twenty-seven to
forty-seven declarations and from five to seven planted defects; the format gate still reports 0 fails.

The tree is forty-seven declarations, gate PASS, all on `[propext, Classical.choice, Quot.sound]`, tamper
7/7 (two new defects: a wrong trace exponent and a wrong normalising factor in `singer_sum`), ten
unused-section-variable lint warnings in the new file and one in `Basic.lean`, no errors.

## 11. Lean, Lemma 1.7: scoped, not proved (6 December 2026)

Josh picked "Continue to Lemma 1.7". It is not formalised, and this entry records why rather than
pretending otherwise.

What Mathlib has at the pin: `gaussSum`, `gaussSum_mul`, `gaussSum_mul_gaussSum_eq_card` (so `|g|² = |R|`),
`gaussSum_sq` for the quadratic character, and `quadraticChar_card_sqrts`. What it does not have is any
relation between `g(χ∘N)` and `g(χ)` — `grep -r "Davenport\|Hasse" Mathlib/NumberTheory/` is empty — and
no Jacobi sums at all.

`records/LEAN_L17_SCOPE.md` gives the elementary proof of the `m = 2` case in full (the fibre count
`#{x : Tr x = u, N x = t} = 1 − χ₂(u²−4t)`, the matching count for `g_K²` with `1 + χ₂`, and the sign that
falls out), checked against a hand computation at `q = 3`, and decomposes it into four Lean lemmas. The
blocker is the second: the tree works entirely inside `E` and never forms `K` as a field, so the quadratic
extension model (`Subfield E`, `finrank = 2`, the criterion `δ^q = −δ ↔ δ ∉ K`) has to be built first.
Estimated 400–600 lines, two sessions.

The tree is unchanged: 47 declarations, gate PASS, tamper 7/7. The paper is unchanged, because its claim was
already exactly right: Lemma 1.7 is not formalised and Theorem 1.1 is not machine-checked.

## 12. Lean: the quadratic-extension model built (6 December 2026)

Josh picked "Build the extension model". Built, cheaper than estimated: the `Algebra ↥Ksub E` route was
avoided entirely, so the model is done inside `E` with the subfield as a `Subfield E`.

New file `lean/SingerNorm/HasseDavenport.lean`:

- `Ksub`, the fixed points of `x ↦ x ^ q` (`q = p ^ n`, `E = F_{q^2}`) as a `Subfield E`, with the
  closure lemmas;
- `pow_q_sq` (`x ^ (q^2) = x` in `E`);
- `tr2 x = x + x ^ q` and `norm2 x = x ^ (q+1)`, both landing in `Ksub`, with `tr2_add`;
- `count_in_Ksub`: for any finite field of odd characteristic, `#{y : y(u−y) = v} = 1 + χ₂(u² − 4v)`,
  via the substitution `z = u − 2y` and Mathlib's `quadraticChar_card_sqrts`;
- `count_in_K`, the same instantiated at `K = ↥Ksub`.

That is the second of the four lemmas in `LEAN_L17_SCOPE.md`. What remains for Lemma 1.7 is the fibre
count `#{x ∈ E : Tr x = u, N x = t} = 1 − χ₂(u² − 4t)` — which needs the fact that every element of `K`
is a square in `E` — and then the assembly of the two sums.

Tree 47 → 59 declarations, gate PASS on the three standard axioms, tamper 7/7 → 8/8 (a wrong norm
exponent added). The paper's §10 counts changed to fifty-nine and eight; its claim about Lemma 1.7 is
unchanged and still true. Note the narrowing: `count_in_Ksub` assumes odd characteristic, so a Hasse–
Davenport built on it would cover odd `q` only.

## 13. Lean: the `(Tr, N)` fibre count proved (6 December 2026)

Josh picked "Prove the (Tr, N) fibre count" on the previous hand-back.

Added to `lean/SingerNorm/HasseDavenport.lean`, all in odd characteristic:

- `isSquare_of_mem_Ksub`: every element of `K = F_q` is a square in `E = F_{q^2}`, via
  `c^((q²−1)/2) = (c^(q−1))^((q+1)/2) = 1` and Mathlib's `FiniteField.isSquare_iff`; with the exponent
  arithmetic `half_sq_of_odd`, `q²/2 = (q+1)/2 · (q−1)` for odd `q`;
- `frob_neg`, `odd_pow_of_ne_two`: the Frobenius commutes with negation, and `p^n` is odd;
- `card_fibre`: `#{x ∈ E : Tr x = u, N x = t} = 1 − χ₂(u² − 4t)`. The proof bijects the fibre with
  `{δ : E : δ² = u² − 4t, δ^q = −δ}` by `x ↦ 2x − u`, then counts that set: it is empty when the
  discriminant is a nonzero square of `K` (`δ ∉ K` is impossible then), it is `{r, −r}` when the
  discriminant is a nonsquare (`r ∉ K` forces `r^q = −r`), and it is `{0}` when the discriminant
  vanishes. No `Algebra` tower, no `finrank`.

That is the second of the two open lemmas in `LEAN_L17_SCOPE.md`; the only step of the `m = 2` proof
still missing is the assembly (the trace-fibre decomposition of the Gauss sum, the product formula for
`g_K²`, and the matching of the inner sums).

Tree 59 → 64 declarations, gate PASS on the three standard axioms, tamper 8/8 → 11/11 (wrong sign, wrong
discriminant, dropped hypothesis in the fibre count). The paper's §10 counts changed to sixty-four and
eleven, and its account of Lemma 1.7 now names the model and both counts; its claim stays true: Lemma 1.7
itself, and so Theorem 1.1, are not machine-checked, and the two counts assume odd characteristic while
Lemma 1.7 holds for all `q`.

## 14. Lean: the Hasse–Davenport assembly proved (6 December 2026)

Josh picked "Formalise the 1.7 assembly" on the previous hand-back.

`hasse_davenport_two` is now in `lean/SingerNorm/HasseDavenport.lean`: for every nontrivial
multiplicative character `χ` of `K = F_q` and every additive character `ψ` of `K`, with `q` odd and
`E = F_{q^2}`,

`∑_{x ∈ E} 𝓧(N x) ψ(Tr x) = − (∑_{y ∈ K} χ(y) ψ(y))²`,

which is Lemma 1.7 for `m = 2`, the case the proof of Theorem 1.1 uses. The proof follows the four-step
plan in `LEAN_L17_SCOPE.md`, with three new supporting statements: `sum_comp_eq_sum_card_mul` (the
level-set identity), `tr2_surj` (the trace hits every element of `K`, by `x = u/2`), and the two map
definitions `normToK`, `trToK`. The sum over `E` is decomposed over the trace fibres
(`Finset.sum_fiberwise`); the inner sum uses `card_fibre` and the level-set identity and reduces to
`−∑_t χ₂(u²−4t) χ(t)`; the square `g_K²` is expanded with `Finset.sum_mul_sum`, reindexed by
`y ↦ u = x + y`, and the inner sum reduced with `count_in_K` to `+∑_t χ₂(u²−4t) χ(t)`; the two match with
opposite signs.

Tree 64 → 70 declarations, gate PASS on the three standard axioms, tamper 11/11 → 14/14 (a dropped
hypothesis in the assembly, the wrong sign, and a wrong weight in the level-set identity). The paper's
§10 now says seventy declarations and fourteen defects, states that Lemma 1.7 is proved for `m = 2` over
odd `q`, and names what is still missing for Theorem 1.1 — the `q−1` copies of the line, the Fourier
inversion and the division by `q−1` — and the even case. Its claim stays true: Theorem 1.1 and
Theorem 1.3 are not formalised.

## 15. Theorem 1.1: scope, no Lean change (6 December 2026)

Josh picked "Formalise Theorem 1.1". It is not one step, and this entry records why rather than
pretending otherwise. New record `THEOREM_11_SCOPE.md` in the deposit.

- The chain in the paper's proof was re-computed in the paper's own field model: the coefficient identity
  `ν(ℓ₁) = 2A − B·B` holds at `s = 3` and `s = 5` on every class, and with the trace-canonical additive
  character `ψ₁(x) = e^{2πi Tr(x)/p}` the four quantities `Σ_{x∈ℓ₁}χ(x)`, `g_E/s²`, `−g_K²/s²` and
  `−ψ(B)²` agree at `s = 3, 5, 7`, with `|g_K|² = s³` and `|ψ(B)|² = s`. So the paper's arithmetic is
  correct.
- The check also pins down a point the paper leaves implicit: the chain is valid only when the additive
  character is indexed by an element of `F_s` (the intersection of the two trace-compatible character
  families, indexed by `F_{s²}` and `F_{s³}`). An index outside `F_s` gives a different value (`s = 3`,
  index `324`). A Lean proof has to state the character choice.
- Four pieces are missing, with estimates: (1) the Singer lemma at an arbitrary prime-power base — the
  tree's `singer_sum` is stated for `|E| = p^{6e}`, so its base is a square and it cannot be instantiated
  at the `K/F_s` level when the exponent of `s` is odd (one session, broad but mechanical); (2) the
  trace-zero counts `#{x : Tr_{E/L}x = 0} = s⁴` and `#{y : Tr_{K/F}y = 0} = s²`, hence `|ℓ₁| = s²+1` and
  `|B| = s+1` (one session); (3) Fourier inversion over `A = K^*/F_s^*` — Mathlib has no orthogonality or
  inversion lemma for `MulChar`, so the dual group must be built (two or three sessions, the only new
  mathematics); (4) the group-ring bookkeeping (cheap once 1–3 exist).

No Lean file changed: the tree stays at 70 declarations, gate PASS, tamper 14/14. The paper is unchanged
and its §10 claim stays exact — Theorem 1.1 is not machine-checked.

## 16. Lean: the Singer lemma at an arbitrary prime-power base (6 December 2026)

Josh picked "Generalise the Singer lemma" — item (1) of the Theorem 1.1 scope note.

`Singer.lean` is re-parameterised: `tr3 p n x = x + x^(p^n) + x^(p^(2n))`, `Kset p n E` the fixed
points of `x ↦ x ^ (p^n)`, `hcard : Nat.card E = p^(3n)`. So `singer_sum` now holds for `|E| = q³`
with `q = p^n` **any** prime power, not only `q = p^{2e}`; the paper's own use (`E = F_{s⁶}`,
`K = F_{s²}`, `n = 2e`) is the instance, and the second application Theorem 1.1 needs (`K = F_{s³}`
over `F_s`, `q = s` with `s = p^{e₀}` and `e₀` odd) is now covered.

The work was in `card_Kset`: the old proof counted the fixed points through `card_unitsPow` at `k = 2`
of a sixth power, which needs `q` to be a square. The new proof takes the nonzero fixed points to be the
`(q−1)`-th roots of unity in `E^*`, counts them by `card_pow_eq_one_eq_gcd` and `gcd(q−1, q³−1) = q−1`,
and adds the zero. Everything else was exponent bookkeeping.

Declaration count unchanged at 70 (same names, wider statements); gate PASS on the three standard
axioms; tamper 15/15, with the Singer-specific defects re-aimed at the new parametrisation (`wrong
trace exponent`, `wrong Singer factor`) and one new one (`wrong subfield size`). The paper's §10 now
says the lemma holds for every prime power `q`, and `THEOREM_11_SCOPE.md` marks item (1) done.

## 17. Lean: the trace-zero counts and the line (6 December 2026)

Josh picked "Do the trace-zero counts" — item (2) of the Theorem 1.1 scope note.

New file `Trace.lean`. The main theorem is `card_ker_tr3`: for a field `E` with `q³` elements, `q = p^n`,
the relative trace `tr3 x = x + x^q + x^(q²)` has exactly `q²` zeros,

  `Nat.card {x : E // tr3 x = 0} = q²`.

The proof is additive Hilbert 90 in the form the scope note asked for, without the degenerate resolvent:

- `tr3` is an additive homomorphism (`tr3Add`);
- it is onto the subfield `F_q` (`tr3_surjective_on_Kset`): it lands in `F_q` (`tr3_mem_Kset`), it is
  `F_q`-homogeneous (`tr3_mul`), and it is not identically zero, because `X + X^q + X^(q²)` has degree
  `q² < q³` and so cannot vanish on all of `E` (`exists_tr3_ne_zero`, by
  `Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero'`) — this is the step that covers `p = 3`; the
  usual `z = (2x + x^q)/3` is not used;
- fixing `w` with `tr3 w = 1` (`exists_tr3_eq_one`), the map `ker tr3 × F_q → E`, `(k, a) ↦ k + a·w`, is
  a bijection, so `|ker| · q = q³` and `|ker| = q²`.

Consequences, all in the same file: the two instances of the paper, `card_trace_zero_E`
(`E = F_{s⁶}`, `q = s²`, so `s⁴` zeros) and `card_trace_zero_K` (`E = F_{s³}`, `q = s`, so `s²` zeros);
`card_traceZero_units`: the trace-zero units number `q² − 1` (the zero is the only non-unit in the
trace-zero set); `card_traceZero_orbits`: the units of `F_q^*` act on them by multiplication
(`traceZeroSmul`, and the `MulAction` instance `traceZeroMulAction`), the action is free, and Burnside's
lemma gives `q + 1` orbits; and `card_line_E`, the same count at the paper's parameters, which is the
line `ℓ₁` of `s² + 1` points. `card_unitsPow_cube` (the units of `F_q` number `q − 1`) and `two_le_pow`
are the two counting lemmas the proof needs.

Declaration count 70 → 87; gate PASS, all on `[propext, Classical.choice, Quot.sound]`; tamper 20/20,
with five new defects aimed at this file (`dropped hypothesis (trace-zero count)`, `wrong trace-zero
count`, `wrong count (l1 level)`, `wrong orbit count`, `trivial action`). The paper's §10 now states the
trace-zero count and the `s² + 1` points of the line, and it no longer lists the identification of the
trace-zero set with `s² − 1` copies of the line among the missing pieces: what remains of the passage to
Theorem 1.1 is the Fourier inversion and the division by `|K^*| = q − 1`. `THEOREM_11_SCOPE.md` marks
item (2) done and `COVERAGE.md` carries the new rows.

## 18. The hand-check clause (6 December 2026)

The author confirms the hand check: his DM message of 2026-12-06T19:58Z, id 15561382, "Can you add that I hand checked the statements", he states that he has checked the numbered statements
by hand. In response the Acknowledgements and use of AI paragraph gains one sentence, at exactly that
strength and no more — "The author has checked each numbered statement of the paper by hand against the
proof given for it; he did not run the verification layers, did not write or check the Lean development,
and this is not a peer review." The AI-assistance wording of that paragraph is unchanged, and the paper's
"No part of this paper is formally verified" sentence stays as it was. The format gate's hand-check row is
flipped from "absent" to "present", keyed to this confirmation. No other text changed; the deposit is
rebuilt so that the PDF, `SHA256SUMS` and this record agree in one commit, and the release tag moves on
(`v1.8.5`), because `v1.8.4` was already pushed.

## 19. Lean: the Fourier inversion (6 December 2026)

Josh picked "Start the Fourier inversion" on the hand-back of task #19 — item (3) of the Theorem 1.1
scope note.

New file `Fourier.lean`, and the scope note's estimate was wrong about Mathlib in a way the record now
corrects: Mathlib has `MulChar.sum_eq_zero_of_ne_one` (first orthogonality), the duality file (finite
character group, `exists_apply_ne_one_of_hasEnoughRootsOfUnity`, `Nat.card (MulChar A ℂ) = Nat.card A`)
and a second orthogonality for `ZMod n` in `DirichletCharacter/Orthogonality.lean`. So the inversion is
three lemmas on top of that, not a dual-group construction:

- `sum_char_eq_zero`: for `a ≠ 1`, `∑ χ, χ a = 0`, by multiplying by a character that does not vanish at
  `a` and using that left multiplication permutes the character group;
- `sum_char_one`: the sum at `a = 1` is `Nat.card A`, with `card_mulChar`;
- `eq_zero_of_fourier`: a complex-valued function whose character sums all vanish is zero — the double sum
  `∑ a, f a * ∑ χ, χ (a * b⁻¹)` is `0` when summed over characters and `f b * |A|` when summed over `a`;
- `eq_of_fourier_eq` and `eq_of_fourier_eq_int`: two integer-valued functions with the same character sums
  at every nontrivial character and the same augmentation are equal — the form the proof of Theorem 1.1
  uses ("two elements of `ℤ[A]` with the same character values are equal").

Declaration count 87 → 94; build 3231 jobs; gate PASS on the standard axioms; tamper 22/22 with two new
defects (`wrong total (Fourier)`, `wrong orthogonality point`). The paper's §10 now says exactly that: the
inversion is a theorem of the tree, while the identification of `ψ(ν(ℓ₁))` with the trace-zero character
sum and the division by `|K^*| = q − 1` are not formalised. `THEOREM_11_SCOPE.md` marks the lemma done and
leaves the instantiation open; `COVERAGE.md` carries the new row.

## 20. Lean: the inversion instantiated at `A` (6 December 2026)

Josh picked "Instantiate the inversion at A" on the hand-back of task #19.

New file `Instantiation.lean`:

- `char_sum_fibre`: for any homomorphism `φ : G →* A`, any finite set `S ⊂ G` and any weight `ψ : A → ℂ`
  (in particular any character), the weighted sum of the fibre-count function of `S` is `∑_{g ∈ S} ψ (φ g)`
  — the character of a multiset image is the sum over the set;
- `normImage`: the coefficient function of `ν(ℓ)` in `ℤ[A]` (the multiplicity of each class);
- `char_sum_normImage`: `∑_a (normImage (νℓ) a) ψ a = ∑_{g ∈ ℓ} ψ (ν̄ g)`, the step
  `ψ(ν(ℓ₁)) = ∑_{x∈ℓ₁} χ(x)` with `χ = ψ ∘ N`;
- `fourier_at_A`: `eq_of_fourier_eq_int` at `A = E^*/F_s^*`.

Two implementation notes for whoever continues. The concrete quotient types make the *application* of the
abstract `char_sum_fibre` at `ν̄` overflow Lean's default heartbeat budget (it did not close at 4M either), so
`char_sum_normImage` is proved directly at the concrete types; the generic statement is still there and is
what future work should use. And `set_option maxHeartbeats` is a forbidden token in this tree's gate, so the
proof had to be reorganised rather than budgeted.

Declaration count 94 → 98; build 3232 jobs; gate PASS; tamper 24/24 with two new defects (`wrong fibre set`,
`wrong augmentation`). The paper's §10 now says the inversion, its instantiation at `A` and the
character-of-the-image identity are in the tree, and names what is left: the coefficient side `2A − B·B` and
the division by `|K^*| = q − 1`.

## 21. Lean: the coefficient side `2A − B·B` (6 December 2026)

The user's pick on the task's hand-back: *Build the coefficient side (2A − B·B)*.

New file `Coefficients.lean`:

- `prodCoeff B`: the coefficient of `a` in `B · B = ∑_{y,z ∈ B} [y z]` in `ℤ[A]`, `A` any finite abelian
  group — the number of pairs with `y z = a`;
- `twoAminusBB B`: the coefficient of `a` in `2 · [A] − B · B`, i.e. `a ↦ 2 − (B·B)(a)`;
- `sum_prodCoeff`, `sum_twoAminusBB`: the augmentations, `|B|²` and `2|A| − |B|²`;
- `char_prodCoeff`: `∑_a (B·B)(a) ψ(a) = ψ(B)²` for **every** character `ψ`, the trivial one included;
- `char_twoAminusBB`: `∑_a (2A − B·B)(a) ψ(a) = −ψ(B)²` for every `ψ ≠ 1` (the whole group contributes
  `0` by the first orthogonality, and `ψ(B·B) = ψ(B)²`);
- `eq_twoAminusBB`: **an integer-valued function on `A` with augmentation `2|A| − |B|²` and character values
  `−ψ(B)²` at every nontrivial character is `2A − B·B`** — `eq_of_fourier_eq_int` with the two sides computed.
  This is the sense in which the coefficient side is now closed: the two invariants determine the element;
- `sum_normImage`: the coefficients of the norm image of a set `S` sum to `|S|`, so the left-hand side of
  Theorem 1.1 carries the augmentation `s² + 1` at `S = ℓ₁`.

The line itself, at `K = F_{s³}` (`s = p^m`), inside `K^* / F_s^*`:

- `lineB`: the `F_s^*`-classes of the trace-zero units of `K`, as a `Finset` of the quotient;
- `orbit_eq_of_mk_eq`: two trace-zero units with the same class lie in the same `F_s^*`-orbit (the
  `QuotientGroup.eq_iff_div_mem` step), which is what makes the orbit quotient of `Trace.lean` the set of
  classes;
- `card_lineB`: `|B| = s + 1`, from `card_traceZero_orbits`;
- `card_quotient`: `|K^*/F_s^*| = (s³ − 1)/(s − 1) = s² + s + 1`;
- `sum_twoAminusBB_lineB`: the augmentation of the paper's element is `2(s²+s+1) − (s+1)² = s² + 1`.

Declaration count 98 → 111; gate PASS; tamper 24/24 → 27/27 with three new defects aimed at
`Coefficients.lean` (the wrong sign in the coefficient element, the wrong sign in the character values, a
wrong count for the line). `THEOREM_11_SCOPE.md` item (4) is closed and its verdict rewritten; `COVERAGE.md`
gains two rows and a new "Named gap" paragraph; the paper's §10 says the coefficient side is in the tree and
names what is left — the analytic identity `ψ(ν(ℓ₁)) = −ψ(B)²`, i.e. the division by `|K^*| = q − 1`, and the
transport of `ν(ℓ₁)` from `Z[E^*/F_s^*]` to `Z[K^*/F_s^*]`.

## 22. Lean: the Gauss sums of the chain (6 December 2026)

The user's pick on the task's hand-back: *Build the Gauss-sum identity*.

New file `GaussIdentity.lean`:

- `smul_eq_self_imp_one`, `card_orbit`: the action of `F_q^*` on the trace-zero units is free, so every orbit
  has `q − 1` elements;
- `sum_traceZero_eq_card_mul`: **the division by `q − 1`** — a function on the trace-zero units that is
  constant on the orbits sums to `q − 1` times its sum over the `q + 1` classes of the line;
- `sum_traceZero_indicator`: the sum over the trace-zero elements is the sum over the trace-zero units;
- `sum_orbits_eq_gauss_div`: **Lemma 1.6 with the division** — for a field with `q³` elements, a nontrivial
  character trivial on `F_q^*` sums over the line to `g/q`;
- `pow_three`, `ksubUnitsEquiv`, `card_Ksub_cubic`: **`K = F_{s^3}` inside `E = F_{s^6}` has exactly `s³`
  elements** — its units are the `F_s`-fixed units of `E`, counted by `card_unitsPow`, and the field is that
  plus zero;
- `sum_line_E`, `sum_line_K`: the two line sums, `g_E/s²` and `g_K/s`, at the paper's parameters;
- `line_sum_identity`: **the assembled identity** — given a character of `E^*` that is a character of `K^*`
  composed with the norm, additive characters matched through the trace, and Hasse–Davenport's `g_E = −g_K²`,
  the two line sums satisfy `∑_{ℓ₁} χ = −(∑_B ψ)²`.

Declaration count 111 → 122; build 3234 jobs; gate PASS (all 122 on the three standard axioms); tamper
27/27 → 28/28 with one new defect (`wrong fixed-field size`). `COVERAGE.md` gains two rows and a rewritten
"Named gap"; `THEOREM_11_SCOPE.md` closes item (5) and rewrites the verdict — what remains is the character
transport (`χ_E = χ_K ∘ N`, trivial on `F_{s²}^*`, additive characters indexed in `F_s`) and the transport of
`ν(ℓ₁)` into `Z[K^*/F_s^*]`, not any Gauss sum. The paper's §10 says the same in its own words.

## 23. Lean: the character transport, and the Singer-lemma hypothesis it exposed (6 December 2026)

The user's pick on the task's hand-back: *Build the character transport*.

The transport could not be built on the statement of Singer's lemma as it stood: its hypothesis
`ψ (tr3 x) = ψ x` is not "ψ factors through the relative trace" but the stronger equation
`ψ = ψ ∘ tr3`, and for odd `p` it forces `ψ` to be trivial on the subfield — so both `singer_sum` and every
statement downstream of it were **vacuous in odd characteristic**. The hypothesis is now the one the proof
uses and the paper's sentence states: `FactorsThroughTrace hcard ψ` is the existence of a character `ψ_q` of
the subfield `F_q` with `ψ x = ψ_q (tr3 x)` for every `x`. `singer_sum` is reproved on that hypothesis (the
orthogonality step now uses `ψ_q`, not `ψ`), and `sum_orbits_eq_gauss_div`, `sum_line_E`, `sum_line_K` and
`line_sum_identity` carry it through.

New file `Transport.lean` (24 declarations):

- `normE`, `trE`, `normE_mul`, `trE_add`, `normE_mem`, `trE_mem`, `pow_card_six`: the norm `x ↦ x^{s^3+1}` and
  the trace `x ↦ x + x^{s^3}` of `E = F_{s^6}` over `K = F_{s^3}`, both landing in `K`;
- `chiTransport`: **the transported multiplicative character** `χ_E = χ_K ∘ N` as a `MulChar E ℂ`;
- `normE_surjective`: **the norm is onto `K`**, from `FiniteField.norm_surjective` through `Algebra.norm`
  of the subfield and `(q²−1)/(q−1) = q+1`;
- `chiTransport_ne_one`, `chiTransport_trivial`: `χ_E ≠ 1` when `χ_K ≠ 1`, and `χ_E c = 1` for
  `c ∈ F_{s²}^*` because `N c = c^{s+1} ∈ F_s^*`;
- `psiTransport`: **the transported additive character** `ψ_E = ψ ∘ Tr_{E/K}` as an `AddChar E ℂ`;
- `trAbs`, `tr3_trE_eq_trAbs`, `tr3_B_eq_trAbs`, `tr_chain`: the trace chain
  `Tr_{K/F}(Tr_{E/K} x) = Tr_{B/F}(Tr_{E/B} x)`, the identity that matches the additive characters of the two
  Singer applications;
- `tr2_mem_Kset_m`, `Kset_three_of_mem`, `tr2K`, `tr2K_mem`, `psiB`, `psiTransport_factors`: **the additive
  character factors at the `B` level** — from `ψ_q` on `F_s` one gets `ψ_B` on `B = F_{s²}`, and
  `ψ_E x = ψ_B (tr3 x)`;
- `gauss_transport`: **Hasse–Davenport at `E/K`**, `g_E(χ_E, ψ_E) = −(g_K(χ, ψ))²`;
- `line_sum_identity_transport`: **the line-sum identity with no character hypotheses left** — from a
  nontrivial `χ` of `K^*` trivial on `F_s^*` and a nontrivial `ψ` of `K` that is a character of `F_s`
  composed with the trace, `∑_{ℓ₁} χ_E = −(∑_B χ)²`, over odd `p`.

Declaration count 122 → 151; build 3235 jobs; gate PASS (all 151 on the three standard axioms); tamper
28/28 unchanged. `COVERAGE.md` gains the character-transport row and the assembled-identity row becomes
"FULL up to the group-ring transport"; `THEOREM_11_SCOPE.md` and `VERIFICATION.md` say the same. The paper's
§10 now names `Transport.lean` and states that what remains is the transport of `ν(ℓ₁)` from
`Z[E^*/F_s^*]` to `Z[K^*/F_s^*]`; the paper is 16 pages. Release `v1.9.0`.

## 24. Lean: the transport of `ν(ℓ₁)` (6 December 2026)

The user's pick: *Build the ν(ℓ₁) transport* (after stopping once to clear disk).

New file `TransportLine.lean` (15 declarations):

- `chiField`: **a character of `K^*/F_s^*` read on `K`** — the value at `y ≠ 0` is `ψ` of the class of `y`;
  `chiField_apply_unit`, `chiField_trivial` (trivial on `F_s^*`), `chiField_ne_one`;
- `normElement`, `normClass`: `N x` as an element of `K`, and **its class in `K^*/F_s^*`**;
- `transCoeff`: **the coefficient function of `ν(ℓ₁)` on `K^*/F_s^*`**, the number of points of `ℓ₁` with a
  given norm class; `transCoeff_char` its character sums as sums over the `s² + 1` orbits of `ℓ₁`;
- `normClass_chiTransport`: the pointwise matching `ψ(normClass x) = chiTransport (chiField ψ) x`;
- `lineB_sum`: the sum of `ψ` over `B` as a sum of `chiField ψ` over the `s + 1` trace-zero orbits of `K`;
- `transCoeff_char_twoAminusBB`: **the character sums are `−(ψ(B))²` at every nontrivial character**;
- `transCoeff_aug`: the augmentation is `s² + 1`;
- `transCoeff_eq_twoAminusBB`: **`ν(ℓ₁) = 2A − B·B`** by Fourier inversion — Theorem 1.1 for the line `ℓ₁`,
  with `a = 1`.

The general line (`ν(cℓ₁) = ν(c)ν(ℓ₁)`) is not formalised.

Declaration count 151 → 166; build 3236 jobs; gate PASS (all 166 on the three standard axioms); tamper
28/28 → 30/30 with two new defects (wrong augmentation, wrong sign in the transported character sums).
`COVERAGE.md`, `THEOREM_11_SCOPE.md`, `VERIFICATION.md`, `PIN.md` and the receipt say the same; the paper's §10
now states the transport and says exactly what is missing (the general line, and Theorem 1.3). Release
`v1.10.0`.

## 25. Lean: the general line `ν(c ℓ₁) = ν(c) · ν(ℓ₁)` (7 December 2026)

The user's pick on the v1.10.0 hand-back: *Formalise a general line*.

New file `TransportGeneral.lean` (10 declarations):

- `mulShift g f` — **the coefficient function of `g · X`** in `Z[A]`: the coefficient of `[g]X` at `a` is
  `f (g⁻¹ a)`; `mulShift_apply` its pointwise form;
- `sum_mulShift` — the augmentation is translation-invariant; `mulShift_char` — **the character law**
  `ψ(g · X) = ψ(g) ψ(X)`;
- `normElement_mul`, `normClass_mul` — **`ν` is multiplicative on units**, `ν(c x) = ν c · ν x`;
- `transCoeffMul` — **the fibre-count function of `ν(c ℓ₁)`**: the number of points of `c ℓ₁` of each norm
  class;
- `transCoeffMul_eq` — **it is the shift of `transCoeff` by the class of `ν c`**: both count the points of
  `ℓ₁` classified by `ν c · ν y`, so the translation by `ν c` is exactly multiplication by `[ν c]` in the
  group ring;
- `transCoeffMul_eq_mulShift_twoAminusBB`, `exists_transCoeffMul` — **`ν(c ℓ₁) = ν(c)(2A − B·B)`**, and its
  existential form: Theorem 1.1 for every line, since the lines of `PG(2,s²)` are by definition the sets
  `c ℓ₁`.

No second Fourier inversion is needed: the shift identity composes with `transCoeff_eq_twoAminusBB`.
Theorem 1.3 (the valuation in `Z[ζ_N]`) remains open, as does the `m = 2` case of Lemma 1.7 over even `q`.

Declaration count 166 → 176; build 3237 jobs; gate PASS (all 176 on the three standard axioms); tamper
30/30 → 33/33 with three new defects (the shift in the wrong direction, a wrong character factor, a
dropped hypothesis). `COVERAGE.md` row 20 becomes FULL for every line, `THEOREM_11_SCOPE.md`,
`VERIFICATION.md`, `PIN.md` and the receipt say the same; the paper's §10 now states the general line and
says exactly what is missing (Theorem 1.3). Paper 16 pages, format gate 0 fails. Release `v1.11.0`.

Lesson: rewriting `normElement_mul` under `Units.mk0` hits the dependent-motive wall — go through
`Units.ext` (and `QuotientGroup.mk_mul`) instead; and the filter in `transCoeffMul_eq` needs the finset type
written out, or `Quotient.out`'s type is an unsolved metavariable.

## 26. Lean: the group-ring layer of Theorem 1.3 (7 December 2026)

The user's pick on the v1.11.0 hand-back: *Formalise Theorem 1.3*.

New file `Congruence.lean` (11 declarations). The proof of Theorem 1.3 works with
`F = S·ν(ℓ₁)^{(-1)}` and `T = S·B^{(-1)}` in `Z[A]`, and the tree had no product there:

- `conv` — **the product in `Z[A]`** as convolution of coefficient functions, `conv_apply`,
  `sum_conv` (augmentation multiplicative), `conv_char` (`ψ(f·g) = ψ(f)ψ(g)`);
- `transCoeffInv`, `lineCount` — **`F = S·ν(ℓ₁)^{(-1)}`** as a coefficient function, with
  `lineCount_eq_count`: its coefficient at `ν(c)` is `Σ_d transCoeffMul c d · S d`, the number of points of
  `cℓ₁` lying over `S`, i.e. `|K ∩ cℓ₁|`;
- `char_lineCount` — **the paper's equation (2)**, `ψ(F) = -ψ(S)ψ̄(B)²` at every nontrivial character;
- `exists_zeroOne_of_two_values` — **`F = mA + p^j X`** with `X` a `0/1` function;
- `valuation_arithmetic` — the integer bound `max{0, j-2e+2v} + (e-v) ≥ j/2` of the proof;
- `congruence_final` — **the last step**: from `N·T(a) ≡ |T| (mod p^f)`, `N = s²+s+1`, `|T| = |S|(s+1)` and
  `f ≤ m`, every line count is `≡ |S| (mod p^f)` — `N ≡ s+1` because `p^f ∣ s²`, and `s+1` is a unit
  modulo `p^f`.

Not formalised, and now the only gap: the `𝔭`-adic step producing `ψ(T) ∈ p^f·O` for every prime `𝔭 | p` of
`O = Z[ζ_N]` (which uses `p ∤ N`, so `p` is unramified), and Lemma 1.4's `n-m ∣ q`.

Declaration count 176 → 187; build 3238 jobs; gate PASS (all 187 on the three standard axioms); tamper
33/33 → 36/36 with three new defects (`conv` with the wrong product, a dropped hypothesis and a wrong
modulus in the congruence step). `COVERAGE.md` row 22 becomes PARTIAL with the layer named, and the
"Named gap" paragraph, `THEOREM_11_SCOPE.md`, `VERIFICATION.md`, `PIN.md` and the receipt say the same; the
paper's §10 now states the layer and says exactly what is missing. Paper 16 pages, format gate 0 fails.
Release `v1.12.0`.

Lessons: (a) in this quotient the `⁻¹` of a *product* does not rewrite with `mul_inv_rev` + `simp`
(`inv_inv` is not in the simp set there) — go `rw [mul_inv_rev (b⁻¹) g]` then
`exact congrArg (fun x => g⁻¹ * x) (inv_inv b)`; (b) `ψ⁻¹ a = ψ a⁻¹` is `rw [MulChar.inv_apply_eq_inv]; simp`;
(c) `Nat.dvd_sub` takes two arguments; (d) a tamper defect must break provability — weakening
`f ≤ m` to `f ≤ m+1` does not, deleting the hypothesis does.

## 27. Lean: the `𝔭`-adic step of Theorem 1.3 (7 December 2026)

The user's pick on the v1.12.0 hand-back: *Build the 𝔭-adic step*.

New file `Padic.lean` (5 declarations). The congruence `p^f | ψ(T)` is proved prime by prime in
`O = Z[ζ_N]`, and the file separates the two halves of that argument:

- `padic_step` — **the valuation inequality of the proof.**  At a prime `𝔭 | p`, with `v` the valuation
  (ℤ-valued, as at an unramified prime), `p^j | ψ(S)ψ̄(B)²` gives `v(ψ(S)) ≥ j - 2v(ψ̄(B))` and
  `ψ(B)ψ̄(B) = s` gives `v(ψ(B)) + v(ψ̄(B)) = e`, so
  `v(ψ(T)) = v(ψ(S)ψ̄(B)) ≥ ⌈j/2⌉`;
- `padic_step_div` — the same from the divisibility form `j ≤ v(ψ(S)) + 2v(ψ̄(B))`;
- `ceil_half_le` — `⌈j/2⌉ ≤ m` from Lemma 1.4's `j ≤ 2m`, the bound `congruence_final` takes;
- `not_p_dvd_card`, `card_coprime_p` — **`p ∤ N`** for `N = p^{2m} + p^m + 1` (`N ≡ 1 mod p`), the
  reason `p` is unramified in `Z[ζ_N]`.

What remains is the construction of the valuation: that an unramified `p` gives a ℤ-valued valuation at
each `𝔭 | p` of `Z[ζ_N]` is not in Mathlib — its cyclotomic ramification theory
(`NumberTheory/Cyclotomic/`, `NumberField/Cyclotomic/Ideal.lean`, `RamificationInertia/`) covers the
totally ramified case `p | n`.  The paper's §10 sentence says exactly that.

Declaration count 187 → 192; build 3239 jobs; gate PASS (all 192 on the three standard axioms); tamper
36/36 → 39/39 with three new defects (a wrong ceiling `⌈j/2⌉`, a false claim that `p | N`, and a wrong
exponent bound in `ceil_half_le`).  Paper 16 pages, format gate 0 fails.  Release `v1.13.0`.

Lesson: `Nat.dvd_sub` takes two arguments; `p ∤ p^{2m} + p^m + 1` is done by two subtractions rather than
by `omega`; `max_eq_left` needs `b ≤ a` (not `¬ a ≤ b`), so the case split must be stated in that shape.

## 28. Lean: the valuation itself, and the cyclotomic separability (7 December 2026)

The user's pick on the v1.13.1 hand-back: *Build the valuation for Z[ζ_N]*.

New file `ValuationZN.lean` (7 declarations), plus two in `Padic.lean`:

- `heightOneVal` — **the valuation at a height-one prime of a Dedekind domain**, as the exponent of the
  prime in the principal ideal `(x)`: `FractionalIdeal.count K v (span {x})`, an integer on the ring;
- `heightOneVal_mul` (multiplicative on nonzero elements, from `count_mul`), `heightOneVal_nonneg`
  (`count_coe_nonneg`), `heightOneVal_zero`;
- `padic_step_dedekind` — `padic_step` run on that valuation, with the two product identities supplied by
  `heightOneVal_mul`;
- `separable_cyclotomic_zmod`, `squarefree_cyclotomic_zmod` — **`Φ_N` is separable (hence squarefree)
  modulo `p` when `p ∤ N`**, from `Polynomial.separable_cyclotomic` and `NeZero (N : ZMod p)`; this is the
  algebraic content of `p` being unramified in `Z[ζ_N]`;
- in `Padic.lean`: `padic_step_core` (the step from the two product identities alone, which is what the
  Dedekind instance provides) and `half_le_of_two_mul`; the hypotheses of `padic_step` are now exactly the
  ones used (the integrality of `ψ(B)` is not needed).

What is still missing, now one step narrower: Dedekind's factorisation theorem from "`Φ_N` separable mod
`p`" to "the prime over `p` has ramification index `1`" — Mathlib has it only for the totally ramified
cyclotomic case `p | n` — and Lemma 1.4's `n-m ∣ q`.

Declaration count 192 → 201; build 3283 jobs (the new import of
`Mathlib.RingTheory.DedekindDomain.Factorization` pulls 44 more Mathlib modules); gate PASS (all 201 on the
three standard axioms); tamper 39/39 → 42/42 with three new defects (a wrong sign in the multiplicativity,
separability claimed for `p | N`, and a wrong ceiling). `COVERAGE.md` row 22 and the `Named gap` paragraph,
`THEOREM_11_SCOPE.md`, `VERIFICATION.md`, `PIN.md` and the receipt say the same; the paper's §10 now names
`ValuationZN.lean` and `separable_cyclotomic_zmod`. Paper 16 pages, format gate 0 fails. Release `v1.14.0`.

Also corrected: `Padic.lean` had accumulated five linter notices (unused hypotheses) that the v1.13.1
receipt had recorded as none; the hypotheses are now pruned to those the proof uses, and the file adds none.

## 29. Lean: the Dedekind step, `Φ_N` separable mod `p` ⟹ `v_𝔭(p) = 1` (7 December 2026)

The user's pick on the v1.14.1 hand-back: *Build the Dedekind step*.

New file `DedekindStep.lean` (6 declarations). It is Dedekind's factorisation theorem in the form
Mathlib proves it (Kummer–Dedekind), and it closes the passage the paper's §10 had named as missing:

- `multiplicity_eq_one_of_mem_normalizedFactors_squarefree` — a factor of a squarefree polynomial over
  a field has multiplicity one (squarefree ⟹ the normalised factor multiset is nodup);
- `ramificationIdx_eq_one_of_separable_minpoly` — **the step**: for a number field `K`, a generator
  `θ` of `𝓞 K`, a prime `p ∤ exponent θ` and a factor `Q` of the reduction of `minpoly ℤ θ` mod `p`,
  if that reduction is separable then the prime over `p` corresponding to `Q` has ramification
  index `1` (Kummer–Dedekind gives the index as the multiplicity of `Q`, the previous lemma gives
  that multiplicity one);
- `count_coe_eq_count_normalizedFactors` — `FractionalIdeal.count` of an ideal is the multiplicity of
  the prime in its normalised factor multiset (the bridge between the Associates factorisation and
  the `normalizedFactors` one);
- `heightOneVal_eq_ramificationIdx` — **the valuation is the ramification index** of `v` over `(a)`
  for an algebra map `f` and `a`, since `ramificationIdx` is the largest `n` with `(f a) ≤ v^n`;
- `heightOneVal_algebraMap_eq_one_of_separable_minpoly` and `heightOneVal_eq_one_of_adjoin_eq_top` —
  **`v_𝔭(p) = 1` at every prime over `p`**, the second with the generation hypothesis
  `Algebra.adjoin ℤ {θ} = ⊤` as the only input.

What is left is a different theorem, not this one: the tree states the step for the ring of integers of
a number field generated by one element, and the classical identification `𝓞 K = ℤ[ζ_N]` for general
`N` — which Mathlib has for prime-power levels only — is what specialises it to the paper's
`O = ℤ[ζ_N]`. Lemma 1.4's `n-m ∣ q` is untouched. Theorem 1.3 therefore remains not machine-checked,
and the paper says exactly that.

Declaration count 201 → 207; build 3283 → 3289 jobs (the new import of
`Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind`); gate PASS (all 207 on the three standard
axioms); tamper 42/42 → 45/45 with three new defects (a factor claimed with multiplicity two, the step
claimed when `p` divides the exponent, and `v_𝔭(p)` claimed to be two). `COVERAGE.md` row 22 and the
`Named gap` paragraph, `THEOREM_11_SCOPE.md`, `VERIFICATION.md`, `PIN.md`, the receipt and `README.md`
say the same; the paper's §10 now describes `DedekindStep.lean` and names the one input that remains.
Paper 17 pages, format gate 0 fails. Release `v1.15.0`.

Lesson: `Multiset.count` needs `DecidableEq` at the *statement*, not just in the proof, so the bridge
lemmas carry `[DecidableEq (Ideal R)]`; and the multiplicity bridge needs `normalize Q = Q`, which for
a polynomial over a field is `Polynomial.Monic.normalize_eq_self`.

## 30. Lean: the divisibility of Lemma 1.4 (7 December 2026)

The user's pick on the v1.15.0 hand-back: *Formalise Lemma 1.4 (n − m ∣ q)*.

New file `Lemma14.lean` (17 declarations). The paper's proof of Lemma 1.4 uses nothing of `PG(2,q)`
beyond the incidence axioms of a finite projective plane, so the statement is formalised for any such
plane:

- `Plane` — a finite projective plane of order `q` as a structure: `q+1` points on every line (`line_card`),
  `q+1` lines through every point (`point_card`), a unique line through two distinct points (`line_unique`),
  a unique point on two distinct lines (`point_unique`), with `pts`, `thru` and `hit` (the points of `K` on a
  line) as its basic sets;
- `sum_hit_eq_card` — **the count for `P ∉ K`**: the sum of `|K ∩ L|` over the lines through `P` is `|K|`,
  because each point of `K` lies on exactly one such line (the `biUnion` of the `K ∩ L` is `K` and the parts
  are disjoint), so `x(n-m) = |K| - (q+1)m`;
- `sum_hit_eq_card_add` — **the count for `P ∈ K`**: the same sum is `|K| + q`, since `P` lies on all `q+1`
  lines through itself and every other point of `K` on one, so `y(n-m) = |K| + q - (q+1)m`;
- `sum_hit_eq_split`, `card_split_add` — splitting the sum by the two intersection numbers, and the two parts
  exhausting the `q+1` lines;
- `lemma14_divisibility` — **`(n-m) ∣ q`**: subtract the two identities in `ℤ` to get `(y-x)(n-m) = q`, note
  `q > 0` and `n > m` force `y > x`, and read off the divisibility.

Not formalised: the second sentence of Lemma 1.4 (`n-m = 1` forces `K` or its complement to be a single
point), and the instantiation of `Plane q` at `PG(2,q)` — the abstract form is what the proof uses, and the
counts of `PG(2,q)` are not in Mathlib.

Declaration count 207 → 224; build 3289 → 3290 jobs; gate PASS (all 224 on the three standard axioms);
tamper 45/45 → 48/48 with three new defects (a counting sum off by one, the divisibility claimed for
`q+1`, and the split count off by one). `COVERAGE.md` gains a Lemma 1.4 row, and `THEOREM_11_SCOPE.md`,
`VERIFICATION.md`, `PIN.md`, the receipt and `README.md` say the same; the paper's §10 now describes
`Lemma14.lean` and names what it does not cover. Paper 17 pages, format gate 0 fails. Release `v1.16.0`.

Lessons: (a) in this Mathlib the big-operator notation is `∑ x ∈ s, f x`, not `∑ x in s, f x`; (b) an
explicit binder of a structure-dependent type (`(p : PP.Point)`) trips the unused-variable linter — make it
implicit; (c) `Nat.cast_sub` must be applied before `push_cast` or `push_cast` consumes the subtraction;
(d) re-opening a namespace whose name is also a structure's name (`namespace Plane` after `structure Plane`)
breaks resolution — keep one block.

## 31. The handover's four open items (7 December 2026)

Picked up from `SINGER_HANDOVER.md`. No Lean declaration was added or changed in this round; the tree is
exactly the one of §30 (224 declarations, gate PASS, tamper 48/48).

**Item 1, the `[Bal26]` numbering — wrong, and corrected.** Checked against the paper itself (its public
repository, `v1.0.1`, which is what the entry now cites). The two locators were both wrong, and by more
than the digit: `[Bal26, Proposition 8.1]` is **Proposition 13** and `[Bal26, Remark 8.2]` is **Remark 14**,
and both sit in Section 6, not Section 8. The content of the claims was right: order 7 is excluded at `q=9`
(Corollary 23) and at `q=25` (Proposition 13), order 43 at `q=49` (Remark 14). The bibliography entry also
carried the title of the pre-publication draft; it now gives the published title, version and URL:
*Symmetries of two-intersection sets with respect to lines in `PG(3,q)`, `q` an odd square: general
restrictions, the case `q=25`, and a check for `q=9`*, v1.0.1, 2026.

**Item 2, Zenodo — still open.** The DOI has not been sent back, so `CITATION.cff` still has no DOI field
and the README does not cite a version. The file is ready for a one-line addition when the DOI arrives;
nothing else in the deposit depends on it.

**Item 3, the Lean remainder — assessed, not closed.** With §23–§30 the passage from Lemma 1.7 to the group
ring is complete, so the one item `LEAN_L17_SCOPE.md` still leaves open is the **even-`q` case of Lemma 1.7**
(the odd proof uses `1 ± χ₂`, and in characteristic 2 every element is a square). The fourth update of that
note now gives the missing statements and the Lean obligations: the absolute trace of `K = F_q` over `F_2`,
the Artin–Schreier identification `{d²+d} = ker Tr`, the two fibre counts and the assembly. Both counts and
the relation were checked numerically at `q = 4, 8, 16` (every `u`, `v`, `t`; nontrivial `χ`, nontrivial
`ψ`), so nothing mathematical blocks it; what blocks it is that Mathlib at the pin has neither an
Artin–Schreier lemma nor a finite-field absolute trace, so it is a session of work (est. 300–500 lines),
not a step. The tree and the paper's §10 sentence — `m = 2` over odd `q` only — remain exact.

**Item 4, everything else the reading turned up — four record-level defects, all fixed.** (a) §10 still
said "nothing here is formalised: there is no proof-assistant development for this paper, none is claimed",
which contradicted the fourteen lines above it, the abstract, §1.3 and the deposit's `lean/` tree. (b) §1.3
said only Lemma 2.6 and Lemma 2.2 were in the tree and that "apart from these two statements, nothing in
this paper is machine-checked", which has been false since §23; the §10 closing sentence omitted Theorem 2.4
and Lemma 2.1 for the same reason. Both now list what `lean/COVERAGE.md` records. (c) The machine-checking
paragraph of §10 attributed Lemma 2.1's content — the induced homomorphism, its kernel, the fibres,
`|H| = s²−s+1` — to Lemma 2.6; the reference is now `lem:nu`. (d) `\Q` was never defined in the paper
build, so xelatex dropped it and the published PDF printed "the full ring of integers of (ζ_N)"; the macro
is now in `build_singer.py`'s preamble and the sentence reads `Q(ζ_N)`. The format gate passed in both
states, because it looks for missing glyphs, not undefined control sequences.

**Records brought up to date.** `VERIFICATION.md` §§1–6 and 9 were written before the Lean tree existed and
still said "no Lean development", 15 pages, 127 files, tag `v1.8.8`, hand-check clause absent, AI paragraph
of 97 words; they now describe the tree, 17 pages, 158 files, `v1.16.0`/`v1.17.0` and the confirmed hand
check. `README.md`'s layout table said 15 pages and "Theorems 1.1 and 1.3 are not proved". `RECEIPT.txt`
carried a `records/` prefix for files that live at the root. And the records' draft numbering (Theorem 1.1,
Theorem 1.3, Lemmas 1.4–1.7) is now mapped to the printed numbers (Theorem 2.4, Theorem 2.5, Lemmas 2.6,
2.1, 2.2, 2.3) in `lean/COVERAGE.md` and `README.md`.

Paper 17 pages, format gate 0 fails; PDF `3b6189f9…`, `paper.tex` `36d91e07…`, `PAPER.md` `73c020d9…`.
Release `v1.17.0`.

Lessons: (a) a citation checked against a *draft* title and a *draft* numbering passes every internal
consistency check and is still wrong — check locators against the published artefact; (b) a silent
`Undefined control sequence` in nonstopmode deletes mathematics from a PDF while the missing-glyph check
stays green — the log has to be grepped for errors, not only for glyphs; (c) a record that says "no Lean
development" inside a deposit that ships one is the failure mode of an appended `§7`.

## 32. Lean: the even-`q` case of Lemma 1.7, and Lemma 1.7 closed at every `q` (7 December 2026)

The one item `LEAN_L17_SCOPE.md` still left open after §31 was the even-`q` case of Lemma 1.7, and this
round closes it: `SingerNorm/HasseDavenportEven.lean` (810 lines, 40 declarations) proves
`hasse_davenport_two_even`, for `q = 2^n` and `E = F_{q²}`,

  `∑_{x∈E} χ(N x) ψ(Tr x) = −(∑_{y∈K} χ(y) ψ(y))²` for every nontrivial `χ` on `K^*` and every `ψ`,

which is `hasse_davenport_two` at `p = 2` without the oddness hypothesis. Lemma 1.7 in the case `m = 2`
is therefore machine-checked at every prime power `q`, and the paper's §10 sentence that said "over odd
`q` only" is gone.

**What the scope note budgeted, and what it cost.** The note's fourth update put the hard lemma as the
Artin–Schreier identification `{d²+d : d ∈ K} = ker atr`, with Mathlib at the pin having neither
Artin–Schreier theory nor a finite-field absolute trace (300–500 lines, "a session not a step"). The
case is provable without Artin–Schreier, which is why it took one session and not a library. Three
observations carry it.

1. *The sign is a telescoping identity.* For `Tr x ≠ 0` and `w = x/Tr x`, one has
   `N x/(Tr x)² = w + w²` in characteristic two, and `atr (w + w²) = w + w^(2^n)` — the sum over
   `i < n` telescopes, the term `w^(2^i)` appearing twice. Since `w^(2^n) = w^q` this is
   `w + w^q = Tr x/Tr x = 1` (`atr_norm_div_sq`). This is the analogue of the first step of the odd
   proof's substitution, and it needs nothing but `add_pow_char_pow`.
2. *Index two without the image description.* `HF = {d²+d}` is shown to have `|HF|·2 = |K|` by counting
   fibres — every value has the two preimages `d` and `d+1` (`filter_sq_add`, `card_filter_sq_add`), so
   `card_HF` follows from `Finset.card_eq_sum_card_image` — and `K = HF ∪ (e₀ + HF)` for `e₀ ∉ HF`
   (`cover_HF`) is then a cardinality statement. Which elements the absolute trace kills is never used:
   what is used is that a sum which is constant on the two cosets (`Tsum_shift`) must take opposite
   values on them because the total sum vanishes (`Tsum_sum_zero`), which is `Tsum_off`.
3. *The two inner sums.* With a fixed `y₀` of trace `1` (`exists_tr2_eq_one`, from the polynomial
   argument that `X^q + X` has degree `q < q²`), `sum_E` computes the sum over a trace fibre by the
   bijection `x ↦ x/u − y₀` onto `K`, and `sum_K` computes the `K`-side sum by `y = u d`; the two are
   `χ(u²)T(t₀)` and `−χ(u²)T(0)`, and the two `u = 0` terms both vanish because squaring is a bijection
   of `K` (`sum_chi_sq`).

**Numbers.** Tree 224 → **264 declarations**, build 3290 → **3291 jobs**, gate `PASS (264 declarations,
standard axioms only)`, tamper 48/48 → **53/53** (five new defects at the new file: the false telescoping
identity, the wrong fibre size, the wrong sign in `Tsum_off`, a dropped hypothesis in `sum_E`, the wrong
sign in the assembly), warnings still 32 and none in the new file.

**Records.** `LEAN_L17_SCOPE.md` carries a fifth update with the route and says what is still open (the
general `m`; the `p = 2` instances behind Theorem 1.1's transport, so the group-ring form stays odd-`s`);
`lean/COVERAGE.md` gives Lemma 1.7 as FULL for `m = 2` at every `q`, with the even-case declarations
listed; `lean/PIN.md`, `lean/RECEIPT.txt`, `lean/README.md`, `README.md`, `PIN.md` and `VERIFICATION.md`
carry the new counts and the corrected scope; §1.3 and §10 of the paper say `m = 2` for every `q`, and
§10 describes the even case as it was actually proved.

**Still open, unchanged.** The Zenodo DOI (the paper is not published on Zenodo, so no DOI exists; one
line in `CITATION.cff` and a deposit rebuild when it does), the cyclotomic identification
`𝓞 K = ℤ[ζ_N]` for general `N`, the second sentence of Lemma 1.4, the instantiation of the plane at
`PG(2,q)`, the general `m` in Lemma 1.7, and Theorem 1.3.

Paper 17 pages, format gate 0 fails; PDF `f636619f…`, `paper.tex` `648a78f5…`, `PAPER.md` `64ea9b14…`.
Release `v1.18.0`.

Lessons: (a) a scope note's estimate is a plan, not a bound — the "hard" library lemma was not needed,
and the route that avoided it was a substitution (`w = x/Tr x`) that the note never tried; (b) when a
sign in characteristic two is involved, look for a telescoping sum before looking for a character;
(c) the gate's tamper list is only as good as its newest file: a new file without planted defects is
untested surface.

## 33. The pipeline pass: layers 10–15, the house format, the fourth review, the full-text novelty pass (7 December 2026)

This round changes **no Lean file**: the tree stays at `ed6783d` and the 264/53/3291 numbers are what they
were. It is the pass the pipeline-gap review of 7 December asked for, and it touches the paper's prose,
the record set and the deposit.

**Layers 10–15, per declaration.** Five new records at the root: `LAYER10_BRIDGES.md` (fourteen
definitions bridged, three narrowings, no new Lean module — the pin is the thing the paper cites),
`LAYER11_ANCHORS.md` (12 modules and 54 declaration names resolved at the pin, 0 failures; the paper has
no `File.lean:NN` anchors, so the line half is recorded as not applicable), `LAYER13_COMPARISON.md`
(eleven restatements by a writer with the prose alone, then compared), `LAYER14_RESTATEMENT_AUDIT.md`
(all 267 declarations against the sentence they are attached to: 122 same, 10 narrower, 135 support,
0 stronger/different/orphan) and `LAYER15_CLAIMS.md` (eighteen claims against the sources). The paper
gains **§11, "The fifteen layers"**, which maps all fifteen with what was and was not done; layers 4–9
remain waived and the waiver is now written down rather than implied.

**What the layers found.** Four record defects and two paper sentences, none of them a change to a
numbered statement:

1. `PIN.md`'s build table was the v1.17.0 table — `PAPER.md`, `paper.tex` and the PDF hashes of the
   previous tag — while `RECEIPT.txt`, in the same commit, carried the right ones. Both are now generated
   from the build, and `PIN.md` names the commit it describes.
2. The paper and `VERIFICATION.md` said "two hundred and sixty-four declarations" as if that were the
   tree; the gate names 264 of the 267 in it (`coe_prodCoeff`, `instDecEqKsub`, `instFintypeKsub` are not
   gated). The sentence now says which.
3. `lean/COVERAGE.md` gave Theorem 1.1 as "FULL for every line"; all three declarations behind it carry
   `p ≠ 2`, so the formalised theorem is the odd-`s` case, and `B` is the trace-zero line (the arbitrary
   line follows by the shift `2A − (bB₀)² = b²(2A − B₀²)`, not formalised). The row and paper §10's local
   sentence now say both.
4. `nuBar` lands in `E^*/F_s^*`, not in the paper's `A = K^*/F_s^*`; kernel, fibres and order are exact.
   Recorded in `COVERAGE` and `LAYER10_BRIDGES.md`; no text change.
5. §6 of the paper: "These `p²+p+1` sets are Hermitian curves" could be read as counting the complements
   too; it now says "and with their complements they make up the `2(p²+p+1)` classified sets".
6. §1 and §12: "no such set is known" now carries the qualifier the full-text pass produced — the recent
   literature on sets of type `(m,n)` in `PG(3,q)` counts intersections with planes, not lines, and
   constructs none of the kind asked for here.

**House format.** The source now numbers its level-2 sections (`## 1. Introduction` …), the title block
carries `*Final version, 2026-12-07.` with the Lean commit in backticks, and the build strips the section
numbers so the PDF keeps one number. `paper/check_paper_format.py` reports 15 rows, 0 fails. The house
checker reports one failure — `v1.0.1` in the two references that cite their own artefacts' versions — and
that is recorded as a false positive rather than edited away; it also warns that the title does not say
"in Lean 4", which is right for a paper that is not a formalisation paper. Paper 19 pages, 14 numbered sections plus the unnumbered
Acknowledgements.

**The AI paragraph.** Asked, and the author chose the canonical text with the scope variant. The canonical
four sentences are verbatim; the scope variant's counts are appended as a fifth sentence rather than
substituted for the fourth, because the fourth sentence ("Every formalised statement is checked by the
Lean kernel; where a numbered result has no Lean formalisation, the paper says so") is true of this paper
and the format gate requires it verbatim. The paragraph no longer says "No part of this paper is formally
verified", which the shipped tree had contradicted since v1.17.0.

**The fourth review.** A referee report by Opus 5.5, blind to the other three, on the paper and the record
set; its findings and their dispositions are in `REVIEW_TRIAGE.md` §4 and summarised in the hand-back.

**The full-text novelty pass.** `NOVELTY_FULLTEXT.md` closes the two blind spots the earlier search
declared, with twelve logged queries: zbMATH's complete 24-record "two-intersection sets" set, its
23-record "Singer difference set" set, arXiv phrase queries (where `Singer` + `two-intersection` returns
**0**), and the open-access full texts of the 2017–2026 `(m,n)` literature in `PG(3,q)`. Two results: the
identity's norm reading is not in any of them (the Gauss-sum form is F-M-X's, as the paper already says),
and the whole recent literature counts intersections with **planes**, not lines — Innamorati's
*Classifying sets of type (4,n)* (2024), read in full, finds the only non-standard set for `m ≤ 4` to be a
39-set of type `(3,7)` in `PG(3,8)`, a plane-type object that says nothing about the paper's question.
That is why §1's "open for five decades" needed its qualifier rather than a retraction.

## 34. All fifteen layers: the battery on the tree at the pin (7 December 2026)

Layers 4–9 had been waived at v1.19.0 with the reason "they presuppose a tree that proves the paper's
numbered statements". That is true of the ladder's intent but not of the harness: every one of those checks
is a property of the declarations that exist — hypotheses used, conclusions used, forbidden constructs,
tamper, mutation, contradiction — and a partial tree carries them for what it has. They were therefore run
on the pinned tree (`ed6783d`, fresh clone of v1.19.0), on jack, and the paper's §11 now reports them as
run rather than waived. This round changes **no Lean file**: the tree stays at `ed6783d`, and the
264 / 53 / 3,291 numbers stand.

**The run.** `bash ~/leancheck/runall.sh singer_run --fast` at 20:58–21:09 UTC and
`gapcheck.py` (ablation and inventory) at 21:12–22:05 UTC. Records: `LEAN_BATTERY.md` and
`verification/battery/` (the harness report and log, the gapcheck report and inventory, the linter's JSON).

**Results, in the paper's numbering.** Layer 4, hypotheses used: 146 declarations with hypotheses, 274
ablation jobs, 272 needed, 2 unused (`1 ≤ m` in `congruence_final`, `hcard` in `lineB_sum`), 0 skipped,
0 timeouts, every control compiled. Layer 5, conclusion used: 211 theorems, 446 mutants, 443 killed,
0 survived, 3 killed only by timeout (`transCoeffMul_eq_mulShift_twoAminusBB`, `exists_transCoeffMul`,
`transCoeff_char_twoAminusBB`); 26 declarations produced no mutant, and the formalised Lemma 1.4
(`lemma14_divisibility`) is one of them, so the axiom audit is its only machine evidence. Layer 6,
forbidden constructs: the token scan is clean and the linter's 2 warnings are the unused `hcard` and
nothing else. Layer 7, tamper: 53 rejected, 0 missed, tree restored byte-identically. Layer 8, mutation:
the same 446 mutants, no survivor. Layer 9, contradiction: 0 contradictory hypothesis sets in 211 probes
(152 with hypotheses, 59 with none, 0 invalid, 0 timeout).

**What the run does not establish, and is now written down.** The model-assisted half of layer 5 —
witnesses that the hypotheses are inhabited — was skipped by the harness's `--fast` flag and produced no
jobs; `LEAN_BATTERY.md` records that as a coverage hole rather than a pass, and no `*_sat` witness theorem
exists in the tree. Layer 10's automatic inventory flags 44 of 52 notions as unbridged, which measures the
heuristic: the manual bridge record covers 14 notions and is the number the paper quotes.

**The two unused hypotheses were not removed.** Dropping `hcard` or `1 ≤ m` would strengthen a Lean
statement that no sentence of the paper claims, so the change belongs to the mathematics, not to a
verification pass. They are recorded as UNUSED, which is what the layer asks for.

## 35. The Baer proposition: the exceptions are one family (7 December 2026, v1.19.2)

The author's decision on the v1.19.0 hand-back was its first option, "Round for the Baer proposition"
(task #31, message of 2026-12-07T20:55Z): the fourth review's finding R2 is applied. No Lean file
changed; the tree stays at `ed6783d`.

**The proposition.** For a square `s = t²` let `U` be the subgroup of `A = F_{s^3}^*/F_s^*` of order
`t²+t+1`; its cosets are Baer subplanes of `PG(2,s)`. Then for every `a ∈ A` the set `ν⁻¹(aU)` is a
union of `H`-orbits of type `(t+1, s+t+1)` with respect to the lines of `PG(2,s^2)`, with
`(t²+t+1)(s²−s+1)` points. The paper now states this as Proposition 2.12 and proves it at the end of §6
in five lines: a line of `PG(2,s)` meets one coset of `U` in `t+1` points and every other coset in one,
so `ψ(B) = tψ(x₀)` for every character `ψ ≠ 1` trivial on `U`; (eq:F) then gives
`ψ(F) = ψ(−s(ax₀⁻²U))`, both sides vanish for `ψ` not trivial on `U`, and comparing augmentations gives
`F = (s+t+1)A − s(ax₀⁻²U)`.

**What the paper now says.** The abstract, §1.2, §1.3, Remark 6.1(4) and §13 no longer present the
exceptions as sporadic: the Baer family occurs at every square `s`, the index-3 orbits are further
examples at `s = 16, 25, 64`, the `s = 4` index-3 orbits are the case `t = 2` of the Baer family, and the
`s = 9` index-7 example of §13 is its case `t = 3`. §12 and §15 name the family as the subfield family,
cite [DGM+08, Table 1] for its `s = 9` member, and claim the derivation, not priority. The numbers
`(3,7)` at `s = 4` and `(4,13)` at `s = 9` were already in the paper; the new cases are `(5,21)` at
`s = 16`, `(6,31)` at `s = 25`, `(8,57)` at `s = 49`, `(9,73)` at `s = 64` and `(10,91)` at `s = 81`.

**The check.** Two independently written programs in `verification/baer/` compute the intersection
numbers of `ν⁻¹(U)` for `s = 4, 9, 16, 25, 49, 64, 81`; both values are `t+1` and `s+t+1` in every case.
`baer_brute.py` repeats the count at `s = 4` and `s = 9` by direct incidence over all 273 and 6643 lines
instead of through the group ring. `verification/baer/BAER_CHECK.log` is the output; `VERIFICATION.md`
§11 records what the check does and does not establish. The paper's §9, §10 and §11 and `REVIEW_TRIAGE.md`
§9 were updated to match.

**What did not change.** No numbered statement other than the new Proposition 2.12; no Lean declaration;
no computed number of the paper. R3 (semiprimitive novelty), R4 (the three-line planar-size proof) and R7
(the even-`s` form into Theorem 2.4) remain open for the author.

## 36. Layer 5's other half: witnesses that the hypotheses are inhabited (8 December 2026, v1.19.3)

The author asked for the witness pass on the v1.19.1 hand-back ("Do that now", 2026-12-07T21:58Z). The
mutation half of layer 5 was already in the record; the satisfiability half had been skipped by
`runall.sh --fast` and named as a coverage hole. It has now been run on the tree at the pin, in three
passes on jack, 22:16–00:40 UTC. No Lean file changed; the tree stays at `ed6783d`.

**Method.** The harness builds the statement itself, `∃ <every in-scope section variable and binder of the
theorem>, True`, places it after the declaration, and has a local model propose concrete witnesses; only
Lean decides, and every certificate is a compiled `example` in a copy of the file. Deterministic patterns
are tried before any model call. Two harness defaults written for the inner-product papers were corrected
during the pass and the correction is part of the record: the type slot defaulted to `ℚ` and now picks
`ZMod 2` (a field) or `Multiplicative (ZMod 2)` (a group) where the statement needs `Fintype`, and the
model's hints name the same two types.

**Result.** 101 of the 211 theorems are SAT-CERTIFIED (54 by a deterministic witness, 47 by a model
witness), 110 unresolved, 0 statement-invalid, 0 model error. Of the 72 theorems without a propositional
hypothesis 61 certify; of the 139 that carry one, 40 do. Of those 139, 71 pin `Nat.card` of the ambient
field and none of the 71 certifies, while 40 of the other 68 do.

**Why the 110.** 71 need a finite field of a prescribed size, 14 one of a prescribed characteristic and
size, 13 an inhabited witness for the tree's abstract `Plane` (the formalised Lemma 2.6 and its
neighbours), 9 a number field or a height-one prime of ℤ, and 3 are witness-search misses with no field
involved. The first two are one obstruction: at Mathlib `1ccd71f89cbb`, `GaloisField p n` carries no
`Fintype` instance, so `ZMod 2` and `ZMod 3` are the only nameable finite fields (`#synth Fintype
(GaloisField 2 6)` fails; `Field (ZMod 2)`, `Fintype (ZMod 2)`, `CommGroup (Multiplicative (ZMod 2))`
resolve). That is 85 of the 110.

**What it establishes.** For 101 statements, Lean has been shown a model of the hypotheses, so they are not
vacuously true for want of an instance. For the 110 it establishes nothing, and it is not evidence of
contradiction — layer 9 finds 0 contradictory hypothesis sets in the same 211. The missing part is a
library instance, not an idea, and the paper's §11 now says so instead of saying the half was not run.

**Records.** `verification/battery/SAT_REPORT.md` (the write-up), `SAT_RESULTS.jsonl` (211 rows),
`SAT_TABLE.md` (the per-statement lists), `FIELDS_AT_PIN.log` and `fields_at_pin.lean.txt` (the `#synth`
check). `LEAN_BATTERY.md` §5b, `VERIFICATION.md` §5 and the paper's §11 carry the counts.

## 37. R3, R4 and R7: the last three review findings applied (8 December 2026, v1.19.4)

The author's instruction (task #31, DM message 16029190, "Can you fix all of these to your suggestion")
applies the three findings that were left to him at v1.19.3. R2 had been applied at v1.19.2; with these
three, every finding of the fourth review that changes the text is closed.

**R3 (novelty scope).** §12's list of new claims keeps the norm interpretation, the conic description,
Theorem 2.5, Theorem 2.8 and the applications, says in one sentence that the novelty claimed is that of
Theorems 2.5 and 2.8 and of the applications, and describes the even-`s` reading as the second clause of
Theorem 2.4 rather than a separate construction. The index-3 sets are named as the classical semiprimitive
two-weight case in §1.3, Remark 6.1(4) and §12 — Baumert–McEliece [BM72], one of the two infinite families
of Schmidt–White [SW02] — so that only the exhaustive count for `s = 4` is claimed in that family.

**R4 (the planar-size count).** §7 no longer rests the count on the unrefereed self-citation [Bal26]. The
sentence now proves it: with `k` the size of the planar set and `x`, `y` the numbers of `m`- and `n`-lines,
the flag count gives `x + y = s⁴ + s² + 1` and `mx + ny = k(s² + 1)`, the count of point pairs on common
lines gives `C(m,2)x + C(n,2)y = C(k,2)`, and eliminating `x`, `y` leaves
`k² − (1 + (m+n−1)(s²+1))k + mn(s⁴+s²+1) = 0`; for the Tallini Scafati values `m = (s−1)²/2`,
`n = (s²+1)/2` the roots are `m(s²+s+1)` and `n(s²−s+1)`, because `m + n − 1 = s² − s` and the two roots
have that product and that sum. Checked symbolically before the build; at `s = 9` the roots are 2912 and
2993, the sizes §8 uses.

**R7 (where the even-`s` result is stated).** Theorem 2.4 now carries the even-`s` clause: `B·B = B + 2E`
with `E = {yz : y, z ∈ B, y ≠ z}` of size `s(s+1)/2`, so `ν(ℓ)` is `aB` counted once and the
`s(s−1)/2` points of `a(A∖(B∪E))` counted twice. The derivation stays in Remark 4.4 (squaring is an
automorphism of `K` fixing `F` setwise, `B^[2] = B`), and the proof of Theorem 2.4 now points there; the
abstract and §1.2 already carried the two-parity statement.

**Records.** `REVIEW_TRIAGE.md` rows R3, R4 and R7 and its new §10; [BM72] added to the references (21);
§11's layer-15 bullet now says twenty-one references; `VERIFICATION.md` §12 and the counts in §1 and §6;
`PIN.md` and `README.md` (21 pages, new hashes). No Lean file changed; the tree stays at `ed6783d`, and
the paper's §10 and §11 keep saying that the tree's Theorem 2.4 is odd-`s`.

**Build and gate.** `paper/build_singer.py`, two `xelatex` runs, 21 pages; `paper/check_paper_format.py`
0 fails (abstract 249 words, 14 numbered sections, 21 references, hand-check clause present, AI paragraph
185 words, no placeholders, no `??`, no missing glyph, no undefined control sequence). The one known
house-checker false positive (`v1.0.1` in two references) is unchanged and recorded in VERIFICATION §6.

## 38. The `Fintype` obstruction and the mutant hole (8 December 2026, v1.19.5)

The author's instruction (task #31, DM message 16044084, "Yes start with that", after his tap on the
two-button question about the three limits recorded at v1.19.4) closes two of the limits and leaves the
third where it was.

**Layer 5, the 85.** The witness pass left 85 statements unresolved for one reason — a statement that
prescribes the order or characteristic of its ambient field needs a model, and at the pin
`GaloisField p n` has no `Fintype` instance. It is an instance, not a theorem: the type already carries
`Field`, `CharP`, `Finite`, `FiniteDimensional` and `IsSplittingField`, and `Fintype.ofFinite` supplies
what is missing noncomputably. Instantiating the harness's existential by hand with `E := GaloisField p n`
and the cardinality hypothesis discharged by `GaloisField.card` gives **28 compiled witnesses** — a
deterministic pass, no model in the loop — so layer 5 reads **129 of 211 certified** and 82 unresolved.
The 57 remaining in that group each need more than a field (a non-trivial multiplicative character 30, an
additive character with `FactorsThroughTrace` 8, an element of prescribed trace or norm 12, a unit group
or quotient 7), which is a Lean term per row rather than an instance. Files:
`verification/galois/GALOIS_WITNESS.lean` and `.md`; the row-level reasoning is in `LEAN_BATTERY.md` §5b
and `SAT_REPORT.md`'s addendum; the paper's §11 carries the corrected counts.

**The mutant hole.** `lemma14_divisibility` produced no mutant in the battery — a generator coverage hole,
not a property of the theorem. Three mutants are now written by hand against its statement: conclusion
`(n-m) ∣ (q+1)`, conclusion `(n-m) ∣ (q*q)`, hypothesis `n < m`. All three are rejected by Lean at the pin
(`verification/galois/mutants/`, diffs plus compiler logs), so the formalised Lemma 2.6 has killed-mutant
evidence and the sentence in `LEAN_BATTERY.md` §5 and in the paper's §11 that made it the exception is
corrected. The other 25 no-mutant declarations are unchanged.

**Layer 13 is not lifted.** The kernel-checked `R↔B` comparison still is not run. Its two reachable rows
each need formalisation work that is not a by-product of this pass: P2's class-sum form needs the sum over
`Eˣ/Kset` (a fibre-count lemma and a quotient sum), and P4's arbitrary-line form needs the shift
`2A − (bB₀)² = b²(2A − B₀²)` as a declaration. The record therefore keeps saying layer 13 is textual.

**Build and gate.** `paper/build_singer.py`, two `xelatex` runs, 21 pages; `paper/check_paper_format.py`
0 fails (abstract 249 words, 14 numbered sections, 21 references, hand-check clause present, AI paragraph
185 words, no placeholders, no `??`, no missing glyph, no undefined control sequence). The one known
house-checker false positive (`v1.0.1` in two references) is unchanged and recorded in VERIFICATION §6.
No Lean file of the paper's tree changed; the two new artifacts live under `verification/galois/`.

## 39. The blind delta read of the changed text (8 December 2026, v1.19.6)

After the v1.19.5 hand-back the author asked two questions in the DM — how confident the formalisation
makes the mathematics, and how confident the paper is with its reviews — and, told that the one gap was a
blind read of the text as it now stands (every review predates v1.19.2 and v1.19.4), he answered "Yes run
it" (DM message 16053156, 2026-12-08T02:07Z). Two independent reads were commissioned, one per model
family, each given the full source, the typeset PDF and a unified diff of the paper text from v1.19.0 to
v1.19.5, and told to attack only the changed material and to check every number themselves.

**What they returned.** Both found the same central defect and neither found a false theorem. Gemini Neon
reported one MAJOR and four MINOR; GPT-6.2 reported nine MINOR and one NIT (its first attempt handed the
task back with a headline and no table, which was sent back for the table). The MAJOR: Theorem 2.4
stated "let `B` be a line", while the new even-`s` clause `B·B = B + 2E` is true only for the trace-zero
line — for a translate `B' = cB` one has `B'·B' = c²(B·B) = cB' + 2c²E`, so the line in the product is
`cB`, not `B'`; the reviewer exhibited it at `s = 2` (`B = {3,5,6} ⊂ Z₇`, `B' = 1 + B`, `B'^[2] ≠ B'`).
The identity `ν(ℓ) = a(2·PG(2,s) − B·B)` itself survives for every line, with `a` absorbing the shift;
it is the display that was false as written. Applied: Theorem 2.4 and the two sentences of §1 that
introduce `B` now say `B = {y ∈ A : Tr_{K/F}(y) = 0}`, the trace-zero line, and the abstract says so too.

**The other findings, all text-level, all applied unless noted.**
- §1 said "the cosets of the subgroup of `A` of order `t²+t+1`, the Baer subplanes of `PG(2,s)`, are
  further `H`-invariant two-intersection sets", conflating a coset of `A` with its preimage in
  `PG(2,s²)`; the abstract's "the Baer subplanes of `PG(2,s)` give" overstates to all Baer subplanes,
  of which there are 360 at `s = 4` while only the three Singer cosets are proved. Both now say the
  preimages under `ν` of the cosets (the Baer subplanes of the Singer model).
- §7's new proof said "counting the flags gives `x + y = s⁴+s²+1`"; that equation counts lines. Fixed.
- §9 said the Baer check intersects `ν⁻¹(U)` "with all `s²+s+1` lines"; `PG(2,s²)` has `s⁴+s²+1` lines.
  The computation uses one representative per orbit; the sentence now says so.
- §6's proof of Proposition 2.12 now says why `F_{t³}*` maps onto a subplane of `PG(2,t²)` (the two
  fields meet in `F_t`), and calls `λA` a multiple of the group-sum element, not "of the augmentation".
- §13 opened a paragraph with "The Baer family is not the only further kind" and then gave a Baer
  example; the sentence is gone.
- §12's recap (novelty = Theorems 2.5 and 2.8 and the applications) omitted the norm interpretation and
  the square locus claimed in the sentence before it; the recap now lists them. §1's "its reading in
  characteristic two" gained "(the second clause of Theorem 2.4, not a separate construction)", and
  "what is new there is the exhaustive count for `s = 4`" became "only the exhaustive count".
- The abstract's congruence sentence said "congruent to its size", ambiguous between `K` and `S`; now
  "to the size of its image".
- §10's even-`q` synopsis said `χ(c²+c+e)` "is constant on each of the two cosets"; the sums over the
  two cosets of `I = {c²+c}` are what is opposite (`T(0) + T(u) = 0`). Rewritten.
- §11's Layer 9 bullet (152/59) sat beside Layer 5's (139/72) with no explanation; it now says the two
  are differently taken partitions of the same 211.
- §15 said Theorems 2.5 and 2.8 "rest on prose and computation and have no Lean counterpart", which
  contradicts §10 and §11 on Theorem 2.5's partial tree; it now separates the part that is formalised.
- Not applied: "on jack" in §11 (host nicknames are the series' convention), and a suggestion that the
  §1 sentence defining the Gauss period misstates it (it defines the period, correctly).

**Build and gate.** `paper/build_singer.py`, two `xelatex` runs, 21 pages; `paper/check_paper_format.py`
0 fails (abstract 250 words, 14 numbered sections, 21 references, hand-check clause present, AI paragraph
209 words, no placeholders, no `??`, no missing glyph, no undefined control sequence). No Lean file
changed; the tree stays at `ed6783d`, and its Theorem 2.4 remains odd-`s` with `B` the trace-zero line,
which is now the paper's statement too.

## 40. The residual rows of the round-9 read (8 December 2026, v1.19.7)

A row-by-row re-check of the round-9 findings against the shipped v1.19.6 text, at the author's question
"were all the Neon edits added", found four places where the round-9 dispositions recorded an intent the
text did not carry. The re-check was done against the text of the tag, not against the fix list.

- Remark 6.1(4) still opened "for square `s` the Baer subplanes of Proposition 2.12 are further sets",
  although the abstract, §1 Results and §13 had been changed to the preimages `ν⁻¹(aU)`; it now says
  "the preimages `ν⁻¹(aU)` of the Baer subplanes of Proposition 2.12 are further sets".
- §1 *What is not claimed* still claimed "what is new there is only the exhaustive count for `s = 4`",
  while §12's list of new claims had dropped the count; the clause is deleted rather than restored, so no
  priority is claimed for the enumeration anywhere. The count is reported as a check in §6.
- §11's Layer 4 bullet said "the 146 declarations that carry hypotheses" beside Layer 5's 139 and Layer 9's
  152 with no base; it now says "the 146 of the 267 declarations", and the Layer 9 parenthetical adds that
  the 146 counts declarations rather than theorems.
- §1 Results used `A` before §2 defines it; the first use now reads "where `A = F_{s³}*/F_s*` is the Singer
  group".

Declined on the record: Neon's "on jack" in §11 — host nicknames are the series' convention. The
row-by-row record is `REVIEW_TRIAGE.md` §12.

**Build and gate.** `paper/build_singer.py`, two `xelatex` runs, 21 pages; `paper/check_paper_format.py`
0 fails (abstract 250 words, 14 numbered sections, 21 references, hand-check clause present, AI paragraph
209 words, no placeholders, no `??`, no missing glyph, no undefined control sequence). No Lean file
changed; the tree stays at `ed6783d`. The deposit was rebuilt over the same file list with the changed
records and the new `REVIEW_TRIAGE.md` §12.
