# LAYER 13 — blind re-statement and comparison

Paper `paper/PAPER.md` at `af3c5a9`; tree at Lean `ed6783d`, tag `v1.18.0`. Run 2026-12-07.

## What this layer asks

Layers 1–9 show the proofs are accepted and the axioms standard. None of them shows that the Lean
statement **means what the prose says**. Layer 13 attacks that gap: strip the code out of the paper,
have a model that has seen nothing but the mathematics restate every numbered result, then compare the
restatement with the Lean statement, row by row.

## Stage 1 — the blind text

`AFM/tools/blind_md.py paper/PAPER.md ` → 48,936 characters of prose and mathematics. It drops the
two sections that talk about the formalisation (Verification of the computations; Acknowledgements and
use of AI), every fenced block, every `File.lean` name, every repository URL and pin, and any sentence
that still names the formalisation (3 sentences dropped). Leak check: no occurrence of a Lean
identifier, no `SingerNorm`, no `github`, no version token outside the two references' own titles and
tags. The file the writer received carries the sha256 `1478c371…`.

## Stage 2 — the blind writer

**Instrument: Research Argon (`gpt-6-astra`)**, a model that wrote neither the paper nor the tree and
did not see the reviews. It received the file only, with the instruction to restate the eleven numbered
results, mark `AMBIGUOUS` where the prose admits two readings and `UNDEFINED` where a symbol is used
before it is defined, and to say what each statement does **not** say. It self-reports reading nothing
else; the thread (`ch_f02fcc3f3e246e590bbdb793ad0c4728`) is the audit trail.

It produced five parts (messages 15961032, 15961136, 15961232, 15961330, 15961450), 11 restatements
plus a conventions block and a dependency list. Two of its unforced readings are worth recording as
evidence that the exercise was not a formality:

- it derived, from the prose alone, that the shift in Theorem 2.4 is `a = ν(c)b⁻²` when `B = bB₀` and
  `ℓ = cℓ₁` — the step L14-F2 shows the tree does not formalise;
- it observed that summing Singer's lemma over field **elements** gives `(Q′−1)g_Q(χ)/Q′` while the
  paper sums over **classes** and gets `g_Q(χ)/Q′`, and that both are consistent. The tree's
  `singer_sum` is the element-sum form with the factor `(q−1)/q`, i.e. exactly the identity the blind
  reader derived — an independent confirmation that the Lean form is the paper's, written differently.

## Stage 3 — pairing

Built by this auditor from the paper's statement list, not by the writer and not by a model that wrote
either side.

| pair | paper | Lean declaration(s) |
|---|---|---|
| P1 | Lemma 2.1 (norm map) | `nuBar`, `mem_fibre_iff`, `card_H` |
| P2 | Lemma 2.2 (Singer) | `singer_sum` |
| P3 | Lemma 2.3 (Davenport–Hasse) | `hasse_davenport_two`, `hasse_davenport_two_even` |
| P4 | Theorem 2.4 (norm image of a line) | `transCoeff_eq_twoAminusBB`, `transCoeffMul_eq_mulShift_twoAminusBB`, `exists_transCoeffMul` |
| P5 | Theorem 2.5 (congruence) | `congruence_final` (the last step only) |
| P6 | Lemma 2.6 (divisibility) | `Plane.lemma14_divisibility` |
| P7 | Lemma 2.7 (mod `p` classification) | — |
| P8 | Theorem 2.8 (classification) | — |
| P9 | Corollary 2.9 (no order-`p²−p+1` collineation) | — |
| P10 | Lemma 2.10 (dual set) | — |
| P11 | Proposition 2.11 (`s = 9`) | — |

## Stage 4 — comparison

**Method deviation, stated.** The skill's stage 4 has the comparer prove `R→B` and `B→R` in Lean with
nothing but unfolding. That was not done: the blind writer produces prose, not Lean, and its runtime has
no Lean. The comparison below is **textual against the exact signatures** printed by `#check` at the pin
(`scratch/Checks.lean`, output in `lean/CHECKS.log`). It is weaker than a kernel-checked comparison and
is recorded as such: this paper's layer 13 is a `STATEMENT-LEVEL, NOT KERNEL-CHECKED` run.

| pair | blind restatement | Lean statement | R→B | B→R | verdict |
|---|---|---|---|---|---|
| P1 | `ν: G → A` is a **surjective** homomorphism, `|H| = M`, and the `H`-orbit of `g` is `ν⁻¹(ν(g))` | `nuBar : Eˣ ⧸ Lᵤ →* Eˣ ⧸ Aᵤ`; `mem_fibre_iff`; `card_H` (`2 ≤ s`, `|E| = s⁶`) | yes | **no** — nothing in the tree says the image is `K^*/F_s^*`, and the codomain is larger | **NARROWER (R).** Difference REAL, not an artefact: a reader of the Lean who tracks the codomain sees a different group. Recorded as L14-F1 |
| P2 | for `[F_Q:F_Q′] = 3`, `χ ≠ 1` trivial on `F_Q′^*`, `Σ_{[x]∈D} χ = g_Q(χ)/Q′` | `singer_sum`: `Σ_{x, tr3 x = 0} χ x = (q−1)/q · gauss χ ψ`, `χ ≠ 1`, `χ = 1` on `F_q^*`, `ψ` factoring through the trace, `|E| = q³` | yes (multiply by `q−1`, `q = Q′`) | yes (divide) | **SAME** — the two differ only in summing over elements or classes, which is the `q−1` factor |
| P3 | every `m ≥ 1`, `g_{Q^m}(χ∘N) = (−1)^{m−1} g_Q(χ)^m` | `m = 2` only, at every `q` (odd: `hasse_davenport_two`; `q = 2^n`: `…_even`) | n/a | n/a | **NARROWER (R)** — the statement is formalised for the case the proof uses. Already recorded (L14-F4) |
| P4 | **every** line `B` of the small plane, **every** line `ℓ` of the large, `∃a` with `ν(ℓ) = a(2A − B·B)`; conic clause for odd `s` | `transCoeff = twoAminusBB lineB` and `transCoeffMul c = mulShift (ν c) (twoAminusBB lineB)`, both under `p ≠ 2` | yes for `B = ` the trace-zero line, `p ≠ 2` | **no** — arbitrary `B` needs the shift `2A − (bB₀)² = b²(2A − B₀²)`, and even `s` is not covered | **NARROWER (R)**, two ways: `p ≠ 2`, and `B` fixed. Recorded as L14-F2, F3 |
| P5 | for `K = ν⁻¹(S)` of type `(m,n)`, `n−m = p^j` ⇒ every small-plane line meets `S` in `|S| mod p^{⌈j/2⌉}` | `congruence_final` is the last arithmetic step from `N T(a) ≡ |T| (mod p^f)` | the step, with its hypotheses | **no** | **UNPAIRED at statement level** — the tree has the layers, not the theorem. Already recorded |
| P6 | `n−m ∣ q` in `PG(2,q)`, and `n−m = 1` forces `|K| = 1` or `|K^c| = 1` | `Plane.lemma14_divisibility`: `0 < q`, `m < n`, both values occur ⇒ `(n−m) ∣ q` | yes | no (second sentence) | **NARROWER (R)** — already recorded |
| P7–P11 | the five statements with no Lean counterpart | — | — | — | **unpaired**; the paper's §7 and `COVERAGE` say so |

Summary: `SAME` 1, `NARROWER (R)` 4, `UNPAIRED` 6. No row is `STRONGER` in the sense of the Lean
claiming more, and none is `DIFFERENT`.

## What the blind restatements added to the record

| finding | what the blind text shows | disposition |
|---|---|---|
| L13-F1 | `ν(ℓ)` is "the norm image" and the prose writes it as a set; only the coefficient form makes it a multiset. A formaliser who reads "image of a line" as a set loses the multiplicities. | The Lean is on the multiset side (`transCoeff` is a coefficient function), so the tree is right; §2 gains half a sentence saying that `ν(ℓ)` is a multiset throughout. No change to any statement |
| L13-F2 | The conic clause of Theorem 2.4 is a statement about `B` only, not about `ℓ`, and the external-points count is `s(s−1)/2`; the blind writer had to reconstruct both from the proof. | Already recorded as not formalised (D11); §2's remark after the theorem is unchanged |
| L13-F3 | Lemma 2.2's sum is over **classes**, and the `(Q′−1)` factor of the element sum is invisible in the paper's display. | The tree proves the element-sum form, which is the two sides multiplied by `Q′−1`; no change — the paper's display is right and the tree's form is equivalent, and `lean/COVERAGE.md` now names the form |
| L13-F4 | In Theorem 2.8 "These `p²+p+1` sets are Hermitian curves" counts the inverse images only; including the complements doubles the count. A reader can take the sentence either way. | **Wording corrected** in §6: "these `p²+p+1` sets, and their complements". Not a numbered statement's content — the theorem's equivalence is untouched |

## What this layer does not establish

That the Lean *means* the paper where a row is `SAME`. A textual comparison of signatures cannot rule
out a mis-translation of a hypothesis that both readings share. The kernel-checked `R↔B` comparison,
which is the skill's actual instrument, was not run: it needs the blind writer to produce Lean, which
needs a Lean runtime on its side. That is the one layer of the fifteen this paper carries at reduced
strength, and §10 says so in the paper's own words.
