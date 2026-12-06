# PIN — the Singer-norm Lean tree (partial)

| | |
|---|---|
| repository | https://github.com/jpbald93/singer-norm-two-intersection-sets --- public; the tag of record is the release that carries `Paper-Singer-deposit.zip`, and `lean/` is the tree inside the deposit, and `lean/PIN.md` pins it |
| toolchain | `leanprover/lean4:v4.25.0` |
| Mathlib | commit `1ccd71f89cbbd82ae7d097723ce1722ca7b01c33` (tag `v4.25.0`) |
| build | `lake build SingerNorm` from an empty `SingerNorm` build: **3232 jobs, exit 0** (`BUILD.log`) |
| warnings | 19 (Lean's unused-section-variable and unused-simp-argument lint; 15 pre-existing in `Basic.lean`, `Singer.lean`, `HasseDavenport.lean`, 2 in `Trace.lean`, 1 in `Fourier.lean`, 1 in `Instantiation.lean`) |
| axioms | 98 `REQUIRED` declarations, every one on a subset of `[propext, Classical.choice, Quot.sound]` (`AXIOMS.log`) |
| sorries | none; the gate fails on `sorry`, `admit`, `native_decide` and on the `#print axioms` escapes |
| tamper | 24/24 planted defects rejected, real tree byte-identical (`tests/tamper.sh`) |

## Scope

This tree is **partial**: it proves Lemma 1.5 in full; Lemma 1.6 in the representative form, for `E` of
order `q^3` with `q = p^n` an arbitrary prime power; and Lemma 1.7 in the case `m = 2` over odd `q` —
the quadratic-extension model `F_q ⊂ F_{q^2}` with its relative trace and norm, both counts
(`count_in_Ksub`/`count_in_K`: `#{y ∈ K : y(u−y) = v} = 1 + χ₂(u²−4v)`;
`card_fibre`: `#{x ∈ E : Tr x = u, N x = t} = 1 − χ₂(u²−4t)`), and the relation itself
(`hasse_davenport_two`: `∑_x χ(N x) ψ(Tr x) = −(∑_y χ y ψ y)²` for every nontrivial `χ` and every `ψ`).
In `Trace.lean` it proves the counting step of the proof of Theorem 1.1: for a field with `q^3` elements
and `q = p^n`, the trace `x + x^q + x^(q^2)` is onto `F_q` and has exactly `q^2` zeros (`card_ker_tr3`),
which gives `s^4` zeros over `L = F_{s^2}` (`card_trace_zero_E`) and `s^2` over `F_s`
(`card_trace_zero_K`); the trace-zero units number `q^2 − 1` (`card_traceZero_units`), and `F_q^*` acts
freely on them, so they fall into `q + 1` orbits (`card_traceZero_orbits`) — at the paper's parameters
the line `ℓ₁` of `s^2 + 1` points (`card_line_E`), i.e. the trace-zero set is `s^2 − 1` copies of it.
In `Fourier.lean` it proves the Fourier inversion on a finite abelian group in the form the proof of
Theorem 1.1 uses: two integer-valued functions with the same character sums at every nontrivial
character and the same augmentation are equal (`eq_of_fourier_eq_int`, on top of the two orthogonality
relations `MulChar.sum_eq_zero_of_ne_one` and `sum_char_eq_zero`). In `Instantiation.lean` it instantiates the inversion at `A = E^*/F_s^*` (`fourier_at_A`) and proves the
identification of the character of the norm image with the character sum over the set
(`char_sum_fibre`, `char_sum_normImage`), i.e. `ψ(ν(ℓ₁)) = ∑_{x∈ℓ₁} χ(x)` for the character `ψ` and
`χ = ψ∘N`. It proves nothing of Theorem 1.1 beyond the counting step and those two pieces, and nothing
of Theorem 1.3: the coefficient side (`2A − B·B` as a function on `A`) and the division by
`|K^*| = q − 1` are not formalised (`THEOREM_11_SCOPE.md` prices the four
pieces), and the `m = 2` case of Lemma 1.7 is proved over odd `q` only. `COVERAGE.md` is the statement
sheet. The paper cites only what the tree proves.

## Sources

```
sha256  0e068fe3f88898d38c05f324057b76f83c52d72d5cc52c4a132bdec62c4721b6  SingerNorm/Basic.lean
sha256  e13e93a844a9f9da8853c4ac81813bd2ff88a2b4d4c15d5c991e0e788432d045  SingerNorm/Singer.lean
sha256  9cd45946525583c0872e7672c23f4d0d9b675b7fd66cfce33d6db01e32bb4901  SingerNorm/HasseDavenport.lean
sha256  2346c7fca337b81ae71edde0e7396cb032c2842e11a12ac89a51c8a1f75a9373  SingerNorm/Fourier.lean
sha256  5ed61e69450333b6e6fb8eee69ebd2a3f926b02abbaa082875b74a48d2dfcd06  SingerNorm/Instantiation.lean
sha256  d2b219c402bddc409595bce7bb344316bf53317f3a0bf601509618946efe006c  SingerNorm/Trace.lean
sha256  da237f0b9b968a2d6cea495ab423804a69f429fd75fc7e917e7cb87d87de3224  gate.sh
sha256  0e564f1ad9788507bb472a340b94e01ac6293cfbb1e10b8b5385b7b953fbf969  tests/tamper.sh
```
