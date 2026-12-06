# PIN — the Singer-norm Lean tree (partial)

| | |
|---|---|
| repository | https://github.com/jpbald93/singer-norm-two-intersection-sets --- public; the tag of record is the release that carries `Paper-Singer-deposit.zip`, and `lean/` is the tree inside the deposit, and `lean/PIN.md` pins it |
| toolchain | `leanprover/lean4:v4.25.0` |
| Mathlib | commit `1ccd71f89cbbd82ae7d097723ce1722ca7b01c33` (tag `v4.25.0`) |
| build | `lake build SingerNorm` with the `SingerNorm` oleans removed: **3233 jobs, exit 0** (`BUILD.log`) |
| warnings | 19 (Lean's unused-section-variable and unused-simp-argument lint; 15 pre-existing in `Basic.lean`, `Singer.lean`, `HasseDavenport.lean`, 2 in `Trace.lean`, 1 in `Fourier.lean`, 1 in `Instantiation.lean`; `Coefficients.lean` adds none) |
| axioms | 111 `REQUIRED` declarations, every one on a subset of `[propext, Classical.choice, Quot.sound]` (`AXIOMS.log`) |
| sorries | none; the gate fails on `sorry`, `admit`, `native_decide` and on the `#print axioms` escapes |
| tamper | 27/27 planted defects rejected, real tree byte-identical (`tests/tamper.sh`) |

## Scope

This tree is **partial**: it proves Lemma 1.5 in full; Lemma 1.6 in the representative form, for `E` of
order `q^3` with `q = p^n` an arbitrary prime power; Lemma 1.7 in the case `m = 2` over odd `q`; the
counting step of Theorem 1.1 (the trace-zero counts and the line `ℓ₁`); the Fourier inversion on a finite
abelian group and its instantiation at `A = E^*/F_s^*`; and, since 6 December, the coefficient side
`2A − B·B` together with the line `B` of `PG(2,s)` (see `COVERAGE.md` and `THEOREM_11_SCOPE.md`). What it
does not do is the analytic identity `ψ(ν(ℓ₁)) = −ψ(B)²` — the division by `|K^*| = q − 1` — nor the
transport of `ν(ℓ₁)` into `Z[K^*/F_s^*]`, so Theorem 1.1 itself is not formalised.
