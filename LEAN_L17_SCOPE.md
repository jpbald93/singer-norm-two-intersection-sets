# Lemma 1.7 (Hasse–Davenport): what it needs, and why it is not in the tree

*Scope note, 6 December 2026. This is a plan, not a proof: nothing here is formalised, and the paper's
statement that Lemma 1.7 is not machine-checked stands.*

## The statement, in the case the paper uses

Lemma 1.7 of the paper: if `χ` is a nontrivial character of `F_Q^*` and `F_{Q^m} ⊇ F_Q`, then
`−g_{Q^m}(χ∘N) = (−g_Q(χ))^m`. The proof of Theorem 1.1 uses only `m = 2`, with `Q = s³`:

> `K = F_{s³}`, `E = F_{s⁶} = K²`, `χ ≠ 1` a multiplicative character of `K^*`, `ψ ≠ 1` additive on `K`,
> `χ_E = χ∘N_{E/K}` and `ψ_E = ψ∘Tr_{E/K}`. Then
> `g_E := Σ_{x∈E} χ_E(x) ψ_E(x) = −(Σ_{y∈K} χ(y) ψ(y))²`.

## What Mathlib has, at the pin `1ccd71f89cbbd82ae7d097723ce1722ca7b01c33`

Present:

- `gaussSum χ ψ := ∑ a, χ a * ψ a` (`Mathlib.NumberTheory.GaussSum`), with
  `gaussSum_mulShift`, `gaussSum_mul` (the product formula `g(χ,ψ)·g(φ,ψ) = Σ_t Σ_x χ x · φ(t−x) · ψ t`),
  `gaussSum_mul_gaussSum_eq_card` (`|g|² = |R|` for `χ ≠ 1` and `ψ` primitive),
  `gaussSum_sq` (quadratic `χ` only), `gaussSum_frob`.
- `quadraticChar F : MulChar F ℤ` for a finite field of odd characteristic, and
  `quadraticChar_card_sqrts : #{x : F | x^2 = a}.toFinset = quadraticChar F a + 1`.
- `AddChar.IsPrimitive`, `AddChar.mulShift`, character orthogonality.

Absent: `grep -r "Davenport\|Hasse" Mathlib/NumberTheory/` returns nothing. The only Gauss-sum theory in
Mathlib is for the quadratic character; there is no result relating `g(χ∘N)` to `g(χ)`, and no Jacobi sums.

## The elementary proof for `m = 2`

Let `q = |K|` and let `χ₂` be the quadratic character of `K`. The argument below is the classical elementary
proof of Davenport–Hasse specialised to `m = 2`; I checked it against a hand computation at `q = 3`
(`g_E = 3 = −(−3) = −g_K²`).

1. **Decompose by the trace.** `g_E = Σ_{u∈K} ψ(u) · Σ_{x∈E, Tr x = u} χ_E(x)`, and
   `Σ_{x: Tr x = u} χ_E(x) = Σ_{t∈K} #{x ∈ E : Tr x = u, N x = t} · χ(t)`.

2. **Count the fibre of `(Tr, N)`.** For `u, t ∈ K`, an `x` with `Tr x = u` and `N x = t` is a root of
   `T² − uT + t` whose other root is `x^q`. With `Δ = u² − 4t`:

   - `Δ = 0`: one root `u/2 ∈ K`, and `x = x^q` — one solution;
   - `Δ` a nonzero square in `K`: both roots lie in `K`, so `x^q = x` is never the other root — none;
   - `Δ` a nonsquare in `K`: the two roots are interchanged by `x ↦ x^q` — two solutions.

   Every element of `K` is a square in `E` (for `c ∈ K^*`, `c^{(q²−1)/2} = (c^{(q−1)/2})^{q+1} = 1` because
   `q + 1` is even), so the polynomial always splits over `E` and the three cases are exhaustive. Hence

   ```
   #{x ∈ E : Tr x = u, N x = t} = 1 − χ₂(u² − 4t).
   ```

3. **Decompose `g_K²`.** `g_K² = Σ_{x,y∈K} χ(xy) ψ(x+y) = Σ_{u∈K} ψ(u) Σ_{x∈K} χ(x) χ(u−x)`, and counting
   the `x` with `x(u−x) = v` (substitute `z = u − 2x`: it is the count of `z² = u² − 4v`) gives

   ```
   #{x ∈ K : x(u−x) = v} = 1 + χ₂(u² − 4v).
   ```

   So `g_K² = Σ_u ψ(u) Σ_v (1 + χ₂(u²−4v)) χ(v)`.

4. **Match.** `Σ_t χ(t) = 0`, so the inner sum of step 1 is `−Σ_t χ₂(u²−4t) χ(t)` and that of step 3 is
   `+Σ_t χ₂(u²−4t) χ(t)`. The two differ by exactly the sign, whence `g_E = −g_K²`. ∎

The sign is not an accident of the writing: it is the difference between `1 − χ₂(Δ)` (Frobenius-conjugate
pairs in `E`) and `1 + χ₂(Δ)` (roots in `K`).

## What it would take in Lean

In order of difficulty:

| # | lemma | what it needs | cost |
|---|---|---|---|
| 1 | `sqrts_card` | `quadraticChar_card_sqrts` | free |
| 2 | `trace_norm_fibre`: the count of step 2 | a quadratic-extension model: `Ksub : Subfield E`, `Module.finrank ↥Ksub E = 2`, and the criterion `δ² = Δ ∈ K ⇒ (δ^q = −δ ↔ δ ∉ K)` | **the hard one** |
| 3 | `fibre_count_K`: the count of step 3 | `sqrts_card` plus the substitution `z = u − 2x` | moderate |
| 4 | `hasse_davenport_two` | the two decompositions (`Finset.sum_fiberwise` over `Tr`), `gaussSum_mul` for `g_K²`, and the match | moderate |

Estimate: 400–600 lines, dominated by (2). Note that the present tree works entirely inside `E` and never
forms `K` as a field — `Kset` is a `Set E` and `Kadd` an `AddSubgroup` — so step 2 also requires building
`↥Ksub` as a `Field` with `Algebra ↥Ksub E`, and porting `tr3`/`tr3_mul` to that interface. That
refactoring is the first session's work; the four lemmas are the second.

## Verdict

Not formalised, and not attempted beyond the plan above. The paper's §10 sentence — that Lemma 1.7 and the
valuation in `Z[ζ_N]` are missing, so Theorem 1.1 is not machine-checked — is still exactly right, and the
tree (47 declarations, gate PASS, tamper 7/7) is unchanged by this note.

## Update, later the same day: the model is built

The first session happened and was cheaper than estimated. The `Algebra ↥Ksub E` route was not needed:
`SingerNorm/HasseDavenport.lean` keeps everything inside `E` and takes `K = F_q` as a `Subfield E`, with
`tr2 x = x + x^q` and `norm2 x = x ^ (q+1)` as explicit maps. Built and proved:

- `Ksub` as a `Subfield E` with its closure lemmas, and `pow_q_sq` (`x ^ (q^2) = x`);
- `tr2`, `norm2` both landing in `Ksub`, and `tr2_add`;
- **lemma 3 of the table above**, `count_in_Ksub`: for any finite field of odd characteristic,
  `#{y : y(u−y) = v} = 1 + χ₂(u² − 4v)`, by the substitution `z = u − 2y` on top of Mathlib's
  `quadraticChar_card_sqrts` — and `count_in_K` instantiated at `K = ↥Ksub`.

Still open: lemma 2 (`trace_norm_fibre`, the count `1 − χ₂(u²−4t)`), which needs the fact that every
element of `K` is a square in `E`, and lemma 4 (the assembly). Two things worth recording: the model
turned out not to need `Algebra` or `finrank` at all, and the count assumes odd characteristic — so a
Hasse–Davenport built on it covers odd `q` only, whereas the paper's Lemma 1.7 is stated for all `q`.

## Update, second session: the fibre count is proved

`card_fibre` is in the tree: for `u, t ∈ K = F_q` and `E = F_{q^2}` with `q` odd,

```
#{x ∈ E : Tr x = u, N x = t} = 1 − χ₂(u² − 4t).
```

The proof is the one in step 2 above, made explicit. With `Δ = u² − 4t`, the map `x ↦ δ = 2x − u` is a
bijection from the fibre onto `{δ : δ² = Δ, δ^q = −δ}`; the count of that set is `1` when `Δ = 0`, `0`
when `Δ` is a nonzero square of `K` (a square root `z ∈ K` of `Δ` forces `δ = ±z ∈ K`, contradicting
`δ^q = −δ ≠ δ`), and `2` when `Δ` is a nonsquare (a square root `r ∈ E` exists by
`isSquare_of_mem_Ksub`, `r ∉ K` forces `r^q = −r` by `(r^q)² = (r²)^q = Δ = r²`, and every `δ` with
`δ² = Δ` is `±r`). `isSquare_of_mem_Ksub` is where the odd-characteristic hypothesis is used: for
`c ∈ K^*`, `c^((q²−1)/2) = (c^(q−1))^((q+1)/2) = 1`, and `(q+1)/2` is an integer only when `q` is odd.

So three of the four lemmas in the table above are proved (`sqrts_card` is inside `count_in_Ksub`), and
only the assembly — `hasse_davenport_two` — remains, together with the decision about the odd-`q`
restriction. Tree 64 declarations, gate PASS, tamper 11/11.

## Update, third session: the assembly is proved

`hasse_davenport_two` is in the tree. For every nontrivial multiplicative character `χ` of `K = F_q` and
every additive character `ψ` of `K`, with `q` odd and `E = F_{q^2}`,

```
∑_{x ∈ E} χ(N x) ψ(Tr x) = − (∑_{y ∈ K} χ(y) ψ(y))².
```

The proof is the four-step plan above, made explicit and with no appeal to any Hasse–Davenport library:

1. **Decompose over the trace.** The trace is surjective (`tr2_surj`, `x = u/2` works), so the sum over `E`
   is `∑_{u ∈ K} ψ(u) · ∑_{Tr x = u} χ(N x)` (`Finset.sum_fiberwise`).
2. **The inner sum.** Grouping the fibre by the value of `N` (`sum_comp_eq_sum_card_mul`, the level-set
   identity `∑ w(g a) = ∑_b #{a : g a = b} · w b`) and inserting `card_fibre` gives
   `∑_t (1 − χ₂(u²−4t)) χ(t)`, which is `−∑_t χ₂(u²−4t) χ(t)` because `∑ χ = 0` for nontrivial `χ`.
3. **Expand `g_K²`.** `(∑ χψ)² = ∑_{x,y} χ(x)χ(y)ψ(x+y)`; reindexing `y ↦ u = x + y` and swapping the sums
   gives `∑_u ψ(u) ∑_x χ(x)χ(u−x)`, and `χ(x)χ(u−x) = χ(x(u−x))` turns each inner sum into
   `∑_t #{x : x(u−x) = t} χ(t) = ∑_t (1 + χ₂(u²−4t)) χ(t) = +∑_t χ₂(u²−4t) χ(t)`.
4. **Match.** The same sum `U(u) = ∑_t χ₂(u²−4t) χ(t)` appears with opposite signs, so `g_E = −g_K²`.

So all four lemmas of the table above are now proved, and the `m = 2` case of Lemma 1.7 is formalised over
odd `q`. What remains for Theorem 1.1 is not this lemma but the passage from it to the group ring: the
identification of the trace-zero set with `q−1` copies of the line, the Fourier inversion, and the division
by `|K*| = q−1`. The even case remains open. Tree 70 declarations, gate PASS, tamper 14/14.

## Update, fourth session: the passage is done; the even case is what is left

Everything the third update listed as remaining for Theorem 1.1 is now in the tree: `sum_orbits_eq_gauss_div`
carries the division by `q−1`, `Trace.lean` and `GaussIdentity.lean` the trace-zero counts and the line,
`Fourier.lean` and `Instantiation.lean` the inversion and the character of the norm image, `TransportLine.lean`
and `TransportGeneral.lean` the transport to `K^*/F_s^*` and the general line. So the one item of this note
that is still open is **the even case**: Lemma 1.7 for `m = 2` over `q = 2^n`. The paper's Lemma 1.7 is
stated for every `q`, and Theorem 1.1's even-`s` form is one of the paper's claims, so this is the only
statement of §2 whose machine coverage stops short of the paper.

**Why the odd proof does not carry over.** Both counts use `1 ± χ₂`, and in characteristic 2 every element of a
finite field is a square, so `χ₂ ≡ 1` and the formulas are false (at `u ≠ 0` the count is not `1 − χ₂`). The
quadratic character has to be replaced by the *additive* character of the absolute trace of `K = F_q` over
`F_2`.

**The statements, checked numerically (not in Lean).** For `K = F_q ⊂ E = F_{q^2}`, `q = 2^n`, `u, v, t ∈ K`,
with `Tr_{K/F_2}(z) = z + z² + … + z^(2^(n−1))`:

```
#{y ∈ K : y(u−y) = v}                 = 1                       if u = 0
                                      = 2   if u ≠ 0 and Tr_{K/F_2}(v/u²) = 0
                                      = 0   otherwise
#{x ∈ E : Tr_{E/K} x = u, N_{E/K} x = t} = 1                   if u = 0
                                      = 2   if u ≠ 0 and Tr_{K/F_2}(t/u²) = 1
                                      = 0   otherwise
```

Both were checked at `q = 4, 8, 16` in the field model of the paper (every `u`, every `v`, every `t`), and
the relation `∑_{x∈E} χ(N x) ψ(Tr x) = −(∑_{y∈K} χ(y) ψ(y))²` was checked at the same three fields for a
nontrivial `χ` of each `K^*` and `ψ(y) = (−1)^{Tr_{K/F_2}(y)}`. The mechanism mirrors the odd case: the
fibre over `u ≠ 0` is a coset `x₀ + K`, `N(x₀ + c) = N x₀ + c·u + c²`, and with `c = u d` the fibre's norms
are `s₀ + u²(d² + d)`; the set `{d² + d}` is the kernel of the absolute trace, each value taken twice, and
`s₀/u²` lies in the *other* coset (`Tr(s₀/u²) = 1`), which is the sign.

**What a Lean proof needs, and what blocks it today.**

| # | lemma | what it needs | cost |
|---|---|---|---|
| 1 | `atr`, `atr_mem`, `atr_quadratic` | `z ↦ ∑_{i<n} z^(2^i)` on `Ksub`, with `atr z ∈ {0,1}` and `atr(z²+z) = 0` for `z ∈ Ksub` | small |
| 2 | `artin_schreier_image` | `{d²+d : d ∈ Ksub} = {z : atr z = 0}`: the image is a subgroup with kernel `{0,1}`, so of size `q/2`, and the trace-zero set has size `q/2`; **Mathlib at the pin has neither `ArtinSchreier` nor a finite-field absolute trace** | **the hard one** |
| 3 | `card_fibre_even` | the two counts above, via `N(x₀+c)` and the scaling `c = u d` | moderate |
| 4 | `hasse_davenport_two_even` | the existing decomposition (`tr2_surj`, `sum_comp_eq_sum_card_mul`, the `g_K²` expansion) with lemma 3 in place of `card_fibre` | moderate |

Estimate 300–500 lines, dominated by (2); the rest is a variation of code already in `HasseDavenport.lean`
and `Singer.lean`. **Nothing mathematical blocks it** — the route above is complete and checked — but it is
a session of work rather than a step, and the missing library lemma (2) has to be built from scratch.
Until it is done, the tree's and the paper's statement — `m = 2` over odd `q` only — is exact.

## Update, fifth session: the even case is proved

The even case is in the tree: `SingerNorm/HasseDavenportEven.lean`, 810 lines, 40 declarations.
`hasse_davenport_two_even` states, for `q = 2^n`, `E = F_{q^2}`, every nontrivial multiplicative
character `χ` of `K = F_q` and every additive character `ψ` of `K`,

```
∑_{x ∈ E} χ(N x) ψ(Tr x) = − (∑_{y ∈ K} χ(y) ψ(y))²,
```

the same statement as `hasse_davenport_two` with `p = 2` and no oddness hypothesis. Together the two
files cover Lemma 1.7 in the case `m = 2` for every prime power `q`.

**What the even case does not need: Artin–Schreier.** The table above budgeted the hard lemma as
`artin_schreier_image`, `{d² + d : d ∈ K} = ker atr`, with the note that Mathlib has neither
Artin–Schreier theory nor a finite-field absolute trace. That lemma is not needed. Three observations
replace it.

1. *The sign is a telescoping identity, not a quadratic character.* For `x` with `Tr x ≠ 0` and
   `w = x / Tr x` one has `N x / (Tr x)² = w + w²` in characteristic two, and
   `atr (w + w²) = w + w^(2^n)`: the sum over `i < n` telescopes, each interior term `w^(2^i)` appearing
   twice. Since `w^(2^n) = w^q`, that is `w + w^q = (x + x^q)/Tr x = Tr x / Tr x = 1`. So
   `atr (N x / (Tr x)²) = 1` (`atr_norm_div_sq`), with no library input beyond `add_pow_char_pow`.
2. *The index-two structure does not need the image description.* `HF = {d² + d}` is shown to satisfy
   `|HF| · 2 = |K|` by counting fibres: every value has exactly the two preimages `d` and `d + 1`
   (`filter_sq_add`, `card_filter_sq_add`), so `card_HF` follows from
   `Finset.card_eq_sum_card_image`. The covering `K = HF ∪ (e₀ + HF)` for `e₀ ∉ HF` (`cover_HF`) is then
   a cardinality statement: the translate `e₀ + HF` has the same size and is disjoint from `HF`. Which
   elements the absolute trace kills is never needed — only that a sum which is constant on the two
   cosets takes opposite values on them because the total sum vanishes (`Tsum_sum_zero`). That is
   `Tsum_off`.
3. *The two inner sums.* With a fixed `y₀` of trace `1` (`exists_tr2_eq_one`, from the polynomial
   argument that `X^q + X` has degree `q < q²`), `sum_E` computes the sum over a trace fibre by the
   bijection `x ↦ x/u − y₀` onto `K`, and `sum_K` computes the `K`-side sum by `y = u d`; both reduce to
   `χ(u²) T(t₀)` and `−χ(u²) T(0)`, and the two `u = 0` terms both vanish because squaring is a
   bijection of `K` (`sum_chi_sq`).

**What is still missing, and what it would take.** Nothing mathematical for `m = 2`. What is not
formalised is the general `m` of Lemma 1.7 (degree `m > 2`), which the paper does not use, and the rest
of the scope list unchanged: `𝓞_K = ℤ[ζ_N]` for general `N`, the second sentence of Lemma 1.4, the
`PG(2,q)` instantiation, and Theorem 1.3. The transport lemmas behind Theorem 1.1 (`gauss_transport`,
`line_sum_identity_transport`) still carry `p ≠ 2`, so the group-ring form of Theorem 1.1 is
machine-checked for odd `s` only; discharging that hypothesis would need the `p = 2` instances of the
Singer and trace counts, not a new idea.

**The scale.** 810 lines, 40 declarations, gate `PASS (264 declarations, standard axioms only)`, tamper
53/53. The five new tamper defects are the false telescoping identity, the wrong fibre size, the wrong
sign in `Tsum_off`, a dropped hypothesis in `sum_E`, and the wrong sign in the assembly; the gate
rejects all five.
