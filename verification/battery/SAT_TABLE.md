total sat records: 211; distinct statements: 158
NOTE (2026-12-08 addendum): the statuses below are the harness run of 2026-12-07. Twenty-eight of the 85
rows listed under the two finite-field reasons now carry a compiled witness in
`verification/galois/GALOIS_WITNESS.lean` (`verification/galois/GALOIS_WITNESS.md`), so the live count is
129 SAT-CERTIFIED and 82 unresolved. The rows are left as the harness recorded them.
status: {'SAT-CERTIFIED': 101, 'unresolved': 110}
by kind: {'hyp-free|SAT-CERTIFIED': 61, 'hyp-free|unresolved': 11, 'hyps|SAT-CERTIFIED': 40, 'hyps|unresolved': 99}
certified by route: {'deterministic': 53, 'model-witness': 47, 'deterministic-pattern': 1}
unresolved reasons: {'needs a finite field of prescribed characteristic and size (CharP)': 14, 'needs a finite field of prescribed size (Nat.card)': 71, 'needs an inhabited witness for the abstract plane': 13, 'witness search missed (no field involved)': 3, 'needs a number field / a height-one prime of Z': 9}
theorems with a propositional hypothesis: 139
  certified: 40 | unresolved: 99

### unresolved, by reason

- **needs a finite field of prescribed characteristic and size (CharP)** (14): `Tsum_off`, `Tsum_sum_zero`, `add_mem_HF`, `add_mem_Kset`, `add_pow_q2`, `chiField_apply_unit`, `chiField_ne_one`, `chiField_trivial`, `cover_HF`, `mul_mem_Kset`, `orbit_eq_of_mk_eq`, `smul_eq_self_imp_one`, `sum_chi_sq`, `tr3_add`
- **needs a finite field of prescribed size (Nat.card)** (71): `atr_norm_div_sq`, `card_H`, `card_Kadd`, `card_Kset`, `card_Ksub_cubic`, `card_P`, `card_fibre`, `card_ker_tr3`, `card_lineB`, `card_line_E`, `card_orbit`, `card_quotient`, `card_roots`, `card_traceZero_orbits`, `card_traceZero_units`, `card_trace_zero_E`, `card_trace_zero_K`, `card_units`, `card_unitsPow`, `card_unitsPow_cube`, `char_lineCount`, `chiField_normClass`, `chiTransport_apply`, `chiTransport_ne_one`, `chiTransport_trivial`, `eq_twoAminusBB`, `exists_tr2_eq_one`, `exists_tr2_ne_zero`, `exists_tr3_eq_one`, `exists_tr3_ne_zero`, `exists_transCoeffMul`, `gauss_transport`, `hasse_davenport_two`, `hasse_davenport_two_even`, `isSquare_of_mem_Ksub`, `lineB_sum`, `lineCount_eq_count`, `line_sum_identity`, `line_sum_identity_transport`, `norm2_mem`, `normClass_chiTransport`, `normClass_mul`, `normE_mem`, `normE_surjective`, `normElement_mul`, `normElement_val`, `nu_mem_Kunits`, `pow_card_six`, `pow_q_sq`, `psiTransport_apply`, `psiTransport_factors`, `singer_sum`, `sum_E`, `sum_E_zero`, `sum_line_E`, `sum_line_K`, `sum_orbits_eq_gauss_div`, `sum_traceZero_eq_card_mul`, `sum_twoAminusBB_lineB`, `tr2_mem`, `tr3K_apply`, `tr3_mem_Kset`, `tr3_surjective_on_Kset`, `trE_mem`, `transCoeffMul_eq`, `transCoeffMul_eq_mulShift_twoAminusBB`, `transCoeff_aug`, `transCoeff_char`, `transCoeff_char_twoAminusBB`, `transCoeff_eq_twoAminusBB`, `two_le_pow`
- **needs a number field / a height-one prime of Z** (9): `count_coe_eq_count_normalizedFactors`, `heightOneVal_algebraMap_eq_one_of_separable_minpoly`, `heightOneVal_eq_one_of_adjoin_eq_top`, `heightOneVal_eq_ramificationIdx`, `heightOneVal_mul`, `heightOneVal_nonneg`, `heightOneVal_zero`, `padic_step_dedekind`, `ramificationIdx_eq_one_of_separable_minpoly`
- **needs an inhabited witness for the abstract plane** (13): `card_pts`, `card_split_add`, `card_thru`, `disjoint_erase_hit`, `disjoint_hit`, `eq_of_mem_thru_of_mem_thru`, `lemma14_divisibility`, `mem_hit`, `mem_pts`, `mem_thru`, `sum_hit_eq_card`, `sum_hit_eq_card_add`, `sum_hit_eq_split`
- **witness search missed (no field involved)** (3): `char_twoAminusBB`, `multiplicity_eq_one_of_mem_normalizedFactors_squarefree`, `padic_step_core`

### certified, with the certificate

- `Aunits_le_Kunits` (hyp-free, deterministic): ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (s : ℕ), True
- `Kset_three_of_mem` (hyps, model-witness): ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (p m : ℕ) (_ : Fact p.Prime) (_ : CharP E p) (y : E) (hy : y ∈ Kset p m E), True
- `Lunits_le_P` (hyp-free, deterministic): ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (s : ℕ), True
- `Tsum_eq` (hyp-free, deterministic): ∃ (n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : CharP E 2) (χ : MulChar ↥(Ksub 2 n E) ℂ) (e : ↥(Ksub 2 n E)), True
- `Tsum_shift` (hyp-free, deterministic): ∃ (n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : CharP E 2) (χ : MulChar ↥(Ksub 2 n E) ℂ) (e δ : ↥(Ksub 2 n E)), True
- `add_pow_frob` (hyp-free, model-witness): ∃ (p n : ℕ) (E : Type) (_ : CommSemiring E) (_ : Fact p.Prime) (_ : CharP E p) (x y : E), True
- `add_pow_q` (hyp-free, model-witness): ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : Fact p.Prime) (_ : CharP E p) (x y : E), True
- `add_sq_charP` (hyp-free, model-witness): ∃ (R : Type) (_ : CommSemiring R) (_ : CharP R 2) (x y : R), True
- `arith_mul` (hyps, deterministic): ∃ (s : ℕ) (hs : 1 ≤ s), True
- `arith_two` (hyps, deterministic): ∃ (s : ℕ) (hs : 1 ≤ s), True
- `atr_add` (hyp-free, deterministic): ∃ (n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : CharP E 2) (x y : E), True
- `atr_quad` (hyps, deterministic): ∃ (n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : CharP E 2) (z : E) (hz : z ∈ Ksub 2 n E), True
- `atr_sq` (hyps, deterministic): ∃ (n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : CharP E 2) (z : E) (hz : z ^ (2 ^ n) = z), True
- `atr_telescope` (hyp-free, deterministic): ∃ (n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : CharP E 2) (w : E), True
- `atr_zero` (hyp-free, deterministic): ∃ (n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : CharP E 2), True
- `card_HF` (hyp-free, deterministic): ∃ (n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : CharP E 2), True
- `card_H_mul` (hyp-free, deterministic): ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (s : ℕ), True
- `card_coprime_p` (hyps, model-witness): ∃ (p m : ℕ) (hp : p.Prime) (hm : 1 ≤ m), True
- `card_fibre_phi` (hyp-free, deterministic): ∃ (n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : CharP E 2) (c : ↥(Ksub 2 n E)), True
- `card_filter_sq_add` (hyp-free, deterministic): ∃ (n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : CharP E 2) (d : ↥(Ksub 2 n E)), True
- `card_mulChar` (hyp-free, deterministic): ∃ (A : Type) (_ : CommGroup A) (_ : Fintype A), True
- `card_pow_eq_one_eq_gcd` (hyp-free, deterministic): ∃ (G : Type) (_ : CommGroup G) (_ : Fintype G) (_ : IsCyclic G) (_ : DecidableEq G) (n : ℕ), True
- `ceil_half_le` (hyps, deterministic): ∃ (j m : ℤ) (hj : j ≤ 2 * m), True
- `char_prodCoeff` (hyp-free, deterministic): ∃ (A : Type) (_ : CommGroup A) (_ : Fintype A) (B : Finset A) (ψ : MulChar A ℂ), True
- `char_sum_fibre` (hyp-free, deterministic): ∃ (G A : Type) (_ : CommGroup G) (_ : Fintype G) (_ : CommGroup A) (_ : Fintype A) (φ : G →* A) (S : Finset G) (ψ : A → ℂ), True
- `char_sum_normImage` (hyps, model-witness): ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (s : ℕ) (S : Finset (Eˣ ⧸ Lunits (E := E) s)) (ψ : (Eˣ ⧸ Aunits (E := E) s) → ℂ), True
- `coe_prodCoeff` (hyp-free, deterministic): ∃ (A : Type) (_ : CommGroup A) (_ : Fintype A) (B : Finset A) (a : A), True
- `congruence_final` (hyps, model-witness): ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (p m : ℕ) (_ : Fact p.Prime) (_ : CharP E p) (f : ℕ) (hm : 1 ≤ m) (hf1 : 1 ≤ f) (hfm : f ≤ m) (S T : ((↥(Ksub p (3 * m) E))ˣ ⧸ unitsPow (E := ↥(Ksub p (3 * m) E)) p m) → ℤ) (hT : ∑ a, T a = (∑ b, S b) * (((p : ℤ) ^ m) + 1)) (hcon : ∀ a, ((((p : ℤ) ^ (2 * m) + (p : ℤ) ^ m + 1 : ℤ)) : ZMod (p ^ f))
        * ((T a : ℤ) : ZMod (p ^ f)) = (((∑ b, T b : ℤ)) : ZMod (p ^ f))), True
- `conv_apply` (hyp-free, model-witness): ∃ (A : Type) (_ : CommGroup A) (_ : Fintype A) (f g : A → ℤ) (a : A), True
- `conv_char` (hyp-free, deterministic): ∃ (A : Type) (_ : CommGroup A) (_ : Fintype A) (f g : A → ℤ) (ψ : MulChar A ℂ), True
- `count_in_K` (hyps, model-witness): ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : Fact p.Prime) (_ : CharP E p) (hp2 : p ≠ 2) (u v : ↥(Ksub p n E)), True
- `count_in_Ksub` (hyps, model-witness): ∃ (p n : ℕ) (_ : Fact p.Prime) (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (p : ℕ) (_ : Fact p.Prime) (_ : CharP F p) (hp2 : p ≠ 2) (u v : F), True
- `eq_of_fourier_eq` (hyps, model-witness): ∃ (A : Type) (_ : CommGroup A) (_ : Fintype A) (f g : A → ℂ) (h : ∀ χ : MulChar A ℂ, χ ≠ 1 → ∑ a, f a * χ a = ∑ a, g a * χ a) (h1 : ∑ a, f a = ∑ a, g a), True
- `eq_of_fourier_eq_int` (hyps, deterministic): ∃ (A : Type) (_ : CommGroup A) (_ : Fintype A) (f g : A → ℤ) (h : ∀ χ : MulChar A ℂ, χ ≠ 1 → ∑ a, (f a : ℂ) * χ a = ∑ a, (g a : ℂ) * χ a) (h1 : ∑ a, f a = ∑ a, g a), True
- `eq_zero_of_fourier` (hyps, model-witness): ∃ (A : Type) (_ : CommGroup A) (_ : Fintype A) (f : A → ℂ) (h : ∀ χ : MulChar A ℂ, ∑ a, f a * χ a = 0), True
- `even_add_sq` (hyp-free, deterministic): ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : CharP E 2) (x y : E), True
- `even_sub_eq_add` (hyp-free, deterministic): ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : CharP E 2) (x y : E), True
- `exists_zeroOne_of_two_values` (hyps, deterministic-pattern): ∃ (A : Type) (_ : CommGroup A) (_ : Fintype A) (F : A → ℤ) (m pj : ℤ) (h : ∀ a, F a = m ∨ F a = m + pj), True
- `filter_sq_add` (hyp-free, deterministic): ∃ (n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : CharP E 2) (d : ↥(Ksub 2 n E)), True
- `fourier_at_A` (hyps, model-witness): ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (s : ℕ) (f g : (Eˣ ⧸ Aunits (E := E) s) → ℤ) (h : ∀ ψ : MulChar (Eˣ ⧸ Aunits (E := E) s) ℂ, ψ ≠ 1 →
      ∑ a, (f a : ℂ) * ψ a = ∑ a, (g a : ℂ) * ψ a) (h1 : ∑ a, f a = ∑ a, g a), True
- `frob_neg` (hyps, model-witness): ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fact p.Prime) (hp2 : p ≠ 2) (x : E), True
- `half_le_of_two_mul` (hyps, deterministic): ∃ (j k : ℤ) (h : 2 * k ≥ j), True
- `half_sq_of_odd` (hyps, deterministic): ∃ (q : ℕ) (h : Odd q), True
- `inv_mem_Kset` (hyps, model-witness): ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : Fact p.Prime) (_ : CharP E p) (x : E) (hx : x ∈ Kset p n E), True
- `mem_HF` (hyp-free, deterministic): ∃ (n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : CharP E 2) (c : ↥(Ksub 2 n E)), True
- `mem_H_iff` (hyp-free, deterministic): ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (s : ℕ) (x : Eˣ), True
- `mem_Kadd` (hyp-free, model-witness): ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : Fact p.Prime) (_ : CharP E p) (x : E), True
- `mem_Kset` (hyp-free, deterministic): ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (p n : ℕ) (x : E), True
- `mem_Ksub` (hyp-free, model-witness): ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : Fact p.Prime) (_ : CharP E p) (x : E), True
- `mem_Ksub_iff_tr2` (hyp-free, deterministic): ∃ (n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : CharP E 2) (z : E), True
- `mem_P` (hyp-free, deterministic): ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (s : ℕ) (x : Eˣ), True
- `mem_fibre_iff` (hyps, model-witness): ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (s : ℕ) (x : Eˣ) (y : Eˣ ⧸ Lunits (E := E) s), True
- `mem_unitsPow` (hyp-free, deterministic): ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (s k : ℕ) (x : Eˣ), True
- `mulShift_apply` (hyp-free, model-witness): ∃ (A : Type) (_ : CommGroup A) (g : A) (f : A → ℤ) (a : A), True
- `mulShift_char` (hyp-free, deterministic): ∃ (A : Type) (_ : CommGroup A) (_ : Fintype A) (g : A) (f : A → ℤ) (ψ : MulChar A ℂ), True
- `neg_mem_Kset` (hyps, model-witness): ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : Fact p.Prime) (_ : CharP E p) (x : E) (hx : x ∈ Kset p n E), True
- `norm2_add_K` (hyps, deterministic): ∃ (n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : CharP E 2) (t y : E) (ht : t ∈ Ksub 2 n E), True
- `norm2_mul` (hyp-free, deterministic): ∃ (n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : CharP E 2) (a b : E), True
- `normE_mul` (hyp-free, model-witness): ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (p m : ℕ) (_ : Fact p.Prime) (_ : CharP E p) (x y : E), True
- `not_mem_HF_of_atr` (hyps, deterministic): ∃ (n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : CharP E 2) (e : ↥(Ksub 2 n E)) (h : atr n (e : E) = 1), True
- `not_p_dvd_card` (hyps, model-witness): ∃ (p m : ℕ) (hp : p.Prime) (hm : 1 ≤ m), True
- `nuBar_mk` (hyp-free, deterministic): ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (s : ℕ) (x : Eˣ), True
- `nu_apply` (hyp-free, deterministic): ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (s : ℕ) (x : Eˣ), True
- `nu_mem_Aunits_of_mem_Lunits` (hyps, deterministic): ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (s : ℕ) (x : Eˣ) (hx : x ∈ Lunits (E := E) s), True
- `odd_pow_of_ne_two` (hyps, model-witness): ∃ (p : ℕ) (_ : Fact p.Prime) (hp2 : p ≠ 2) (n : ℕ), True
- `one_mem_Kset` (hyp-free, model-witness): ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : Fact p.Prime) (_ : CharP E p), True
- `padic_step` (hyps, model-witness): ∃ (L : Type) (_ : CommMonoid L) (v : L → ℤ) (hmul : ∀ x y, v (x * y) = v x + v y) (ψS ψB ψB' : L) (e j : ℤ) (hBj : j ≤ v (ψS * ψB' * ψB')) (hprod : v ψB + v ψB' = e) (hS0 : 0 ≤ v ψS), True
- `padic_step_div` (hyps, model-witness): ∃ (L : Type) (_ : CommMonoid L) (v : L → ℤ) (hmul : ∀ x y, v (x * y) = v x + v y) (ψS ψB ψB' : L) (e j : ℤ) (hj : j ≤ v ψS + 2 * v ψB') (hprod : v ψB + v ψB' = e) (hS0 : 0 ≤ v ψS), True
- `phiAdd_apply` (hyp-free, deterministic): ∃ (n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : CharP E 2) (d : ↥(Ksub 2 n E)), True
- `pow_three` (hyp-free, model-witness): ∃ (p m : ℕ) (_ : Fact p.Prime) (p m : ℕ), True
- `separable_cyclotomic_zmod` (hyps, model-witness): ∃ (p N : ℕ) (_ : Fact p.Prime) (hN : ¬ p ∣ N), True
- `squarefree_cyclotomic_zmod` (hyps, model-witness): ∃ (p N : ℕ) (_ : Fact p.Prime) (hN : ¬ p ∣ N), True
- `sum_K` (hyps, model-witness): ∃ (n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : CharP E 2) (χ : MulChar ↥(Ksub 2 n E) ℂ) (u : ↥(Ksub 2 n E)) (hu : u ≠ 0), True
- `sum_char_eq_zero` (hyps, model-witness): ∃ (A : Type) (_ : CommGroup A) (_ : Fintype A) (a : A) (ha : a ≠ 1), True
- `sum_char_one` (hyp-free, deterministic): ∃ (A : Type) (_ : CommGroup A) (_ : Fintype A), True
- `sum_comp_eq_sum_card_mul` (hyp-free, deterministic): ∃ (α β : Type) (_ : Fintype β) (_ : DecidableEq β) (s : Finset α) (g : α → β) (w : β → ℂ), True
- `sum_conv` (hyp-free, deterministic): ∃ (A : Type) (_ : CommGroup A) (_ : Fintype A) (f g : A → ℤ), True
- `sum_mulShift` (hyp-free, deterministic): ∃ (A : Type) (_ : CommGroup A) (_ : Fintype A) (g : A) (f : A → ℤ), True
- `sum_normImage` (hyps, model-witness): ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (s : ℕ) (S : Finset (Eˣ ⧸ Lunits (E := E) s)), True
- `sum_prodCoeff` (hyp-free, deterministic): ∃ (A : Type) (_ : CommGroup A) (_ : Fintype A) (B : Finset A), True
- `sum_traceZero_indicator` (hyp-free, model-witness): ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (p n : ℕ) (_ : Fact p.Prime) (_ : CharP F p) (χ : MulChar F ℂ), True
- `sum_twoAminusBB` (hyp-free, deterministic): ∃ (A : Type) (_ : CommGroup A) (_ : Fintype A) (B : Finset A), True
- `tr2K_mem` (hyps, model-witness): ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (p m : ℕ) (_ : Fact p.Prime) (_ : CharP E p) (z : E) (hz : z ∈ Kset p (2 * m) E), True
- `tr2_add` (hyp-free, model-witness): ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : Fact p.Prime) (_ : CharP E p) (x y : E), True
- `tr2_mem_Kset_m` (hyps, model-witness): ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (p m : ℕ) (_ : Fact p.Prime) (_ : CharP E p) (z : E) (hz : z ∈ Kset p (2 * m) E), True
- `tr2_mul_Ksub` (hyps, deterministic): ∃ (n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : CharP E 2) (c : E) (hc : c ∈ Ksub 2 n E) (x : E), True
- `tr2_neg` (hyp-free, deterministic): ∃ (n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : CharP E 2) (x : E), True
- `tr2_sub` (hyp-free, deterministic): ∃ (n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : CharP E 2) (x y : E), True
- `tr2_surj` (hyps, model-witness): ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : Fact p.Prime) (_ : CharP E p) (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : Fact p.Prime) (_ : CharP E p) (hp2 : p ≠ 2) (u : ↥(Ksub p n E)), True
- `tr3Add_apply` (hyp-free, model-witness): ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : Fact p.Prime) (_ : CharP E p) (x : E), True
- `tr3_B_eq_trAbs` (hyp-free, model-witness): ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (p m : ℕ) (_ : Fact p.Prime) (_ : CharP E p) (x : E), True
- `tr3_mul` (hyps, model-witness): ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : Fact p.Prime) (_ : CharP E p) (c : E) (hc : c ∈ Kset p n E) (x : E), True
- `tr3_trE_eq_trAbs` (hyp-free, model-witness): ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (p m : ℕ) (_ : Fact p.Prime) (_ : CharP E p) (x : E), True
- `tr3_zero` (hyp-free, model-witness): ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : Fact p.Prime) (_ : CharP E p), True
- `trE_add` (hyp-free, model-witness): ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (p m : ℕ) (_ : Fact p.Prime) (_ : CharP E p) (x y : E), True
- `tr_chain` (hyp-free, model-witness): ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (p m : ℕ) (_ : Fact p.Prime) (_ : CharP E p) (x : E), True
- `two_ne_zero_of_odd` (hyps, model-witness): ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : Fact p.Prime) (_ : CharP E p) (hp2 : p ≠ 2), True
- `two_pow_frob` (hyp-free, model-witness): ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fact p.Prime) (_ : CharP E p), True
- `valuation_arithmetic` (hyp-free, deterministic): ∃ (j e v : ℤ), True
- `zero_mem_HF` (hyp-free, deterministic): ∃ (n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : CharP E 2), True
- `zero_mem_Kset` (hyp-free, model-witness): ∃ (p n : ℕ) (E : Type) (_ : Field E) (_ : Fintype E) (_ : Fact p.Prime) (_ : CharP E p), True
