import SingerNorm.GaussIdentity
import SingerNorm.HasseDavenport

/-!
# The character transport for Theorem 1.1

The assembled identity `line_sum_identity` of `GaussIdentity.lean` is stated for two multiplicative
characters `χ_E`, `χ` and two additive characters `ψ_E`, `ψ` that are matched by hand.  This file
builds the transport that produces them:

* `χ_E = χ ∘ N`, where `N x = x^{s^3+1}` is the norm `E = F_{s^6} → K = F_{s^3}`.  It is a
  multiplicative character of `E`, it is trivial on `F_{s^2}^*`, and — because the norm is
  surjective on `K` — it is nontrivial whenever `χ` is.
* `ψ_E = ψ ∘ Tr`, where `Tr x = x + x^{s^3}` is the relative trace.  If `ψ` is a character of a
  subfield `F_s` composed with the trace `K → F_s` — which is what `FactorsThroughTrace` records —
  then `ψ_E` is a character of `F_s` composed with the trace `E → F_{s^2}`, so both Singer
  applications have the characters they need.

Nothing here needs the value of a Gauss sum: it is the bookkeeping that was missing from the chain.
-/

namespace SingerNorm

open scoped Classical

section Transport

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E] {p m : ℕ} [Fact p.Prime] [CharP E p]

/-! ## The norm and the trace -/

/-- The relative norm `E = F_{s^6} → K = F_{s^3}`, `x ↦ x^{s^3+1}`. -/
def normE (x : E) : E := x ^ (p ^ (3 * m) + 1)

/-- The relative trace `E = F_{s^6} → K = F_{s^3}`, `x ↦ x + x^{s^3}`. -/
def trE (x : E) : E := x + x ^ (p ^ (3 * m))

lemma normE_mul (x y : E) :
    normE (p := p) (m := m) (x * y) = normE (p := p) (m := m) x * normE (p := p) (m := m) y := by
  simp only [normE, mul_pow]

lemma trE_add (x y : E) :
    trE (p := p) (m := m) (x + y) = trE (p := p) (m := m) x + trE (p := p) (m := m) y := by
  have h : (x + y) ^ (p ^ (3 * m)) = x ^ (p ^ (3 * m)) + y ^ (p ^ (3 * m)) :=
    add_pow_char_pow x y p (3 * m)
  simp only [trE, h]
  ring

/-- `x^{s^6} = x` in a field of `s^6` elements. -/
lemma pow_card_six (hcard : Nat.card E = p ^ (6 * m)) (x : E) :
    x ^ (p ^ (6 * m)) = x := by
  have h : Fintype.card E = p ^ (6 * m) := by rw [← Nat.card_eq_fintype_card]; exact hcard
  have := FiniteField.pow_card (K := E) x
  rwa [h] at this

/-- The norm lands in `K = F_{s^3}`. -/
lemma normE_mem (hcard : Nat.card E = p ^ (6 * m)) (x : E) :
    normE (p := p) (m := m) x ∈ Ksub p (3 * m) E := by
  rw [mem_Ksub]
  have hx := pow_card_six (p := p) (m := m) hcard x
  have hexp : (p ^ (3 * m) + 1) * p ^ (3 * m) = p ^ (6 * m) + p ^ (3 * m) := by
    rw [pow_mul]; ring
  simp only [normE]
  rw [← pow_mul, hexp, pow_add, hx]
  ring

/-- The trace lands in `K = F_{s^3}`. -/
lemma trE_mem (hcard : Nat.card E = p ^ (6 * m)) (x : E) :
    trE (p := p) (m := m) x ∈ Ksub p (3 * m) E := by
  rw [mem_Ksub]
  have hx := pow_card_six (p := p) (m := m) hcard x
  have hexp : p ^ (3 * m) * p ^ (3 * m) = p ^ (6 * m) := by rw [pow_mul]; ring
  simp only [trE, add_pow_char_pow]
  rw [← pow_mul, hexp, hx]
  ring

/-! ## The multiplicative transport -/

/-- **The transported multiplicative character** `χ_E = χ ∘ N`. -/
noncomputable def chiTransport (hcard : Nat.card E = p ^ (6 * m))
    (χ : MulChar ↥(Ksub p (3 * m) E) ℂ) : MulChar E ℂ where
  toFun x := χ ⟨normE (p := p) (m := m) x, normE_mem hcard x⟩
  map_one' := by
    simp only [normE, one_pow]
    exact MulChar.map_one χ
  map_mul' x y := by
    have h : (⟨normE (p := p) (m := m) (x * y), normE_mem hcard (x * y)⟩
        : ↥(Ksub p (3 * m) E))
        = ⟨normE (p := p) (m := m) x, normE_mem hcard x⟩
          * ⟨normE (p := p) (m := m) y, normE_mem hcard y⟩ :=
      Subtype.ext (normE_mul x y)
    rw [h]
    exact map_mul χ _ _
  map_nonunit' a ha := by
    have h0 : a = 0 := by
      by_contra h
      exact ha (isUnit_iff_ne_zero.mpr h)
    subst h0
    have hz : normE (p := p) (m := m) (0 : E) = 0 := by
      simp only [normE]
      exact zero_pow (Nat.succ_ne_zero _)
    simp only [hz]
    exact MulChar.map_zero χ

@[simp] lemma chiTransport_apply (hcard : Nat.card E = p ^ (6 * m))
    (χ : MulChar ↥(Ksub p (3 * m) E) ℂ) (x : E) :
    chiTransport (p := p) (m := m) hcard χ x
      = χ ⟨normE (p := p) (m := m) x, normE_mem hcard x⟩ := rfl

/-- **Every element of `K` is a norm.**  The finite-field norm theorem, read through
`Algebra.norm` of the subfield `K`. -/
theorem normE_surjective (hcard : Nat.card E = p ^ (6 * m))
    (a : ↥(Ksub p (3 * m) E)) :
    ∃ x : E, normE (p := p) (m := m) x = (a : E) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero, pow_zero] at hcard
      have h2 : 1 < Nat.card E := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.one_lt_card
      omega
    · exact h
  have hK : Nat.card ↥(Ksub p (3 * m) E) = p ^ (3 * m) := card_Ksub_cubic hcard
  obtain ⟨x, hx⟩ := FiniteField.norm_surjective ↥(Ksub p (3 * m) E) E a
  refine ⟨x, ?_⟩
  have h := FiniteField.algebraMap_norm_eq_pow (K := ↥(Ksub p (3 * m) E)) (K' := E) (x := x)
  rw [hx] at h
  have hcoe : (algebraMap ↥(Ksub p (3 * m) E) E a) = (a : E) := rfl
  rw [hcoe] at h
  have hdiv : (Nat.card E - 1) / (Nat.card ↥(Ksub p (3 * m) E) - 1) = p ^ (3 * m) + 1 := by
    rw [hcard, hK]
    have h6 : p ^ (6 * m) = (p ^ (3 * m)) ^ 2 := by rw [← pow_mul]; ring
    have hmul : p ^ (6 * m) - 1 = (p ^ (3 * m) + 1) * (p ^ (3 * m) - 1) := by
      rw [h6]
      have := Nat.sq_sub_sq (p ^ (3 * m)) 1
      simpa using this
    have hpos : 0 < p ^ (3 * m) - 1 := by
      have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
      have h3 : 3 * m ≠ 0 := by omega
      have hge : 2 ≤ p ^ (3 * m) := le_trans hp2 (Nat.le_self_pow h3 p)
      omega
    rw [hmul, Nat.mul_div_cancel _ hpos]
  rw [hdiv] at h
  simpa only [normE] using h.symm

/-- **The transported character is nontrivial** when `χ` is. -/
theorem chiTransport_ne_one (hcard : Nat.card E = p ^ (6 * m))
    (χ : MulChar ↥(Ksub p (3 * m) E) ℂ) (hχ : χ ≠ 1) :
    chiTransport (p := p) (m := m) hcard χ ≠ 1 := by
  intro h1
  obtain ⟨a, ha⟩ := MulChar.ne_one_iff.mp hχ
  obtain ⟨x, hx⟩ := normE_surjective (p := p) (m := m) hcard (a : ↥(Ksub p (3 * m) E))
  have hval : chiTransport (p := p) (m := m) hcard χ x = χ a := by
    rw [chiTransport_apply]
    congr 1
    apply Subtype.ext
    exact hx
  have hx0 : x ≠ 0 := by
    intro h0
    have hz : normE (p := p) (m := m) (0 : E) = 0 := by
      simp only [normE]
      exact zero_pow (Nat.succ_ne_zero _)
    rw [h0, hz] at hx
    exact Units.ne_zero a (Subtype.ext (by simpa using hx.symm))
  have h1x : chiTransport (p := p) (m := m) hcard χ x = 1 := by
    rw [h1]
    exact MulChar.one_apply (isUnit_iff_ne_zero.mpr hx0)
  rw [hval] at h1x
  exact ha h1x

/-- **The transported character is trivial on `F_{s^2}^*`.** -/
theorem chiTransport_trivial (hcard : Nat.card E = p ^ (6 * m))
    (χ : MulChar ↥(Ksub p (3 * m) E) ℂ)
    (hχK : ∀ c ∈ Kset p m ↥(Ksub p (3 * m) E), c ≠ 0 → χ c = 1)
    {c : E} (hc : c ∈ Kset p (2 * m) E) (hc0 : c ≠ 0) :
    chiTransport (p := p) (m := m) hcard χ c = 1 := by
  rw [chiTransport_apply]
  -- `N c = c^{s^3+1} = c^{s+1}`: a norm of `F_{s^2}` over `F_s`
  have hc2 : c ^ (p ^ (2 * m)) = c := hc
  have hstep : c ^ (p ^ (3 * m)) = c ^ (p ^ m) := by
    have h3 : p ^ (3 * m) = p ^ (2 * m) * p ^ m := by
      rw [← pow_add]; congr 1; ring
    rw [h3, pow_mul, hc2]
  have hpow : c ^ (p ^ (3 * m) + 1) = c ^ (p ^ m + 1) := by
    rw [pow_add, pow_add, hstep]
  -- the value lies in `F_s^*`, hence in `K` and is killed by `χ`
  have hmemK : c ^ (p ^ m + 1) ∈ Kset p m E := by
    rw [mem_Kset, ← pow_mul]
    have hexp : (p ^ m + 1) * p ^ m = p ^ (2 * m) + p ^ m := by
      have h2 : p ^ (2 * m) = p ^ m * p ^ m := by rw [← pow_add]; congr 1; ring
      rw [h2]; ring
    rw [hexp, pow_add, hc2, pow_add, pow_one, mul_comm]
  have hmem3 : c ^ (p ^ m + 1) ∈ Kset p (3 * m) E := by
    rw [mem_Kset] at hmemK ⊢
    have h3 : p ^ (3 * m) = (p ^ m) ^ 3 := by
      rw [show 3 * m = m * 3 by ring, pow_mul]
    have ht : (p ^ m) ^ 3 = p ^ m * p ^ m * p ^ m := by ring
    rw [h3, ht, pow_mul, pow_mul, hmemK, hmemK, hmemK]
  have hmem3K : c ^ (p ^ m + 1) ∈ Ksub p (3 * m) E := mem_Ksub.mpr (mem_Kset.mp hmem3)
  have hze : (⟨normE (p := p) (m := m) c, normE_mem hcard c⟩ : ↥(Ksub p (3 * m) E))
      = ⟨c ^ (p ^ m + 1), hmem3K⟩ := Subtype.ext (by simpa only [normE] using hpow)
  rw [hze]
  exact hχK ⟨c ^ (p ^ m + 1), hmem3K⟩ (by
    rw [mem_Kset]
    exact Subtype.ext (mem_Kset.mp hmemK)) (by
      intro hzero
      exact pow_ne_zero _ hc0 (congrArg Subtype.val hzero))

/-! ## The additive transport -/

/-- **The transported additive character** `ψ_E = ψ ∘ Tr`. -/
noncomputable def psiTransport (hcard : Nat.card E = p ^ (6 * m))
    (ψ : AddChar ↥(Ksub p (3 * m) E) ℂ) : AddChar E ℂ where
  toFun x := ψ ⟨trE (p := p) (m := m) x, trE_mem hcard x⟩
  map_zero_eq_one' := by
    have h0 : trE (p := p) (m := m) (0 : E) = 0 := by
      simp only [trE]
      rw [zero_pow (pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero), add_zero]
    have hs : (⟨trE (p := p) (m := m) (0 : E), trE_mem hcard 0⟩
        : ↥(Ksub p (3 * m) E)) = 0 := Subtype.ext h0
    rw [hs]
    exact ψ.map_zero_eq_one
  map_add_eq_mul' x y := by
    have h : trE (p := p) (m := m) (x + y)
        = trE (p := p) (m := m) x + trE (p := p) (m := m) y := trE_add x y
    have hs : (⟨trE (p := p) (m := m) (x + y), trE_mem hcard (x + y)⟩
        : ↥(Ksub p (3 * m) E))
        = ⟨trE (p := p) (m := m) x, trE_mem hcard x⟩
          + ⟨trE (p := p) (m := m) y, trE_mem hcard y⟩ := Subtype.ext h
    rw [hs, ψ.map_add_eq_mul]

@[simp] lemma psiTransport_apply (hcard : Nat.card E = p ^ (6 * m))
    (ψ : AddChar ↥(Ksub p (3 * m) E) ℂ) (x : E) :
    psiTransport (p := p) (m := m) hcard ψ x
      = ψ ⟨trE (p := p) (m := m) x, trE_mem hcard x⟩ := rfl

/-! ## The trace chain

`Tr_{K/F}(x + x^{s^3}) = Tr_{B/F}(x + x^{s^2} + x^{s^4})`: the two ways of reading the absolute
trace of `E = F_{s^6}` over `F_s` pass through `K = F_{s^3}` and `B = F_{s^2}`.  This is the
identity that matches the additive characters of the two Singer applications. -/

/-- The six-term absolute trace of `x` over `F_s`. -/
def trAbs (x : E) : E :=
  x + x ^ (p ^ m) + x ^ (p ^ (2 * m)) + x ^ (p ^ (3 * m)) + x ^ (p ^ (4 * m))
    + x ^ (p ^ (5 * m))

lemma tr3_trE_eq_trAbs (x : E) :
    tr3 p m (trE (p := p) (m := m) x) = trAbs (p := p) (m := m) x := by
  have h4 : (x ^ (p ^ (3 * m))) ^ (p ^ m) = x ^ (p ^ (4 * m)) := by
    rw [← pow_mul]
    have h : p ^ (3 * m) * p ^ m = p ^ (4 * m) := by rw [← pow_add]; congr 1; ring
    rw [h]
  have h5 : (x ^ (p ^ (3 * m))) ^ (p ^ (2 * m)) = x ^ (p ^ (5 * m)) := by
    rw [← pow_mul]
    have h : p ^ (3 * m) * p ^ (2 * m) = p ^ (5 * m) := by rw [← pow_add]; congr 1; ring
    rw [h]
  simp only [tr3, trAbs, trE, add_pow_char_pow, h4, h5]
  ring

lemma tr3_B_eq_trAbs (x : E) :
    tr2 p m (tr3 p (2 * m) x) = trAbs (p := p) (m := m) x := by
  have h3 : (x ^ (p ^ (2 * m))) ^ (p ^ m) = x ^ (p ^ (3 * m)) := by
    rw [← pow_mul]
    have h : p ^ (2 * m) * p ^ m = p ^ (3 * m) := by rw [← pow_add]; congr 1; ring
    rw [h]
  have h5 : (x ^ (p ^ (4 * m))) ^ (p ^ m) = x ^ (p ^ (5 * m)) := by
    rw [← pow_mul]
    have h : p ^ (4 * m) * p ^ m = p ^ (5 * m) := by rw [← pow_add]; congr 1; ring
    rw [h]
  simp only [tr2, tr3, trAbs, add_pow_char_pow, h3, h5]
  ring

/-- **The trace chain**: `Tr_{K/F}(Tr_{E/K} x) = Tr_{B/F}(Tr_{E/B} x)`. -/
lemma tr_chain (x : E) :
    tr3 p m (trE (p := p) (m := m) x) = tr2 p m (tr3 p (2 * m) x) := by
  rw [tr3_trE_eq_trAbs, tr3_B_eq_trAbs]

/-! ## The character `ψ_B` of `B = F_{s^2}`

A character of `F_s` composed with the trace `K → F_s` is also a character of `F_s` composed with
the trace `B → F_s`, since both compose to the absolute trace `E → F_s`.  This is the last piece of
the additive transport. -/

lemma tr2_mem_Kset_m {z : E} (hz : z ∈ Kset p (2 * m) E) :
    z + z ^ (p ^ m) ∈ Kset p m E := by
  rw [mem_Kset] at hz ⊢
  rw [add_pow_char_pow]
  have hzz : (z ^ (p ^ m)) ^ (p ^ m) = z := by
    rw [← pow_mul]
    have h : p ^ m * p ^ m = p ^ (2 * m) := by rw [← pow_add]; congr 1; ring
    rw [h, hz]
  rw [hzz]
  ring

lemma Kset_three_of_mem {y : E} (hy : y ∈ Kset p m E) : y ∈ Kset p (3 * m) E := by
  rw [mem_Kset] at hy ⊢
  have h3 : p ^ (3 * m) = p ^ m * p ^ m * p ^ m := by
    rw [show 3 * m = m + m + m by ring, pow_add, pow_add]
  rw [h3, pow_mul, pow_mul, hy, hy, hy]

/-- The element of `K = F_{s^3}` underlying `z + z^{p^m}`, for `z ∈ B = F_{s^2}`. -/
def tr2K {z : E} (hz : z ∈ Kset p (2 * m) E) : ↥(Ksub p (3 * m) E) :=
  ⟨z + z ^ (p ^ m),
    mem_Ksub.mpr (mem_Kset.mp (Kset_three_of_mem (tr2_mem_Kset_m hz)))⟩

lemma tr2K_mem {z : E} (hz : z ∈ Kset p (2 * m) E) :
    tr2K hz ∈ Kset p m ↥(Ksub p (3 * m) E) := by
  refine mem_Kset.mpr (Subtype.ext ?_)
  exact mem_Kset.mp (tr2_mem_Kset_m hz)

/-- **The character of `B` obtained from a character of `F_s` by the trace `B → F_s`.** -/
noncomputable def psiB (hcard : Nat.card E = p ^ (6 * m))
    (ψF : AddChar ↥(Kadd (p := p) (n := m) (E := ↥(Ksub p (3 * m) E))) ℂ) :
    AddChar ↥(Kadd (p := p) (n := 2 * m) (E := E)) ℂ where
  toFun z := ψF ⟨tr2K z.2, mem_Kadd.mpr (tr2K_mem z.2)⟩
  map_zero_eq_one' := by
    have h0 : tr2K (zero_mem_Kset (p := p) (n := 2 * m) (E := E))
        = (0 : ↥(Ksub p (3 * m) E)) := by
      apply Subtype.ext
      show (0 : E) + (0 : E) ^ (p ^ m) = 0
      rw [zero_pow (pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero), add_zero]
    have hsub : (⟨tr2K (zero_mem_Kset (p := p) (n := 2 * m) (E := E)),
        mem_Kadd.mpr (tr2K_mem (zero_mem_Kset (p := p) (n := 2 * m) (E := E)))⟩
        : ↥(Kadd (p := p) (n := m) (E := ↥(Ksub p (3 * m) E)))) = 0 := by
      apply Subtype.ext
      exact h0
    rw [hsub]
    exact ψF.map_zero_eq_one
  map_add_eq_mul' z w := by
    have hsum : tr2K ((z + w).2) = tr2K z.2 + tr2K w.2 := by
      apply Subtype.ext
      show tr2 p m ((z : E) + (w : E)) = tr2 p m (z : E) + tr2 p m (w : E)
      exact tr2_add (z : E) (w : E)
    have heq : (⟨tr2K ((z + w).2), mem_Kadd.mpr (tr2K_mem (z + w).2)⟩
        : ↥(Kadd (p := p) (n := m) (E := ↥(Ksub p (3 * m) E))))
        = ⟨tr2K z.2, mem_Kadd.mpr (tr2K_mem z.2)⟩
          + ⟨tr2K w.2, mem_Kadd.mpr (tr2K_mem w.2)⟩ := Subtype.ext hsum
    exact congrArg ψF heq ▸ ψF.map_add_eq_mul
      ⟨tr2K z.2, mem_Kadd.mpr (tr2K_mem z.2)⟩
      ⟨tr2K w.2, mem_Kadd.mpr (tr2K_mem w.2)⟩

/-- **The additive character of `E` factors through `tr3` at the `B` level.** -/
theorem psiTransport_factors (hcard : Nat.card E = p ^ (6 * m))
    (hB : Nat.card E = p ^ (3 * (2 * m))) (hp2 : p ≠ 2)
    (ψ : AddChar ↥(Ksub p (3 * m) E) ℂ)
    (hψne : ψ ≠ 0)
    (hψ : FactorsThroughTrace (p := p) (n := m) (E := ↥(Ksub p (3 * m) E))
      (card_Ksub_cubic hcard) ψ) :
    FactorsThroughTrace (p := p) (n := 2 * m) (E := E)
      hB (psiTransport (p := p) (m := m) hcard ψ) := by
  obtain ⟨ψF, hψFne, hψFfac⟩ := hψ
  have hfac : ∀ x : E, psiTransport (p := p) (m := m) hcard ψ x
      = psiB (p := p) (m := m) hcard ψF
          (tr3K (p := p) (n := 2 * m) hB x) := by
    intro x
    rw [psiTransport_apply, hψFfac ⟨trE (p := p) (m := m) x, trE_mem hcard x⟩]
    have harg : (⟨tr2K ((tr3K (p := p) (n := 2 * m) hB x).2),
        mem_Kadd.mpr (tr2K_mem ((tr3K (p := p) (n := 2 * m) hB x).2))⟩
        : ↥(Kadd (p := p) (n := m) (E := ↥(Ksub p (3 * m) E))))
        = tr3K (p := p) (n := m) (card_Ksub_cubic hcard)
            ⟨trE (p := p) (m := m) x, trE_mem hcard x⟩ := by
      apply Subtype.ext
      apply Subtype.ext
      show tr2 p m (tr3 p (2 * m) x) = tr3 p m (trE (p := p) (m := m) x)
      exact (tr_chain (p := p) (m := m) x).symm
    have hpsiB : psiB (p := p) (m := m) hcard ψF (tr3K (p := p) (n := 2 * m) hB x)
        = ψF ⟨tr2K ((tr3K (p := p) (n := 2 * m) hB x).2),
            mem_Kadd.mpr (tr2K_mem ((tr3K (p := p) (n := 2 * m) hB x).2))⟩ := rfl
    rw [hpsiB]
    exact (congrArg ψF harg).symm
  refine ⟨psiB (p := p) (m := m) hcard ψF, ?_, hfac⟩
  intro hzero
  obtain ⟨y, hy⟩ := AddChar.ne_zero_iff.mp hψne
  have hcard2 : Nat.card E = (p ^ (3 * m)) ^ 2 := by
    rw [hcard, show 6 * m = (3 * m) * 2 by ring, pow_mul]
  obtain ⟨x, hx⟩ := tr2_surj (p := p) (n := 3 * m) (E := E) hp2 y
  have h1 : psiTransport (p := p) (m := m) hcard ψ x = 1 := by
    rw [hfac x, hzero]
    rfl
  rw [psiTransport_apply] at h1
  have hsub : (⟨trE (p := p) (m := m) x, trE_mem hcard x⟩ : ↥(Ksub p (3 * m) E)) = y := by
    apply Subtype.ext
    simpa only [trE, tr2] using hx
  rw [hsub] at h1
  exact hy h1

/-- **Hasse--Davenport for the transported characters**: `g_E = -g_K^2`. -/
theorem gauss_transport (hcard : Nat.card E = p ^ (6 * m)) (hp2 : p ≠ 2)
    (χ : MulChar ↥(Ksub p (3 * m) E) ℂ) (hχ : χ ≠ 1)
    (ψ : AddChar ↥(Ksub p (3 * m) E) ℂ) :
    gauss (E := E) (chiTransport (p := p) (m := m) hcard χ)
        (psiTransport (p := p) (m := m) hcard ψ)
      = - (gauss (E := ↥(Ksub p (3 * m) E)) χ ψ) ^ 2 := by
  have hcard2 : Nat.card E = (p ^ (3 * m)) ^ 2 := by
    rw [hcard, show 6 * m = (3 * m) * 2 by ring, pow_mul]
  have h := hasse_davenport_two (p := p) (n := 3 * m) (E := E) hp2 hcard2 χ hχ ψ
  have hL : gauss (E := E) (chiTransport (p := p) (m := m) hcard χ)
        (psiTransport (p := p) (m := m) hcard ψ)
      = ∑ x : E, χ (normToK hcard2 x) * ψ (trToK hcard2 x) := by
    rw [gauss]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [chiTransport_apply, psiTransport_apply]
    have h1 : (⟨normE (p := p) (m := m) x, normE_mem hcard x⟩
        : ↥(Ksub p (3 * m) E)) = normToK hcard2 x := rfl
    have h2 : (⟨trE (p := p) (m := m) x, trE_mem hcard x⟩
        : ↥(Ksub p (3 * m) E)) = trToK hcard2 x := rfl
    rw [h1, h2]
  rw [hL, h, gauss]

/-- **Theorem 1.1's line-sum identity, with the characters transported.**  For `E = F_{s^6}`,
`K = F_{s^3}`, `B = F_{s^2}`, a nontrivial character `χ` of `K^*` trivial on `F_s^*` and a
character `ψ` of `K` that is a character of `F_s` composed with the trace, the line sums of the
transported characters satisfy `∑_{ℓ_1} χ_E = -(∑_B χ)^2`. -/
theorem line_sum_identity_transport (hcard : Nat.card E = p ^ (6 * m)) (hp2 : p ≠ 2)
    (χ : MulChar ↥(Ksub p (3 * m) E) ℂ) (hχ : χ ≠ 1)
    (hχK : ∀ c ∈ Kset p m ↥(Ksub p (3 * m) E), c ≠ 0 → χ c = 1)
    (ψ : AddChar ↥(Ksub p (3 * m) E) ℂ) (hψne : ψ ≠ 0)
    (hψ : FactorsThroughTrace (p := p) (n := m) (E := ↥(Ksub p (3 * m) E))
      (card_Ksub_cubic hcard) ψ) :
    (∑ q : MulAction.orbitRel.Quotient ↥(unitsPow (E := E) p (2 * m))
        (TraceZeroUnits p (2 * m) E),
        chiTransport (p := p) (m := m) hcard χ
          ((Quotient.out q : TraceZeroUnits p (2 * m) E).1 : E))
      = - (∑ q : MulAction.orbitRel.Quotient
          ↥(unitsPow (E := ↥(Ksub p (3 * m) E)) p m)
          (TraceZeroUnits p m ↥(Ksub p (3 * m) E)),
          χ ((Quotient.out q : TraceZeroUnits p m ↥(Ksub p (3 * m) E)).1
            : ↥(Ksub p (3 * m) E))) ^ 2 :=
  line_sum_identity (p := p) (m := m) (E := E) hcard
    (chiTransport (p := p) (m := m) hcard χ) (psiTransport (p := p) (m := m) hcard ψ)
    χ ψ
    (psiTransport_factors (p := p) (m := m) hcard (by rw [hcard]; congr 1; ring) hp2 ψ hψne hψ)
    (chiTransport_ne_one (p := p) (m := m) hcard χ hχ)
    (fun c hc hc0 => chiTransport_trivial (p := p) (m := m) hcard χ hχK hc hc0)
    hψ hχ hχK
    (gauss_transport (p := p) (m := m) hcard hp2 χ hχ ψ)

end Transport

end SingerNorm


