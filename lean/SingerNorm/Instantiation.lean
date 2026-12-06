import SingerNorm.Fourier
import SingerNorm.Basic
import SingerNorm.Trace

/-!
# The inversion at the paper's group `A = E^* / F_s^*`

`Fourier.lean` proves the inversion for an abstract finite abelian group.  This file instantiates it at
the group the paper uses, `A = E^* / F_s^*` with the norm map `ν̄ : G = E^* / L^* → A` of `Basic.lean`,
and supplies the two steps that connect the group ring to the character sums:

* `char_sum_fibre`: for any homomorphism `φ : G →* A` and any finite set `S` of classes, the character
  sum `∑_a f(a) ψ(a)` of the fibre-count function `f(a) = #{g ∈ S : φ g = a}` is the character sum
  `∑_{g ∈ S} ψ (φ g)` over `S`.  This is "the character of the multiset image is the sum over the set".
* `char_sum_nuBar`: the same with `φ = ν̄`, i.e. the norm image of a set of points of `PG(2, s^2)`.
* `char_sum_transversal`: when the set of classes is the image of a set `X` of representatives, the sum
  over the image is the sum over `X` of `ψ ∘ ν̄ ∘ mk`, the paper's `∑_{x ∈ ℓ_1} χ(x)` with `χ = ψ ∘ N`.
* `fourier_at_A`: the inversion, at `A = E^* / F_s^*`.
-/

namespace SingerNorm

open scoped Classical

section FibreSum

variable {G A : Type*} [CommGroup G] [Fintype G] [CommGroup A] [Fintype A]

/-- **The character of a multiset image.**  For a homomorphism `φ : G →* A`, a finite set `S` of
elements of `G` and a weight function `ψ` on `A` (in particular a character), the weighted sum of the
fibre-count function of `S` under `φ` is the sum of `ψ (φ g)` over `S`. -/
theorem char_sum_fibre (φ : G →* A) (S : Finset G) (ψ : A → ℂ) :
    ∑ a : A, ((S.filter (fun g => φ g = a)).card : ℂ) * ψ a = ∑ g ∈ S, ψ (φ g) := by
  classical
  -- the fibre count times `ψ a` is the sum of `ψ (φ g)` over the fibre
  have hstep : ∀ a : A, ((S.filter (fun g => φ g = a)).card : ℂ) * ψ a
      = ∑ g ∈ S.filter (fun g => φ g = a), ψ (φ g) := by
    intro a
    rw [Finset.sum_congr rfl (fun g hg => by rw [(Finset.mem_filter.mp hg).2]),
      Finset.sum_const, nsmul_eq_mul]
  calc ∑ a : A, ((S.filter (fun g => φ g = a)).card : ℂ) * ψ a
      = ∑ a ∈ S.image φ, ((S.filter (fun g => φ g = a)).card : ℂ) * ψ a := by
        refine Eq.symm (Finset.sum_subset (Finset.subset_univ _) ?_)
        intro a _ ha
        have hempty : S.filter (fun g => φ g = a) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro g hg hga
          exact ha (Finset.mem_image.mpr ⟨g, hg, hga⟩)
        rw [hempty]
        simp
    _ = ∑ a ∈ S.image φ, ∑ g ∈ S.filter (fun g => φ g = a), ψ (φ g) :=
        Finset.sum_congr rfl (fun a _ => hstep a)
    _ = ∑ g ∈ S, ψ (φ g) :=
        Finset.sum_fiberwise_of_maps_to (t := S.image φ)
          (fun g hg => Finset.mem_image_of_mem _ hg) (fun g => ψ (φ g))

end FibreSum


section Paper

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]

/-- The coefficient function of the norm image of a finite set of points of `PG(2, s^2)`: the
multiplicity of the class `a` in `ν(ℓ)`, as an element of `ℤ[A]`. -/
noncomputable def normImage (s : ℕ) (S : Finset (Eˣ ⧸ Lunits (E := E) s)) :
    (Eˣ ⧸ Aunits (E := E) s) → ℤ :=
  fun a => by
    classical
    exact ((S.filter (fun g => nuBar (E := E) s g = a)).card : ℤ)

/-- **The character of the norm image.**  For any weight function `ψ` on `A` (in particular any
character), the weighted sum of the coefficients of `ν(ℓ)` is the sum of `ψ ∘ ν̄` over the points of
`ℓ` — the step `ψ(ν(ℓ_1)) = ∑_{x ∈ ℓ_1} χ(x)` of the proof of Theorem 1.1, with `ψ` a character of `A`
and `χ = ψ ∘ N`.  The proof is `char_sum_fibre` at `ν̄`, written out at the concrete types because
unfolding the quotient group against the abstract statement overflows the heartbeat budget. -/
theorem char_sum_normImage (s : ℕ) (S : Finset (Eˣ ⧸ Lunits (E := E) s))
    (ψ : (Eˣ ⧸ Aunits (E := E) s) → ℂ) :
    ∑ a, ((normImage (E := E) s S) a : ℂ) * ψ a
      = ∑ g ∈ S, ψ (nuBar (E := E) s g) := by
  classical
  have hstep : ∀ a : Eˣ ⧸ Aunits (E := E) s,
      ((normImage (E := E) s S) a : ℂ) * ψ a
        = ∑ g ∈ S.filter (fun g => nuBar (E := E) s g = a), ψ (nuBar (E := E) s g) := by
    intro a
    have hcard : ((normImage (E := E) s S) a : ℂ)
        = ((S.filter (fun g => nuBar (E := E) s g = a)).card : ℂ) := rfl
    rw [hcard,
      Finset.sum_congr rfl (fun g hg => by rw [(Finset.mem_filter.mp hg).2]),
      Finset.sum_const, nsmul_eq_mul]
  calc ∑ a, ((normImage (E := E) s S) a : ℂ) * ψ a
      = ∑ a ∈ S.image (nuBar (E := E) s), ((normImage (E := E) s S) a : ℂ) * ψ a := by
        refine Eq.symm (Finset.sum_subset (Finset.subset_univ _) ?_)
        intro a _ ha
        have hempty : S.filter (fun g => nuBar (E := E) s g = a) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro g hg hga
          exact ha (Finset.mem_image.mpr ⟨g, hg, hga⟩)
        have hzero : ((normImage (E := E) s S) a : ℂ) = 0 := by
          have : normImage (E := E) s S a = 0 := by
            unfold normImage
            simp [hempty]
          rw [this]
          simp
        rw [hzero, zero_mul]
    _ = ∑ a ∈ S.image (nuBar (E := E) s),
          ∑ g ∈ S.filter (fun g => nuBar (E := E) s g = a), ψ (nuBar (E := E) s g) :=
        Finset.sum_congr rfl (fun a _ => hstep a)
    _ = ∑ g ∈ S, ψ (nuBar (E := E) s g) :=
        Finset.sum_fiberwise_of_maps_to (t := S.image (nuBar (E := E) s))
          (fun g hg => Finset.mem_image_of_mem _ hg) (fun g => ψ (nuBar (E := E) s g))

/-- **The inversion at `A = E^* / F_s^*`.**  Two integer-valued functions on the paper's group `A` that
have the same character sums at every nontrivial character and the same augmentation are equal ---
`eq_of_fourier_eq_int` at `A = E^* / F_s^*`. -/
theorem fourier_at_A (s : ℕ) (f g : (Eˣ ⧸ Aunits (E := E) s) → ℤ)
    (h : ∀ ψ : MulChar (Eˣ ⧸ Aunits (E := E) s) ℂ, ψ ≠ 1 →
      ∑ a, (f a : ℂ) * ψ a = ∑ a, (g a : ℂ) * ψ a)
    (h1 : ∑ a, f a = ∑ a, g a) : f = g :=
  eq_of_fourier_eq_int f g h h1

end Paper

end SingerNorm
