import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Lemma 1.4: the intersection numbers of a two-intersection set

A set `K` of points of a projective plane has *type `(m,n)` with respect to lines* if every line
meets it in `m` or in `n > m` points and both numbers occur.  The paper's proof of its Lemma 1.4 uses
nothing of `PG(2,q)` beyond the incidence axioms of a finite projective plane of order `q`, so the
statement is formalised here for any such plane: `q + 1` points on a line, `q + 1` lines through a
point, a unique line through two distinct points, a unique point on two distinct lines.

The proof is the paper's: for `P ∉ K` the number `x` of `n`-lines through `P` satisfies
`x (n - m) = |K| - (q+1) m`, and for `P ∈ K` the number `y` of `n`-lines through `P` satisfies
`y (n - m) = |K| - 1 - (q+1) (m-1)`; the two counting identities are `sum_hit_eq_card` and
`sum_hit_eq_card_add`, their difference gives `(y - x) (n - m) = q`, and `n - m` divides `q`.

The second sentence of the paper's Lemma 1.4 (`n - m = 1` forces `K` or its complement to be a single
point) is not part of this file.
-/

namespace SingerNorm

open Finset

structure Plane (q : ℕ) where
  Point : Type
  Line : Type
  [pointFintype : Fintype Point]
  [lineFintype : Fintype Line]
  [pointDecEq : DecidableEq Point]
  [lineDecEq : DecidableEq Line]
  inc : Point → Line → Prop
  [incDec : DecidableRel inc]
  line_card : ∀ l : Line, (univ.filter (fun p => inc p l)).card = q + 1
  point_card : ∀ p : Point, (univ.filter (fun l => inc p l)).card = q + 1
  line_unique : ∀ p p' : Point, p ≠ p' → ∃! l : Line, inc p l ∧ inc p' l
  point_unique : ∀ l l' : Line, l ≠ l' → ∃! p : Point, inc p l ∧ inc p l'

attribute [instance] Plane.pointFintype Plane.lineFintype Plane.pointDecEq Plane.lineDecEq Plane.incDec

namespace Plane

variable {q : ℕ} (PP : Plane q)

def pts (l : PP.Line) : Finset PP.Point := univ.filter (fun p => PP.inc p l)
def thru (p : PP.Point) : Finset PP.Line := univ.filter (fun l => PP.inc p l)
def hit (K : Finset PP.Point) (l : PP.Line) : Finset PP.Point := K.filter (fun p => PP.inc p l)

lemma card_pts (l : PP.Line) : (PP.pts l).card = q + 1 := PP.line_card l
lemma card_thru (p : PP.Point) : (PP.thru p).card = q + 1 := PP.point_card p

lemma mem_thru {p : PP.Point} {l : PP.Line} : l ∈ PP.thru p ↔ PP.inc p l := by
  simp [thru]

lemma mem_hit {K : Finset PP.Point} {p : PP.Point} {l : PP.Line} :
    p ∈ PP.hit K l ↔ p ∈ K ∧ PP.inc p l := by
  simp [hit]

lemma mem_pts {p : PP.Point} {l : PP.Line} : p ∈ PP.pts l ↔ PP.inc p l := by
  simp [pts]

/-- Two distinct lines through a point meet only at it. -/
lemma eq_of_mem_thru_of_mem_thru {l l' : PP.Line} {p x : PP.Point}
    (hl : l ∈ PP.thru p) (hl' : l' ∈ PP.thru p) (hxl : PP.inc x l) (hxl' : PP.inc x l')
    (hne : l ≠ l') : x = p := by
  obtain ⟨y, ⟨hyl, hyl'⟩, huniq⟩ := PP.point_unique l l' hne
  exact (huniq x ⟨hxl, hxl'⟩).trans (huniq p ⟨PP.mem_thru.mp hl, PP.mem_thru.mp hl'⟩).symm

lemma disjoint_hit {K : Finset PP.Point} {p : PP.Point} (hp : p ∉ K) :
    (PP.thru p : Set PP.Line).PairwiseDisjoint (fun l => PP.hit K l) := by
  intro l hl l' hl' hne
  show Disjoint (PP.hit K l) (PP.hit K l')
  rw [Finset.disjoint_left]
  intro x hx hx'
  have hxK : x ∈ K := (PP.mem_hit.mp hx).1
  have hxp : x ≠ p := by
    intro h
    rw [h] at hxK
    exact hp hxK
  exact hxp (PP.eq_of_mem_thru_of_mem_thru hl hl' (PP.mem_hit.mp hx).2 (PP.mem_hit.mp hx').2 hne)

lemma disjoint_erase_hit {K : Finset PP.Point} {p : PP.Point} :
    (PP.thru p : Set PP.Line).PairwiseDisjoint (fun l => (PP.hit K l).erase p) := by
  intro l hl l' hl' hne
  show Disjoint ((PP.hit K l).erase p) ((PP.hit K l').erase p)
  rw [Finset.disjoint_left]
  intro x hx hx'
  have hxl : PP.inc x l := (PP.mem_hit.mp (Finset.mem_erase.mp hx).2).2
  have hxl' : PP.inc x l' := (PP.mem_hit.mp (Finset.mem_erase.mp hx').2).2
  exact (Finset.mem_erase.mp hx).1 (PP.eq_of_mem_thru_of_mem_thru hl hl' hxl hxl' hne)

/-- Points of `K` on the lines through a point outside `K` are counted once: the sum is `|K|`. -/
lemma sum_hit_eq_card {K : Finset PP.Point} {p : PP.Point} (hp : p ∉ K) :
    ∑ l ∈ PP.thru p, (PP.hit K l).card = K.card := by
  classical
  have hbU : (PP.thru p).biUnion (fun l => PP.hit K l) = K := by
    ext x
    simp only [Finset.mem_biUnion, PP.mem_hit, PP.mem_thru]
    constructor
    · rintro ⟨l, -, hxK, -⟩; exact hxK
    · intro hxK
      obtain ⟨l, ⟨hpl, hxl⟩, -⟩ := PP.line_unique p x (by rintro rfl; exact hp hxK)
      exact ⟨l, hpl, hxK, hxl⟩
  calc ∑ l ∈ PP.thru p, (PP.hit K l).card
      = ((PP.thru p).biUnion (fun l => PP.hit K l)).card :=
        (Finset.card_biUnion (PP.disjoint_hit hp)).symm
    _ = K.card := by rw [hbU]

/-- Points of `K` on the lines through a point of `K`: `p` counts `q+1` times, every other point
of `K` once, so the sum is `|K| + q`. -/
lemma sum_hit_eq_card_add {K : Finset PP.Point} {p : PP.Point} (hp : p ∈ K) :
    ∑ l ∈ PP.thru p, (PP.hit K l).card = K.card + q := by
  classical
  have hstep : ∀ l ∈ PP.thru p, (PP.hit K l).card = ((PP.hit K l).erase p).card + 1 := by
    intro l hl
    rw [Finset.card_erase_add_one (PP.mem_hit.mpr ⟨hp, PP.mem_thru.mp hl⟩)]
  have hbU : (PP.thru p).biUnion (fun l => (PP.hit K l).erase p) = K.erase p := by
    ext x
    constructor
    · intro hx
      obtain ⟨l, -, hxl⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hxp, hxl'⟩ := Finset.mem_erase.mp hxl
      exact Finset.mem_erase.mpr ⟨hxp, (PP.mem_hit.mp hxl').1⟩
    · intro hx
      obtain ⟨hxp, hxK⟩ := Finset.mem_erase.mp hx
      obtain ⟨l, ⟨hpl, hxl⟩, -⟩ := PP.line_unique p x (by rintro rfl; exact hxp rfl)
      exact Finset.mem_biUnion.mpr
        ⟨l, PP.mem_thru.mpr hpl, Finset.mem_erase.mpr ⟨hxp, PP.mem_hit.mpr ⟨hxK, hxl⟩⟩⟩
  have hsum : ∑ l ∈ PP.thru p, (PP.hit K l).card
      = (∑ l ∈ PP.thru p, ((PP.hit K l).erase p).card) + (PP.thru p).card := by
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have herase : ∑ l ∈ PP.thru p, ((PP.hit K l).erase p).card = (K.erase p).card := by
    calc ∑ l ∈ PP.thru p, ((PP.hit K l).erase p).card
        = ((PP.thru p).biUnion (fun l => (PP.hit K l).erase p)).card :=
          (Finset.card_biUnion PP.disjoint_erase_hit).symm
      _ = (K.erase p).card := by rw [hbU]
  rw [hsum, herase, PP.card_thru]
  have h := Finset.card_erase_add_one hp
  omega

/-- Splitting a sum over the lines through a point by the two possible intersection numbers. -/
lemma sum_hit_eq_split {K : Finset PP.Point} {p : PP.Point} {m n : ℕ}
    (htype : ∀ l, (PP.hit K l).card = m ∨ (PP.hit K l).card = n) :
    ∑ l ∈ PP.thru p, (PP.hit K l).card
      = ((PP.thru p).filter (fun l => (PP.hit K l).card = n)).card * n
        + ((PP.thru p).filter (fun l => ¬ (PP.hit K l).card = n)).card * m := by
  classical
  have hsplit : ∑ l ∈ PP.thru p, (PP.hit K l).card
      = (∑ l ∈ (PP.thru p).filter (fun l => (PP.hit K l).card = n), (PP.hit K l).card)
        + (∑ l ∈ (PP.thru p).filter (fun l => ¬ (PP.hit K l).card = n), (PP.hit K l).card) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := PP.thru p)
      (p := fun l => (PP.hit K l).card = n) (f := fun l => (PP.hit K l).card)]
  have hA : (∑ l ∈ (PP.thru p).filter (fun l => (PP.hit K l).card = n), (PP.hit K l).card)
      = ((PP.thru p).filter (fun l => (PP.hit K l).card = n)).card * n := by
    rw [Finset.sum_congr rfl (fun l hl => (Finset.mem_filter.mp hl).2), Finset.sum_const,
      smul_eq_mul]
  have hB : (∑ l ∈ (PP.thru p).filter (fun l => ¬ (PP.hit K l).card = n), (PP.hit K l).card)
      = ((PP.thru p).filter (fun l => ¬ (PP.hit K l).card = n)).card * m := by
    have hm : ∀ l ∈ (PP.thru p).filter (fun l => ¬ (PP.hit K l).card = n), (PP.hit K l).card = m := by
      intro l hl
      have hne := (Finset.mem_filter.mp hl).2
      rcases htype l with h | h
      · exact h
      · exact absurd h hne
    rw [Finset.sum_congr rfl hm, Finset.sum_const, smul_eq_mul]
  rw [hsplit, hA, hB]

/-- The two parts of the split exhaust the lines through a point. -/
lemma card_split_add (p : PP.Point) (K : Finset PP.Point) (n : ℕ) :
    ((PP.thru p).filter (fun l => (PP.hit K l).card = n)).card
      + ((PP.thru p).filter (fun l => ¬ (PP.hit K l).card = n)).card = q + 1 := by
  classical
  rw [Finset.filter_card_add_filter_neg_card_eq_card (p := fun l => (PP.hit K l).card = n),
    PP.card_thru]

/-- **Lemma 1.4, divisibility part.**  If every line of a finite projective plane of order `q` meets a
set `K` in `m` or `n > m` points, and both numbers occur, then `n - m` divides `q`. -/
theorem lemma14_divisibility (hq : 0 < q) {m n : ℕ} (hmn : m < n) (K : Finset PP.Point)
    (htype : ∀ l, (PP.hit K l).card = m ∨ (PP.hit K l).card = n)
    (hm : ∃ l, (PP.hit K l).card = m) (hn : ∃ l, (PP.hit K l).card = n) :
    (n - m) ∣ q := by
  classical
  have hnle : n ≤ q + 1 := by
    obtain ⟨l, hl⟩ := hn
    have hle : (PP.hit K l).card ≤ (PP.pts l).card :=
      Finset.card_le_card (fun x hx => PP.mem_pts.mpr (PP.mem_hit.mp hx).2)
    rwa [hl, PP.card_pts] at hle
  have hnm : 0 < n := lt_of_le_of_lt (Nat.zero_le m) hmn
  -- a point of `K`
  obtain ⟨l0, hl0⟩ := hn
  have hne0 : (PP.hit K l0).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro h
    rw [h] at hl0
    simp at hl0
    omega
  obtain ⟨p0, hp0'⟩ := hne0
  have hp0 : p0 ∈ K := (PP.mem_hit.mp hp0').1
  -- a point outside `K`
  obtain ⟨l1, hl1⟩ := hm
  have hssub : PP.hit K l1 ⊂ PP.pts l1 := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx => PP.mem_pts.mpr (PP.mem_hit.mp hx).2, ?_⟩
    rintro h
    have hc : (PP.hit K l1).card = (PP.pts l1).card := by rw [h]
    rw [hl1, PP.card_pts] at hc
    omega
  obtain ⟨p1, hp1pts, hp1'⟩ := Finset.exists_of_ssubset hssub
  have hp1 : p1 ∉ K := by
    intro h
    exact hp1' (PP.mem_hit.mpr ⟨h, PP.mem_pts.mp hp1pts⟩)
  -- the two equations
  have eq1 : ((PP.thru p1).filter (fun l => (PP.hit K l).card = n)).card * n
      + (q + 1 - ((PP.thru p1).filter (fun l => (PP.hit K l).card = n)).card) * m = K.card := by
    have hsplit := PP.sum_hit_eq_split (K := K) (p := p1) (m := m) (n := n) htype
    have hcard := PP.sum_hit_eq_card (K := K) (p := p1) hp1
    have hB : ((PP.thru p1).filter (fun l => ¬ (PP.hit K l).card = n)).card
        = q + 1 - ((PP.thru p1).filter (fun l => (PP.hit K l).card = n)).card := by
      have h := PP.card_split_add (p := p1) (K := K) (n := n)
      omega
    rw [hB] at hsplit
    rw [← hsplit]
    exact hcard
  have eq2 : ((PP.thru p0).filter (fun l => (PP.hit K l).card = n)).card * n
      + (q + 1 - ((PP.thru p0).filter (fun l => (PP.hit K l).card = n)).card) * m = K.card + q := by
    have hsplit := PP.sum_hit_eq_split (K := K) (p := p0) (m := m) (n := n) htype
    have hcard := PP.sum_hit_eq_card_add (K := K) (p := p0) hp0
    have hB : ((PP.thru p0).filter (fun l => ¬ (PP.hit K l).card = n)).card
        = q + 1 - ((PP.thru p0).filter (fun l => (PP.hit K l).card = n)).card := by
      have h := PP.card_split_add (p := p0) (K := K) (n := n)
      omega
    rw [hB] at hsplit
    rw [← hsplit]
    exact hcard
  set X := ((PP.thru p1).filter (fun l => (PP.hit K l).card = n)).card with hX
  set Y := ((PP.thru p0).filter (fun l => (PP.hit K l).card = n)).card with hY
  have hXle : X ≤ q + 1 := by
    rw [hX]
    exact le_trans (Finset.card_filter_le _ _) (le_of_eq (PP.card_thru p1))
  have hYle : Y ≤ q + 1 := by
    rw [hY]
    exact le_trans (Finset.card_filter_le _ _) (le_of_eq (PP.card_thru p0))
  have e1 : (X : ℤ) * (n : ℤ) + ((((q + 1 : ℕ) : ℤ) - (X : ℤ)) * (m : ℤ)) = (K.card : ℤ) := by
    have h : ((X * n + (q + 1 - X) * m : ℕ) : ℤ) = (K.card : ℤ) := by rw [eq1]
    push_cast at h ⊢
    rw [Nat.cast_sub hXle] at h
    push_cast at h ⊢
    linarith
  have e2 : (Y : ℤ) * (n : ℤ) + ((((q + 1 : ℕ) : ℤ) - (Y : ℤ)) * (m : ℤ)) = (K.card : ℤ) + (q : ℤ) := by
    have h : ((Y * n + (q + 1 - Y) * m : ℕ) : ℤ) = ((K.card + q : ℕ) : ℤ) := by rw [eq2]
    push_cast at h ⊢
    rw [Nat.cast_sub hYle] at h
    push_cast at h ⊢
    linarith
  have hkey : ((Y : ℤ) - (X : ℤ)) * ((n : ℤ) - (m : ℤ)) = (q : ℤ) := by linarith [e1, e2]
  have hnmpos : (0 : ℤ) < (n : ℤ) - (m : ℤ) := by
    have : (m : ℤ) < (n : ℤ) := by exact_mod_cast hmn
    linarith
  have hqpos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hYX : (0 : ℤ) < (Y : ℤ) - (X : ℤ) := by nlinarith [hkey, hnmpos, hqpos]
  have hdvd : (((n - m : ℕ)) : ℤ) ∣ (q : ℤ) := by
    refine ⟨((Y : ℤ) - (X : ℤ)).toNat, ?_⟩
    have hcast : ((n - m : ℕ) : ℤ) = (n : ℤ) - (m : ℤ) := by rw [Nat.cast_sub hmn.le]
    rw [hcast, Int.toNat_of_nonneg (le_of_lt hYX)]
    linarith [hkey]
  exact Int.natCast_dvd_natCast.mp hdvd

end Plane

end SingerNorm
