-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.DistinguishedHorizontal
public import Zonotope.DistinguishedSlide

@[expose] public section
noncomputable section

open Set
open scoped Pointwise
namespace Zonotope

namespace Distinguished

variable {n q : ℕ} {P : Set (Vec n)} {e : Vec n}
    {B : Vec (q+1+1) →ₗ[ℝ] Vec n}

/-- Both extras are horizontal after absorbing a possible old-line segment.
Use the first ordinary column as the new distinguished direction. -/
theorem product_case (ih : AttachClaim n q) (h : Chart P e B) (a : ℝ) {x y : Vec n}
    (hx : x ∈ horizontal B) (hy : y ∈ horizontal B) :
    Tree (Returns P e (q+1)) (2*q+1)
      (P + seg (a • e) + zone (ordinary B) + seg x + seg y) := by
  let d := ordinary B 0
  let tail := Fin.tail (ordinary B)
  let Q := P + seg (a • e) + seg d
  let b : Fin (q+2) → Vec n := Fin.cons x (Fin.cons y tail)
  have hd : d ∈ horizontal B := Submodule.subset_span (mem_range_self 0)
  have hne : d ≠ 0 := image_axis_ne h _
  have hbase := seg_base h.base (a • e)
  have hs : ambient Q = ambient P ⊔ line d := by
    unfold Q
    rw [span_add_seg hbase.zero,
      span_add_seg h.base.zero, sup_eq_left.mpr (line_le ((ambient P).smul_mem _ (root_mem h)))]
  have hcols : line d ⊔ ambient (range tail) = horizontal B := by
    rw [← span_cons]
    simp only [d, tail, Fin.cons_self_tail, horizontal]
  have hcover : line d ⊔ ambient (range b) = horizontal B := by
    unfold b
    rw [span_cons, span_cons, sup_left_comm (line d), sup_left_comm (line d), hcols,
      sup_eq_right.mpr (line_le hy), sup_eq_right.mpr (line_le hx)]
  have hatt : Attached Q d q (horizontal B) b :=
    reattach (horizontal_compl h) (horizontal_dim h) (seg_base hbase d) hs hd hne hcover
  have heq : P + seg (a • e) + zone (ordinary B) + seg x + seg y = Q + zone b := by
    have ht : zone (ordinary B) = zone tail + seg d := Zono.eq_add_segment_tail _
    unfold Q b
    rw [ht, zone_cons, zone_cons]
    ac_rfl
  rw [heq]
  apply graft (ih hatt (outside_le d b))
  rintro L hL ⟨γ, hγ, c, rfl⟩
  refine Tree.leaf hL ⟨|a|, abs_nonneg _, Fin.cons ((1+γ) • d) c, ?_⟩
  unfold Q
  rw [add_assoc _ (seg d), seg_add d hγ, zone_cons, seg_abs]
  ac_rfl

/-- For a generator with two nonzero components, enlarge the base by that
generator and use its horizontal part for the new distinguished direction. -/
theorem tilted_case (ih : AttachClaim n q) (h : Chart P e B) {a : ℝ} {x z : Vec n}
    (hx : x ∈ horizontal B) (hz : z ∈ horizontal B) (hne : z ≠ 0) (ha : a ≠ 0) :
    Tree (Returns P e (q+1)) (2*q+1)
      (P + zone (ordinary B) + seg x + seg (a • e + z)) := by
  let b : Fin (q+2) → Vec n := Fin.cons x (ordinary B)
  have hs : ambient (P + seg (a • e + z)) = ambient P ⊔ line z := by
    rw [span_add_seg h.base.zero, sup_shift ((ambient P).smul_mem a (root_mem h))]
  have hcover : line z ⊔ ambient (range b) = horizontal B := by
    unfold b
    rw [span_cons, sup_eq_right.mpr (line_le hx), sup_eq_right.mpr (line_le hz)]
  have hatt : Attached (P + seg (a • e + z)) z q (horizontal B) b :=
    reattach (horizontal_compl h) (horizontal_dim h) (seg_base h.base _) hs hz hne hcover
  have heq : P + zone (ordinary B) + seg x + seg (a • e + z) =
      P + seg (a • e + z) + zone b := by
    unfold b
    rw [zone_cons]
    ac_rfl
  rw [heq]
  have he : e ≠ 0 := h.first ▸ image_axis_ne h 0
  exact graft (ih hatt (outside_le z b)) fun _ =>
    finish_leaf (horizontal_compl h) (horizontal_dim h) h.base (root_mem h) he ha

end Distinguished

open Distinguished in
/-- Proposition 3.1, distinguished coordinate zero. One induction on the horizontal
space, followed by at most one slide, suffices at every leaf. -/
theorem distinguished_claim {n p : ℕ} (hp : 2 ≤ p) (ih : AttachClaim n (p-1)) :
    DistinguishedClaim n p := by
  cases p with
  | zero => omega
  | succ q =>
    change AttachClaim n q at ih
    intro P e B h u v hu
    rw [block, pair_eq_add_segments]
    change Tree (Returns P e (q+1)) (2*q+1)
      (P + zone (ordinary B) + seg (B u) + seg (B v))
    have hx := mem_horizontal B hu
    by_cases hv : v 0 = 0
    · have ht := product_case ih h 0 hx (mem_horizontal B hv)
      rwa [zero_smul, seg_zero] at ht
    rw [Distinguished.split h v]
    by_cases hz : B (v - v 0 • axis 0) = 0
    · have ht := product_case ih h (v 0) hx (horizontal B).zero_mem
      rw [seg_zero] at ht
      rw [hz, add_zero, add_right_comm, add_right_comm P]
      exact ht
    exact tilted_case ih h hx (horizontal_part B v) hz hv

end Zonotope
