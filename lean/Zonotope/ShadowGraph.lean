-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.CapDefs

@[expose] public section
noncomputable section

open Set
open scoped Topology
namespace Zonotope
namespace Cap
namespace Graph

variable {n : ℕ}

/-- A common compactification of the trajectories, retaining the speed coordinate. -/
def hull (S : Set (Vec n)) (α : Vec n → ℝ) : Set (Vec n × ℝ) :=
  closure (convexHull ℝ ((fun x => (x, α x)) '' S))

theorem convex_hull (S : Set (Vec n)) (α : Vec n → ℝ) : Convex ℝ (hull S α) :=
  (convex_convexHull ℝ _).closure

theorem compact_hull {S : Set (Vec n)} {α : Vec n → ℝ}
    (hS : Bornology.IsBounded S) (hα : Bornology.IsBounded (α '' S)) :
    IsCompact (hull S α) := by
  apply Bornology.IsBounded.isCompact_closure
  apply isBounded_convexHull.mpr
  apply (hS.prod hα).subset
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hx, mem_image_of_mem α hx⟩

/-- Evaluation of a trajectory at time `t` is linear in the starting point and speed. -/
def position (d : Vec n) (t : ℝ) : (Vec n × ℝ) →ₗ[ℝ] Vec n :=
  LinearMap.fst ℝ (Vec n) ℝ + (t • LinearMap.snd ℝ (Vec n) ℝ).smulRight d

theorem position_apply (d : Vec n) (t : ℝ) (p : Vec n × ℝ) :
    position d t p = p.1 + (t * p.2) • d := rfl

theorem image_hull {S : Set (Vec n)} {α : Vec n → ℝ}
    (h : IsCompact (hull S α)) (d : Vec n) (t : ℝ) :
    position d t '' hull S α = shadow S α d t := by
  have hc := (position d t).continuous_of_finiteDimensional
  have hclosed := (h.image hc).isClosed
  unfold hull at hclosed ⊢
  unfold shadow
  rw [show (fun x => x + (t * α x) • d) '' S =
        position d t '' ((fun x => (x, α x)) '' S) by rw [image_image]; rfl,
    ← LinearMap.image_convexHull]
  exact Subset.antisymm (image_closure_subset_closure_image hc)
    (closure_minimal (image_mono subset_closure) hclosed)

theorem regular_shadow {S : Set (Vec n)} {α : Vec n → ℝ}
    (h : IsCompact (hull S α)) (d : Vec n) (t : ℝ) :
    Regular (shadow S α d t) := by
  rw [← image_hull h]
  exact ⟨h.image (position d t).continuous_of_finiteDimensional,
    (convex_hull S α).linear_image _⟩

/-- The segment from any starting point to an interior point extends a little
further inside the set. This also works when the two points coincide. -/
theorem extend {M : Set (Vec n)} {z : Vec n} (hz : z ∈ interior M) (w : Vec n) :
    ∃ y ∈ M, z ∈ openSegment ℝ w y := by
  have h := AffineMap.lineMap_apply_one (k := ℝ) w z
  obtain ⟨t, ht, hy⟩ := (AffineMap.lineMap_continuous.tendsto' _ _ h).eventually_mem
    (mem_interior_iff_mem_nhds.1 hz) |>.exists_gt
  refine ⟨_, hy, ?_⟩
  nth_rw 1 [← AffineMap.lineMap_apply_zero (k := ℝ) w z, ← image_openSegment]
  exact ⟨1, Ioo_subset_openSegment ⟨zero_lt_one, ht⟩, h⟩

section Lift

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E}
    {f g m : E →ₗ[ℝ] Vec n}

/-- Average two witnesses, one for each endpoint. -/
theorem simultaneous (hC : Convex ℝ C) (hf : (interior (f '' C)).Nonempty)
    (hg : (interior (g '' C)).Nonempty) :
    ∃ p ∈ C, f p ∈ interior (f '' C) ∧ g p ∈ interior (g '' C) := by
  obtain ⟨x, hx⟩ := hf
  obtain ⟨y, hy⟩ := hg
  obtain ⟨p, hp, rfl⟩ := interior_subset hx
  obtain ⟨q, hq, rfl⟩ := interior_subset hy
  have hpos : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum : (1 : ℝ) / 2 + 1 / 2 = 1 := by norm_num
  refine ⟨_, hC hp hq hpos.le hpos.le hsum, ?_, ?_⟩
  · rw [map_add, map_smul, map_smul]
    exact (hC.linear_image f).combo_interior_self_mem_interior hx
      (mem_image_of_mem f hq) hpos hpos.le hsum
  · rw [map_add, map_smul, map_smul]
    exact (hC.linear_image g).combo_self_interior_mem_interior
      (mem_image_of_mem g hp) hy hpos.le hpos hsum

/-- Lift a prescribed interior point of a third image while remaining interior
in both endpoint images. The set of lifts need not itself have interior. -/
theorem lift_interior (hC : Convex ℝ C) (hf : (interior (f '' C)).Nonempty)
    (hg : (interior (g '' C)).Nonempty) {z : Vec n} (hz : z ∈ interior (m '' C)) :
    ∃ p ∈ C, m p = z ∧ f p ∈ interior (f '' C) ∧ g p ∈ interior (g '' C) := by
  obtain ⟨p, hp, hfp, hgp⟩ := simultaneous hC hf hg
  obtain ⟨_, ⟨q, hq, rfl⟩, a, b, ha, hb, hab, hz'⟩ := extend hz (m p)
  refine ⟨_, hC hp hq ha.le hb.le hab, ?_, ?_, ?_⟩
  · rw [map_add, map_smul, map_smul]
    exact hz'
  · rw [map_add, map_smul, map_smul]
    exact (hC.linear_image f).combo_interior_self_mem_interior hfp
      (mem_image_of_mem f hq) ha hb.le hab
  · rw [map_add, map_smul, map_smul]
    exact (hC.linear_image g).combo_interior_self_mem_interior hgp
      (mem_image_of_mem g hq) ha hb.le hab

end Lift

theorem le_support {K : Set (Vec n)} (hK : IsCompact K) {x : Vec n} (hx : x ∈ K)
    (z u : Vec n) : dotProduct u (x - z) ≤ support K z u := by
  have hc : Continuous (fun y => dotProduct u (y - z)) :=
    continuous_const.dotProduct (continuous_id.sub continuous_const)
  exact le_csSup (hK.image hc).bddAbove (mem_image_of_mem _ hx)

/-- Equal evaluations on the direction give the same speed contribution.
The two extra displacements of the centers cancel in the weighted sum. -/
theorem trajectory_identity (p w : Vec n × ℝ) (d : Vec n) (s t : ℝ)
    {a b r q : ℝ} (hab : a + b = 1) (hrq : a * r + b * q = 0)
    {u v : Vec n} (huv : dotProduct u d = dotProduct v d) :
    dotProduct (a • u + b • v)
        (position d (a * s + b * t) w - position d (a * s + b * t) p) =
      a * dotProduct u (position d s w - linePoint (position d s p) d r) +
      b * dotProduct v (position d t w - linePoint (position d t p) d q) := by
  simp only [position_apply, linePoint, add_dotProduct, smul_dotProduct, dotProduct_sub,
    dotProduct_add, dotProduct_smul, smul_eq_mul, huv]
  linear_combination (a * s + b * t) * (w.2 - p.2) * dotProduct v d * hab +
    dotProduct v d * hrq

/-- Compare support functions using one common trajectory for every point
tested in the middle image. -/
theorem support_image {C : Set (Vec n × ℝ)} (hC : IsCompact C) {p : Vec n × ℝ}
    (hp : p ∈ C) {d : Vec n} {s t a b r q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hrq : a * r + b * q = 0)
    {u v : Vec n} (huv : dotProduct u d = dotProduct v d) :
    support (position d (a * s + b * t) '' C) (position d (a * s + b * t) p)
        (a • u + b • v) ≤
      a * support (position d s '' C) (linePoint (position d s p) d r) u +
      b * support (position d t '' C) (linePoint (position d t p) d q) v := by
  refine csSup_le ?_ ?_
  · exact ⟨_, _, ⟨p, hp, rfl⟩, rfl⟩
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  refine (trajectory_identity p w d s t hab hrq huv).trans_le ?_
  have hk (c : ℝ) := hC.image (position d c).continuous_of_finiteDimensional
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_support (hk s) (mem_image_of_mem _ hw) _ _) ha)
    (mul_le_mul_of_nonneg_left (le_support (hk t) (mem_image_of_mem _ hw) _ _) hb)

end Graph

/-- If both endpoint images of a bounded shadow system have nonempty interior,
each interior middle center lifts to interior centers in both endpoint images. -/
theorem shadow_geometry (n : ℕ) : ShadowGeometry n := by
  intro S α d s t a b hS hα _hd ha hb hab
  dsimp only
  intro hK hL _hM
  have hc := Graph.compact_hull hS hα
  refine ⟨Graph.regular_shadow hc d s, Graph.regular_shadow hc d t,
    Graph.regular_shadow hc d (a * s + b * t), ?_⟩
  simp only [← Graph.image_hull hc] at hK hL ⊢
  intro z hz
  obtain ⟨p, hp, rfl, hs, ht⟩ := Graph.lift_interior (Graph.convex_hull S α) hK hL hz
  refine ⟨_, hs, _, ht, ?_⟩
  intro r q hrq u v huv
  exact Graph.support_image hc hp ha.le hb.le hab hrq huv

end Cap
end Zonotope
