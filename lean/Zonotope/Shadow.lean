-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal Pointwise
namespace Zonotope

variable {n N : ℕ}

namespace Shadow

/-- A position and a speed determine the entire trajectory. -/
def position (d : Vec n) (t : ℝ) (p : Vec n × ℝ) : Vec n :=
  p.1 + (t * p.2) • d

theorem continuous_position (d : Vec n) (t : ℝ) : Continuous (position d t) := by
  unfold position
  fun_prop

/-- A dense subsystem has the prescribed closed hull at every time when the
whole image is convex. The same dense set works at all times. -/
theorem dense_hull {S U : Set (Vec n × ℝ)} (hU : IsCompact U)
    (hs : S ⊆ U) (hdense : U ⊆ closure S) (d : Vec n) (t : ℝ)
    (hc : Convex ℝ (position d t '' U)) :
    closure (convexHull ℝ (position d t '' S)) = position d t '' U := by
  refine Subset.antisymm ?_ ?_
  · exact closure_minimal (convexHull_min (image_mono hs) hc)
      (hU.image (continuous_position d t)).isClosed
  · exact (image_mono hdense).trans <|
      (image_closure_subset_closure_image (continuous_position d t)).trans
        (closure_mono (subset_convexHull ℝ _))

/-- The ambient norm on `Vec` is the sup norm. Use the dot product here,
as required by the Euclidean normalization in Meyer–Reisner. -/
theorem unit_scale {d : Vec n} (hd : d ≠ 0) :
    ∃ r : ℝ, r ≠ 0 ∧ dotProduct (r⁻¹ • d) (r⁻¹ • d) = 1 := by
  have hnn : 0 ≤ dotProduct d d := Finset.sum_nonneg fun i _ => mul_self_nonneg (d i)
  have hpos : 0 < dotProduct d d :=
    hnn.lt_of_ne (Ne.symm (mt dotProduct_self_eq_zero.mp hd))
  let r := Real.sqrt (dotProduct d d)
  have hr : r ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hr2 : r ^ 2 = dotProduct d d := Real.sq_sqrt hnn
  refine ⟨r, hr, ?_⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← hr2, sq, inv_mul_cancel_left₀ hr, inv_mul_cancel₀ hr]

/-- Rebase the countably many lines at a collision-free time. The rescaled
speeds are bounded on the new base because the original pairs lie in a
compact set. There is no regularity requirement on the speed function. -/
theorem represent
    (hrebase : ∀ (S : Set (Vec n × ℝ)), S.Countable → ∀ d : Vec n, d ≠ 0 →
      ∃ t : ℝ, Set.InjOn (fun p : Vec n × ℝ => p.1 + (t*p.2) • d) S)
    {U : Set (Vec n × ℝ)} (hU : IsCompact U) {d : Vec n} (hd : d ≠ 0)
    (hc : ∀ t, Convex ℝ (position d t '' U)) :
    ∃ (M : Set (Vec n)) (a : Vec n → ℝ) (e : Vec n) (t₀ : ℝ),
      Bornology.IsBounded M ∧ Bornology.IsBounded (a '' M) ∧ dotProduct e e = 1 ∧
      ∀ t, shadow M a e (t - t₀) = position d t '' U := by
  obtain ⟨S, hcount, hs, hdense⟩ := TopologicalSpace.exists_countable_dense_subset U
  obtain ⟨t₀, hinj⟩ := hrebase S hcount d hd
  change InjOn (position d t₀) S at hinj
  obtain ⟨r, hr, hunit⟩ := unit_scale hd
  let a := fun x => r * (Function.invFunOn (position d t₀) S x).2
  have ha (p) (hp : p ∈ S) : a (position d t₀ p) = r * p.2 := by
    unfold a
    rw [hinj.leftInvOn_invFunOn hp]
  refine ⟨position d t₀ '' S, a, r⁻¹ • d, t₀, ?_, ?_, hunit, ?_⟩
  · exact (hU.image (continuous_position d t₀)).isBounded.subset (image_mono hs)
  · have h : Continuous (fun p : Vec n × ℝ => r * p.2) := continuous_const.mul continuous_snd
    refine (hU.image h).isBounded.subset ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hs hp, (ha p hp).symm⟩
  · intro t
    unfold shadow
    rw [image_image, ← dense_hull hU hs hdense d t (hc t)]
    apply congrArg (fun A => closure (convexHull ℝ A))
    apply image_congr
    intro p hp
    rw [ha p hp, smul_smul, mul_assoc, mul_comm r p.2, mul_assoc,
      mul_inv_cancel₀ hr, mul_one]
    unfold position
    rw [add_assoc, ← add_smul, ← add_mul, add_sub_cancel]

private theorem convexOn_of_Icc {f : ℝ → ℝ}
    (hf : ∀ l r : ℝ, l < r → ConvexOn ℝ (Icc l r) f) :
    ConvexOn ℝ univ f := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hr : max x y < max x y + 1 := lt_add_one _
  have H := hf (min x y) (max x y + 1) (min_le_max.trans_lt hr)
  exact H.2 ⟨min_le_left _ _, (le_max_left _ _).trans hr.le⟩
    ⟨min_le_right _ _, (le_max_right _ _).trans hr.le⟩ ha hb hab

/-- Meyer–Reisner for compact families of trajectories with convex,
full-dimensional images. The new time origin need not lie in a chosen
test interval, since the published theorem allows arbitrary endpoints. -/
theorem convexOn_positions (hMR : Published.MeyerReisner) (hn : 1 ≤ n)
    (hrebase : ∀ (S : Set (Vec n × ℝ)), S.Countable → ∀ d : Vec n, d ≠ 0 →
      ∃ t : ℝ, Set.InjOn (fun p : Vec n × ℝ => p.1 + (t*p.2) • d) S)
    {U : Set (Vec n × ℝ)} (hU : IsCompact U) {d : Vec n} (hd : d ≠ 0)
    (hc : ∀ t, Convex ℝ (position d t '' U))
    (hi : ∀ t, (interior (position d t '' U)).Nonempty) :
    ConvexOn ℝ univ (fun t => reciprocal (position d t '' U)) := by
  obtain ⟨M, a, e, t₀, hM, ha, he, heq⟩ := represent hrebase hU hd hc
  have h : ConvexOn ℝ univ (fun t => reciprocal (shadow M a e t)) := by
    apply convexOn_of_Icc
    intro l r hlr
    apply hMR hn M a e l r hlr hM ha he
    intro t _
    have ht := hi (t + t₀)
    rw [← heq, add_sub_cancel_right] at ht
    exact ht
  simp_rw [← heq]
  exact h.comp_affineMap (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ t₀)

/-- Add a fixed closed ball to every member, keeping the speed unchanged.
Each new image has interior even if the original image was a singleton. -/
theorem convexOn_thickened (hMR : Published.MeyerReisner) (hn : 1 ≤ n)
    (hrebase : ∀ (S : Set (Vec n × ℝ)), S.Countable → ∀ d : Vec n, d ≠ 0 →
      ∃ t : ℝ, Set.InjOn (fun p : Vec n × ℝ => p.1 + (t*p.2) • d) S)
    {U : Set (Vec n × ℝ)} (hU : IsCompact U) (hne : U.Nonempty)
    {d : Vec n} (hd : d ≠ 0) (hc : ∀ t, Convex ℝ (position d t '' U))
    {ε : ℝ} (hε : 0 < ε) :
    ConvexOn ℝ univ (fun t =>
      reciprocal (position d t '' U + Metric.closedBall (0 : Vec n) ε)) := by
  let B := Metric.closedBall (0 : Vec n) ε
  let V := (fun z : (Vec n × ℝ) × Vec n => (z.1.1 + z.2, z.1.2)) '' (U ×ˢ B)
  have hV : IsCompact V := (hU.prod (isCompact_closedBall _ _)).image (by fun_prop)
  have heq (t : ℝ) : position d t '' V = position d t '' U + B := by
    unfold V
    rw [image_image, ← image2_add, image2_image_left, ← image_prod]
    exact image_congr fun p _ => add_right_comm p.1.1 p.2 ((t * p.1.2) • d)
  have hzero : (0 : Vec n) ∈ interior B :=
    mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ hε)
  change ConvexOn ℝ univ (fun t => reciprocal (position d t '' U + B))
  simp_rw [← heq]
  apply convexOn_positions hMR hn hrebase hV hd
  · intro t
    rw [heq]
    exact (hc t).add (convex_closedBall _ _)
  · intro t
    rw [heq]
    exact ((hne.image _).add ⟨0, hzero⟩).mono subset_interior_add_right

/-- The Hausdorff error bound does not depend on the dimension of the image. -/
theorem hausdorffDist_add_closedBall (K : Set (Vec n)) {ε : ℝ} (hε : 0 ≤ ε) :
    Metric.hausdorffDist (K + Metric.closedBall (0 : Vec n) ε) K ≤ ε := by
  refine Metric.hausdorffDist_le_of_mem_dist hε ?_ ?_
  · intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_add.mp hx
    refine ⟨y, hy, ?_⟩
    simpa only [dist_eq_norm, add_sub_cancel_left, sub_zero] using Metric.mem_closedBall.mp hz
  · intro x hx
    refine ⟨x, ?_, (dist_self x).le.trans hε⟩
    exact Set.mem_add.mpr ⟨x, hx, 0, Metric.mem_closedBall_self hε, add_zero x⟩

/-- Remove the balls by taking the limit in each convexity inequality.
Mathlib's `ConvexBody` uses the Hausdorff metric and allows empty interior. -/
theorem convexOn_of_thickened
    (hcont : Continuous (fun K : ConvexBody (Vec n) => reciprocal (K : Set (Vec n))))
    (D : ℝ → ConvexBody (Vec n))
    (h : ∀ ε : ℝ, 0 < ε → ConvexOn ℝ univ
      (fun t => reciprocal ((D t : Set (Vec n)) + Metric.closedBall (0 : Vec n) ε))) :
    ConvexOn ℝ univ (fun t => reciprocal (D t : Set (Vec n))) := by
  let r (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
  have hr (i : ℕ) : 0 < r i := by
    unfold r
    positivity
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let E (t : ℝ) (i : ℕ) : ConvexBody (Vec n) :=
    ⟨(D t : Set (Vec n)) + Metric.closedBall (0 : Vec n) (r i),
      (D t).convex.add (convex_closedBall _ _), (D t).isCompact.add (isCompact_closedBall _ _),
      (D t).nonempty.add ⟨0, Metric.mem_closedBall_self (hr i).le⟩⟩
  have hlim (t : ℝ) : Tendsto (fun i => reciprocal (E t i : Set (Vec n))) atTop
      (𝓝 (reciprocal (D t : Set (Vec n)))) := by
    have ht : Tendsto (E t) atTop (𝓝 (D t)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr0
        (fun _ => dist_nonneg)
        (fun i => hausdorffDist_add_closedBall (D t : Set (Vec n)) (hr i).le)
    exact (hcont.tendsto (D t)).comp ht
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  exact le_of_tendsto_of_tendsto (hlim (a • x + b • y))
    (((hlim x).const_mul a).add ((hlim y).const_mul b))
    (Eventually.of_forall fun i => (h (r i) (hr i)).2 hx hy ha hb hab)

end Shadow

/-- Meyer–Reisner along an arbitrary rank-one change of a linear image.
We allow collisions, a zero direction, and lower-dimensional images at any
time. The auxiliary inputs are collision-free rebasing of countable systems
and Hausdorff continuity of `reciprocal` on nonempty compact convex sets. -/
theorem convexOn_reciprocal_rankOne (hMR : Published.MeyerReisner) (hn : 1 ≤ n)
    (hrebase : ∀ (S : Set (Vec n × ℝ)), S.Countable → ∀ d : Vec n, d ≠ 0 →
      ∃ t : ℝ, Set.InjOn (fun p : Vec n × ℝ => p.1 + (t*p.2) • d) S)
    (hcont : Continuous (fun K : ConvexBody (Vec n) => reciprocal (K : Set (Vec n))))
    {C : Set (Vec N)} (hC : IsCompact C) (hc : Convex ℝ C) (hne : C.Nonempty)
    (X : Vec N →ₗ[ℝ] Vec n) (b : Vec N →ₗ[ℝ] ℝ) (d : Vec n) :
    ConvexOn ℝ univ (fun t : ℝ => reciprocal ((fun c => X c + (t * b c) • d) '' C)) := by
  by_cases hd : d = 0
  · subst d
    simp only [smul_zero, add_zero]
    exact convexOn_const _ convex_univ
  let U := (X.prod b) '' C
  have hU : IsCompact U := hC.image (X.prod b).continuous_of_finiteDimensional
  have hneU : U.Nonempty := hne.image _
  have him (t : ℝ) :
      Shadow.position d t '' U = (fun c => X c + (t * b c) • d) '' C := by
    unfold U
    rw [image_image]
    rfl
  have hcv (t : ℝ) : Convex ℝ (Shadow.position d t '' U) := by
    rw [him]
    exact hc.linear_image (X + (t • b).smulRight d)
  let D (t : ℝ) : ConvexBody (Vec n) :=
    ⟨Shadow.position d t '' U, hcv t, hU.image (Shadow.continuous_position d t), hneU.image _⟩
  simp_rw [← him]
  exact Shadow.convexOn_of_thickened hcont D
    (fun _ hε => Shadow.convexOn_thickened hMR hn hrebase hU hneU hd hcv hε)

end Zonotope
