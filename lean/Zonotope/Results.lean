-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Proposition
public import Zonotope.JoinedTree
public import Zonotope.Centroids
public import Zonotope.Wasserstein
public import Zonotope.Products
public import Zonotope.ShadowTheorem

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

theorem tree_result : Goals.trees := joined_tree attachment plane_claim compress_claim

theorem covered_reduction {n : ℕ} {K : Set (Vec n)} (h : Covered K) :
    ∃ D, Reduces D K := by
  induction h with
  | original hn h =>
    rcases h with ⟨m,a,hm,ha,rfl⟩|⟨k,J,hv,hc,rfl⟩
    · exact ⟨_,(list_reduction hn hm a ha).1⟩
    · exact (tree_result hn J hv hc).1
  | image A _ ih =>
    obtain ⟨D,hD⟩ := ih
    exact ⟨D,linear_reduction A hD⟩
  | product A _ _ ih il =>
    obtain ⟨D,hD⟩ := ih
    obtain ⟨F,hF⟩ := il
    exact ⟨D+F,product_reduction A hD hF⟩

/-- Theorem 1.1 and Corollary 1.2. In dimension n ≥ 1 take at most n+2
spanning generators. The cube bound is sharp with equality precisely for
parallelepipeds. Every other list admits strict local improvements at fixed
length. One family of maps works for all n-tuples in the zonotope. Identity
covariance gives the determinant, coupling cost and squared Wasserstein bounds. -/
theorem theorem_1_1 {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n+2)
    (a : Fin m → Vec n) (ha : Spanning a) :
    Sharp (zone a) ∧ (¬ Parallel (zone a) → Improves a) ∧
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (T : ι → Vec n ≃ₜ Vec n),
      Fintype.card ι ≤ 4^(n-1) ∧ Maps (zone a) w T ∧
      (cov (zone a) = 1 → CubeCoupling (zone a) T) := by
  obtain ⟨hs,hi,ι,fi,w,T,hc,ht⟩ := main_theorem hn hm a ha
  refine ⟨hs,hi,ι,fi,w,T,hc,ht,fun hcov => ?_⟩
  obtain ⟨j,O,ho,hd,hcost,hb,hw,hw'⟩ := ht.wasserstein_bound (Zono.body ha) hcov
  exact ⟨j,O,ho,hd,hcost,hb,hw,hw',(ht.transport j).rot_cost_mem (Zono.body ha) O,
    orientedCubeLaw_isotropic ho⟩

/-- Corollary 3.2 and Section 4. Use a full-dimensional sum in dimension n ≥ 1
along a finite rooted tree of positive-dimensional spaces. Each new space meets
the preceding span in its parent line. Count child lines. The root allows d+2
directions in dimension d and other vertices allow d+1 outside the parent line.
This gives depth at most 2(n−1). Exempting planar vertices still gives finite
depth. Depth D gives at most 2^D maps. Products add depths. Invertible linear
maps preserve depth bounds. -/
theorem corollary_3_2 : ProductRule ∧ ImageRule ∧
    ∀ {n k : ℕ}, 1 ≤ n → ∀ J : Joined n k, J.valid →
    (∀ i, J.counted i ∨ Module.finrank ℝ (J.space i) = 2) →
    ∃ D, Reduces D J.total ∧ ((∀ i, J.counted i) → D ≤ 2*(n-1)) ∧
      Sharp J.total ∧ HasMaps J.total (2^D) := by
  refine ⟨@product_reduction,@linear_reduction,?_⟩
  intro n k hn J hj hc
  obtain ⟨⟨D,hD⟩,hcount⟩ := tree_result hn J hj hc
  by_cases h : ∀ i, J.counted i
  · exact ⟨_,hcount h,fun _ => le_rfl,reduction_conclusions hn (hcount h)⟩
  exact ⟨D,hD,fun hh => (h hh).elim,reduction_conclusions hn hD⟩

/-- Theorem 5.1. For a covered zonotope in dimension n ≥ 1, take N ≥ n
independent uniform columns and any finite list of compact convex test sets in
N-space of affine dimension at least n. Joint tests on the normalized minors
and both kinds of volume are finite, continuous, convex and nondecreasing in the
volume coordinates. Strictly increasing convex tests of one volume have equality
exactly for parallelepipeds. The proof includes Meyer and Reisner's Theorem 1. -/
theorem theorem_5_1 {n : ℕ} (hn : 1 ≤ n)
    (K : Set (Vec n)) (hK : Covered K) :
    JointComparison K ∧ ScalarComparison K volume.real ∧ ScalarComparison K reciprocal := by
  obtain ⟨_,ht⟩ := covered_reduction hK
  exact random_of_tree meyer_reisner hn ht

/-- Theorem 6.1. For a covered zonotope in dimension n ≥ 1, compare the direct
and polar centroid volumes. The law of the absolute value determines the norm,
subject to the norm laws on continuous functions on every compact origin-symmetric
convex body with interior. Either equality characterizes parallelepipeds under
strict convexity or for the power norms with finite p ≥ 1. The maximum norm
has direct ratio one. -/
theorem theorem_6_1 {n : ℕ} (hn : 1 ≤ n) (K : Set (Vec n)) (hK : Covered K) :
    (∀ E, Admissible E → CentroidComparison K E ∧ (StrictNorm E → CentroidEquality K E)) ∧
    (∀ p : ℝ, 1 ≤ p → CentroidComparison K (powerNorm p) ∧ CentroidEquality K (powerNorm p)) ∧
    (CentroidComparison K maxNorm ∧ ratio maxNorm K = 1) := by
  obtain ⟨_,ht⟩ := covered_reduction hK
  exact centroid_of_tree hn ht

end Zonotope
