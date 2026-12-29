-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.RandomTree
public import Zonotope.RandomFactors
public import Zonotope.Witness

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

variable {n N D : ℕ} {K : Set (Vec n)}

namespace Random

variable {φ : ℝ → ℝ} {C : Set (Vec N)} {f : Set (Vec n) → ℝ}

/-- Monotonicity and the chord from zero to one give continuity at the
closed endpoint, so the scalar statement needs no continuity assumption. -/
lemma continuous_test (hc : ConvexOn ℝ (Ici 0) φ) (hm : MonotoneOn φ (Ici 0)) :
    ContinuousOn φ (Ici 0) := by
  apply hc.continuousOn_Ici
  have hu : Tendsto (fun x : ℝ => (1-x) * φ 0 + x * φ 1) (𝓝[≥] 0) (𝓝 (φ 0)) := by
    have h : Continuous (fun x : ℝ => (1-x) * φ 0 + x * φ 1) := by fun_prop
    simpa using (h.continuousWithinAt (x := 0) (s := Ici 0)).tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact hm self_mem_Ici hx hx
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0 : ℝ) < 1 from one_pos))] with x hx hx'
    have h := hc.2 (self_mem_Ici) (mem_Ici.mpr zero_le_one) (sub_nonneg.mpr (le_of_lt hx'))
      (mem_Ici.mp hx) (sub_add_cancel 1 x)
    simpa only [smul_eq_mul, mul_zero, mul_one, zero_add] using h

lemma Factor.scalar_test (hf : Factor f) (hC : TestSet n C) (hc : ConvexOn ℝ (Ici 0) φ)
    (hm : MonotoneOn φ (Ici 0)) :
    Test (fun K X => φ (coordinate f C K X)) where
  cont K := (continuous_test hc hm).comp_continuous (hf.coordinate_cont hC K)
    (hf.coordinate_nonneg C K)
  linear hK A _ X := congrArg φ (hf.coordinate_linear hC hK A X)
  step {K d β l r} s {a b} ha hb hab ht X := by
    have hle := hf.coordinate_slide hC s ha hb hab ht X
    exact (hm (hf.coordinate_nonneg C _ X)
      ((hf.coordinate_nonneg C _ X).trans hle) hle).trans
      (hc.2 (hf.coordinate_nonneg C _ _) (hf.coordinate_nonneg C _ _) ha hb hab)

lemma Factor.gain (hf : Factor f) (hn : 1 ≤ n) (hnN : n ≤ N) (hC : TestSet n C)
    (hm : StrictMonoOn φ (Ici 0)) :
    Gain (fun K X => φ (coordinate f C K X)) := by
  intro K d β l r s
  obtain ⟨X, hX, hzero, hpos⟩ := strictness_witness hn hnN s.base s.speed hC
  have hz : f (imageBody X C) = 0 := by
    apply le_antisymm _ (hf.nonneg _)
    apply le_of_not_gt
    rw [hf.pos (compact_imageBody hC.1 X) (convex_imageBody hC.2.1 X), hzero]
    exact Set.not_nonempty_empty
  have step (t : ℝ) (ht : t ≠ 0) :
      φ (coordinate f C K X) <
        φ (coordinate f C (shear d β t '' K) (shear d β t ∘ X)) := by
    apply hm (hf.coordinate_nonneg C _ _) (hf.coordinate_nonneg C _ _)
    rw [coordinate, coordinate, hz, zero_div, s.speed.volume_real]
    exact div_pos ((hf.pos (compact_imageBody hC.1 _) (convex_imageBody hC.2.1 _)).mpr
      (hpos t ht)) s.base.pos
  exact ⟨X, hX, step l s.left.ne, step r s.right.ne'⟩

lemma Factor.scalar_upper (hf : Factor f) (hn : 1 ≤ n) (h : Reduces D K) (hC : TestSet n C)
    (hc : ConvexOn ℝ (Ici 0) φ) (hm : MonotoneOn φ (Ici 0)) :
    (∫ X, φ (f (imageBody X C) / volume.real K) ∂Samples K N) ≤
      ∫ X, φ (f (imageBody X C)) ∂Samples (cube n) N := by
  simpa only [expectation, coordinate, volume_cube, div_one] using
    (hf.scalar_test hC hc hm).upper hn h

lemma Factor.scalar (hf : Factor f) (hn : 1 ≤ n) (h : Reduces D K) :
    ScalarComparison K f := by
  intro N hnN C hC φ hc hm
  simpa only [expectation, coordinate, volume_cube, div_one] using
    (hf.scalar_test hC hc hm.monotoneOn).rigid hn h (hf.gain hn hnN hC hm)

end Random

/-- Direct volume comparison for every increasing convex test. This uses
only the finite tree and does not assume Meyer–Reisner. -/
theorem volume_upper_of_tree (hn : 1 ≤ n) (h : Reduces D K) {C : Set (Vec N)}
    (hC : TestSet n C) {φ : ℝ → ℝ} (hc : ConvexOn ℝ (Ici 0) φ) (hm : MonotoneOn φ (Ici 0)) :
    (∫ X, φ (volume.real (imageBody X C) / volume.real K) ∂Samples K N) ≤
      ∫ X, φ (volume.real (imageBody X C)) ∂Samples (cube n) N :=
  Random.volume_factor.scalar_upper hn h hC hc hm

/-- Equality characterization for direct volume, independently of Meyer–Reisner. -/
theorem volume_rigidity_of_tree (hn : 1 ≤ n) (h : Reduces D K) :
    ScalarComparison K volume.real :=
  Random.volume_factor.scalar hn h

/-- Reciprocal polar volume comparison for increasing convex tests. -/
theorem reciprocal_upper_of_tree (hMR : Published.MeyerReisner) (hn : 1 ≤ n)
    (h : Reduces D K) {C : Set (Vec N)} (hC : TestSet n C) {φ : ℝ → ℝ}
    (hc : ConvexOn ℝ (Ici 0) φ) (hm : MonotoneOn φ (Ici 0)) :
    (∫ X, φ (reciprocal (imageBody X C) / volume.real K) ∂Samples K N) ≤
      ∫ X, φ (reciprocal (imageBody X C)) ∂Samples (cube n) N :=
  (Random.reciprocal_factor hMR hn).scalar_upper hn h hC hc hm

end Zonotope
