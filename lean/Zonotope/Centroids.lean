-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.CentroidTree
public import Zonotope.Petty
public import Zonotope.Targets

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

variable {n D : ℕ} {K : Set (Vec n)}

theorem test_cube (n : ℕ) : TestSet n (cube n) := by
  have h := cube_body n
  have ha := h.convex.interior_nonempty_iff_affineSpan_eq_top.mp ⟨_,h.full⟩
  refine ⟨h.compact,h.convex,?_⟩
  rw [AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ (Vec n) (Vec n) ha]
  simp [Vec]

theorem cube_sample_volume (X : Fin n → Vec n) :
    volume.real (imageBody X (cube n)) = |detCols X| := by
  have he : imageBody X (cube n) = (Zono.matrix X).mulVecLin '' cube n := by
    simp only [imageBody, Matrix.coe_mulVecLin, funext (Zono.mulVec X)]
  rw [he,Measure.real,Measure.addHaar_image_linearMap,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _),← Measure.real,volume_cube,mul_one,
    ← LinearMap.det_toMatrix',Matrix.toMatrix'_mulVecLin]
  rfl

/-- The sharp direct L¹ statement follows from the determinant moment and
the single direct-volume comparison with the unit cube as coefficient set. -/
theorem one_centroid_equality (hn : 1 ≤ n) (h : Reduces D K) :
    ratio (powerNorm 1) K = ratio (powerNorm 1) (cube n) ↔ Parallel K := by
  have he := volume_rigidity_of_tree hn h le_rfl (cube n) (test_cube n) id
    (convexOn_id (convex_Ici _)) (strictMono_id.strictMonoOn _)
  simp only [id_eq,cube_sample_volume,integral_div] at he
  have hc : 2 ^ n / (n.factorial : ℝ) ≠ 0 := by positivity
  rw [ratio,ratio,petty h.body,petty (cube_body n),volume_cube,div_one,mul_div_assoc,
    mul_right_inj' hc]
  exact he

theorem centroid_of_tree (hn : 1 ≤ n) (h : Reduces D K) :
    (∀ E, Admissible E → CentroidComparison K E ∧ (StrictNorm E → CentroidEquality K E)) ∧
    (∀ p : ℝ, 1 ≤ p → CentroidComparison K (powerNorm p) ∧ CentroidEquality K (powerNorm p)) ∧
    (CentroidComparison K maxNorm ∧ ratio maxNorm K = 1) := by
  refine ⟨fun _ => general_centroid_of_tree h,?_,maximum_centroid_of_tree h⟩
  intro p hp
  obtain ⟨hle,he⟩ := general_centroid_of_tree h (admissible_power hp)
  refine ⟨hle,?_⟩
  rcases eq_or_lt_of_le hp with rfl|hlt
  · exact ⟨one_centroid_equality hn h,(Centroid.dual_compare h (admissible_power le_rfl)).2
      (Or.inr rfl)⟩
  exact he (strict_power hlt)

end Zonotope
