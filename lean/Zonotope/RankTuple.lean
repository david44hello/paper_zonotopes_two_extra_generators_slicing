-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

variable {n : ℕ}

/-- Subtracting multiples of a pivot row makes all but that row stationary.
The input columns need not be independent. -/
theorem rank_det_affine (d : Vec n) (b : Fin n → ℝ) (X : Fin n → Vec n) :
    ∃ c : ℝ, ∀ t : ℝ, detCols (fun j => X j + (t*b j) • d) = detCols X + t*c := by
  classical
  by_cases h : d = 0
  · exact ⟨0, fun t => by simp [h]⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  change d i ≠ 0 at hi
  let c : Vec n := fun k => if k = i then 0 else d k / d i
  let M : Mat n := Matrix.of fun k j => X j k - c k * X j i
  have hc : c i = 0 := by simp [c]
  have hM : detCols X = M.det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const c i hc ?_
    intro k j
    simp [M, hc]
  refine ⟨(M.updateRow i (d i • b)).det, fun t => ?_⟩
  rw [hM]
  have eq : detCols (fun j => X j + (t*b j) • d) =
      (M.updateRow i (M i + t • (d i • b))).det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const c i hc ?_
    intro k j
    by_cases hk : k = i
    · subst k
      simp [hc, M]
      ring
    · rw [Matrix.updateRow_ne hk, Matrix.updateRow_self]
      simp only [M, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc]
      simp only [c, ite_eq_right hk]
      field_simp
      ring
  rw [eq, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]

theorem det_shear (d : Vec n) (β : Vec n → ℝ) (X : Fin n → Vec n) :
    ∃ c : ℝ, ∀ t : ℝ, detCols (fun j => shear d β t (X j)) = detCols X + t*c :=
  rank_det_affine d (β ∘ X) X

theorem detCols_linear (A : Vec n →ₗ[ℝ] Vec n) (X : Fin n → Vec n) :
    detCols (fun i => A (X i)) = LinearMap.det A * detCols X := by
  let M : Mat n := Matrix.of fun i j => X j i
  have h : Matrix.of (fun i j => A (X j) i) = LinearMap.toMatrix' A * M := by
    ext i j
    change A (X j) i = (LinearMap.toMatrix' A).mulVec (X j) i
    rw [LinearMap.toMatrix'_mulVec]
  rw [detCols, h, Matrix.det_mul, LinearMap.det_toMatrix']
  rfl

theorem det_shear_linear (f : Vec n →ₗ[ℝ] ℝ) (d : Vec n) (hf : f d = 0) (t : ℝ) :
    LinearMap.det (LinearMap.id + f.smulRight (t • d)) = 1 := by
  let A := LinearMap.id + f.smulRight (t • d)
  have h : LinearMap.toMatrix' A = 1 + Matrix.replicateCol Unit (t • d) *
      Matrix.replicateRow Unit (fun j => f (Pi.single j 1)) := by
    ext i j
    simp [A, LinearMap.toMatrix'_apply, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
      mul_comm, mul_assoc]
  change LinearMap.det A = _
  rw [← LinearMap.det_toMatrix', h, Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hs : ∑ j : Fin n, d j • (Pi.single j (1:ℝ) : Vec n) = d := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hz := congrArg f hs
  simp only [map_sum, map_smul, smul_eq_mul, hf] at hz
  simp [dotProduct, mul_assoc, ← Finset.mul_sum, hz, mul_comm]

end Zonotope
