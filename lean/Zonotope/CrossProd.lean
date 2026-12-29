-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Basic

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

namespace DetMoment

open MeasureTheory Equiv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "ε " σ:arg => ((Equiv.Perm.sign σ : ℤ) : ℝ)

/-- The Leibniz expansion with the row index fixed in each factor. -/
theorem det_by_rows (A : Matrix ι ι ℝ) :
    A.det = ∑ σ : Perm ι, ε σ * ∏ i, A i (σ i) := by
  simpa only [Matrix.det_transpose, Matrix.transpose_apply] using
    Matrix.det_apply' (Matrix.transpose A)

/-- For fixed `σ`, reindex the determinant expansion by `τ * σ⁻¹`.
The change of variable in the product is `i ↦ σ i`. -/
theorem signed_sum_fixed (M : Matrix ι ι ℝ) (σ : Perm ι) :
    (∑ τ : Perm ι, (ε σ * ε τ) * ∏ i, M (σ i) (τ i)) =
      M.det := by
  rw [det_by_rows M]
  refine Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ fun τ => ?_
  have hs : ε σ * ε τ = ε (τ * σ⁻¹) := by
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv,
      Units.val_mul, Int.cast_mul, mul_comm]
  have hp : (∏ i, M (σ i) (τ i)) =
      ∏ i, M i ((τ * σ⁻¹) i) := by
    refine Fintype.prod_equiv σ _ _ fun i => ?_
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply]
  simp only [Equiv.coe_mulRight, hs, hp]

/-- The deterministic combinatorial identity. Each outer permutation
contributes one copy of the determinant. -/
theorem signed_double_sum (M : Matrix ι ι ℝ) :
    (∑ σ : Perm ι, ∑ τ : Perm ι,
      (ε σ * ε τ) * ∏ i, M (σ i) (τ i)) =
        ((Fintype.card ι).factorial : ℝ) * M.det := by
  calc
    _ = ∑ _σ : Perm ι, M.det :=
      Finset.sum_congr rfl fun σ _ => signed_sum_fixed M σ
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        nsmul_eq_mul]

variable {Ω : Type*} [MeasurableSpace Ω]


/-- Integrate a pair of determinants, allowing different observations of the same sample. -/
theorem integral_det_prod_general
    (μ : Measure Ω) [SigmaFinite μ]
    (x y : ι → Ω → ℝ)
    (hx : ∀ i j, Integrable (fun a => x i a * y j a) μ) :
    Integrable (fun ω : ι → Ω =>
      (Matrix.of fun i j => x j (ω i)).det * (Matrix.of fun i j => y j (ω i)).det)
      (Measure.pi (fun _ : ι => μ)) ∧
    (∫ ω : ι → Ω,
      (Matrix.of fun i j => x j (ω i)).det * (Matrix.of fun i j => y j (ω i)).det
        ∂(Measure.pi (fun _ : ι => μ))) =
      ((Fintype.card ι).factorial : ℝ) *
        (Matrix.of fun i j => ∫ a, x i a * y j a ∂μ).det := by
  let ν : Measure (ι → Ω) := Measure.pi (fun _ : ι => μ)
  let M : Matrix ι ι ℝ :=
    Matrix.of fun i j => ∫ a, x i a * y j a ∂μ
  let f (σ τ : Perm ι) (i : ι) (a : Ω) : ℝ :=
    x (σ i) a * y (τ i) a
  let g (σ τ : Perm ι) (ω : ι → Ω) : ℝ :=
    (ε σ * ε τ) * ∏ i, f σ τ i (ω i)

  have hg (σ τ : Perm ι) : Integrable (g σ τ) ν := by
    exact (Integrable.fintype_prod
      (μ := fun _ : ι => μ) (f := f σ τ)
      (fun i => hx (σ i) (τ i))).const_mul (ε σ * ε τ)

  have hsum (σ : Perm ι) :
      Integrable (fun ω => ∑ τ : Perm ι, g σ τ ω) ν := by
    exact integrable_finsetSum Finset.univ (f := g σ)
      (fun τ _ => hg σ τ)

  have hprod (σ τ : Perm ι) :
      (∫ ω, g σ τ ω ∂ν) =
        (ε σ * ε τ) * ∏ i, M (σ i) (τ i) := by
    dsimp only [g]
    rw [integral_const_mul]
    refine congrArg (fun z : ℝ => (ε σ * ε τ) * z) ?_
    exact integral_fintype_prod_eq_prod
      (E := fun _ : ι => Ω) (μ := fun _ : ι => μ) (f σ τ)

  have expand (ω : ι → Ω) :
      (Matrix.of fun i j => x j (ω i)).det * (Matrix.of fun i j => y j (ω i)).det =
      ∑ σ : Perm ι, ∑ τ : Perm ι, g σ τ ω := by
      rw [det_by_rows, det_by_rows, Fintype.sum_mul_sum]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
      simp only [g, f, Matrix.of_apply, Finset.prod_mul_distrib]
      exact mul_mul_mul_comm _ _ _ _
  simp_rw [expand]
  refine ⟨integrable_finsetSum Finset.univ (fun σ _ => hsum σ), ?_⟩
  calc
    _ = ∑ σ : Perm ι, ∫ ω, ∑ τ : Perm ι, g σ τ ω ∂ν :=
      integral_finsetSum Finset.univ
        (f := fun σ ω => ∑ τ : Perm ι, g σ τ ω)
        (fun σ _ => hsum σ)
    _ = ∑ σ : Perm ι, ∑ τ : Perm ι,
          (ε σ * ε τ) * ∏ i, M (σ i) (τ i) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [integral_finsetSum Finset.univ (f := g σ)
        (fun τ _ => hg σ τ)]
      exact Finset.sum_congr rfl fun τ _ => hprod σ τ
    _ = ((Fintype.card ι).factorial : ℝ) * M.det :=
      signed_double_sum M


end DetMoment
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem integral_det_prod (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F X : Ω → Vec n) (hint : ∀ i j, Integrable (fun z => F z i * X z j) μ) :
    Integrable (fun z : Fin n → Ω => detCols (F ∘ z) * detCols (X ∘ z))
      (Measure.pi (fun _ => μ)) ∧
    (∫ z : Fin n → Ω, detCols (F ∘ z) * detCols (X ∘ z) ∂Measure.pi (fun _ => μ)) =
      (Nat.factorial n : ℝ) * (cross μ F X).det := by
  have h (G : Ω → Vec n) (z : Fin n → Ω) :
      detCols (G ∘ z) = (Matrix.of fun i j => G (z i) j).det := by
    rw [← Matrix.det_transpose]
    rfl
  simp_rw [h]
  simpa only [Fintype.card_fin, cross] using
    DetMoment.integral_det_prod_general μ (fun i x => F x i) (fun j x => X x j) hint

end Zonotope
