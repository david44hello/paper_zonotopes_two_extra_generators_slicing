-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.Cross
public import Zonotope.RandomSamples
public import Zonotope.MinorsMean

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

variable {n N m : ℕ} {K : Set (Vec n)} {ι : Type} [Fintype ι]
  {w : ι → ℝ} {T : ι → Vec n ≃ₜ Vec n}

/-- For each fixed branch the output sample already has the product cube law. -/
theorem Maps.samples_law (h : Maps K w T) (j : ι) (N : ℕ) :
    MeasurePreserving (fun X : Fin N → Vec n => T j ∘ X) (Samples K N) (Samples (cube n) N) := by
  let _ := (cube_body n).prob
  exact measurePreserving_pi (fun _ => uniform K) (fun _ => uniform (cube n))
    (f := fun _ => T j) (fun _ => (h.transport j).law)

namespace Minors

theorem samples_mem (hK : Body K) (N : ℕ) :
    ∀ᵐ X ∂Samples K N, ∀ i, X i ∈ K := by
  let _ := hK.prob
  exact eventually_all.mpr fun i => Measure.tendsto_eval_ae_ae.eventually hK.ae

open ProbabilityTheory in
/-- A subtuple of distinct columns has the corresponding smaller product law. -/
theorem select_samples (hK : Body K) (e : Fin m ↪o Fin N) :
    MeasurePreserving (fun X : Fin N → Vec n => X ∘ e) (Samples K N) (Samples K m) := by
  let _ := hK.prob
  let μ := fun _ : Fin N => uniform K
  have hi : iIndepFun (fun i (X : Fin N → Vec n) => X i) (Measure.pi μ) :=
    iIndepFun_pi (μ := μ) (X := fun _ => id) (fun _ => aemeasurable_id)
  refine ⟨Measurable.of_eval (fun i => measurable_pi_apply (e i)), ?_⟩
  exact ((hi.precomp e.injective).map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (e i)).aemeasurable)).trans
    (congrArg Measure.pi (funext fun i => (measurePreserving_eval μ (e i)).map_eq))

/-- Increasing inclusion of the first n columns. -/
def first (hn : n ≤ N) : Fin n ↪o Fin N :=
  OrderEmbedding.ofStrictMono (Fin.castLE hn) (fun _ _ h => h)

theorem continuous_minors : Continuous (minors : (Fin N → Vec n) → MinorVec n N) := by
  refine continuous_pi fun e => ?_
  unfold minors detCols
  apply Continuous.matrix_det
  exact continuous_matrix fun i j => (continuous_apply i).comp (continuous_apply (e j))

theorem continuous_minor (e : Fin n ↪o Fin N) :
    Continuous (fun X : Fin N → Vec n => minors X e) :=
  (continuous_apply e).comp continuous_minors

theorem continuous_columns (T : Vec n ≃ₜ Vec n) :
    Continuous (fun X : Fin N → Vec n => T ∘ X) :=
  continuous_pi fun i => T.continuous.comp (continuous_apply i)

end Minors

/-- Average over the common branch and over the independent input columns. -/
theorem Maps.integral_samples_mean (h : Maps K w T) (hK : Body K)
    {F : (Fin N → Vec n) → ℝ} (hF : Continuous F) :
    (∫ X, ∑ j, w j * F (T j ∘ X) ∂Samples K N) =
      ∫ Y, F Y ∂Samples (cube n) N := by
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
    have law (j : ι) : (∫ X, F (T j ∘ X) ∂Samples K N) =
        ∫ Y, F Y ∂Samples (cube n) N :=
      Random.integral_columns (cube_body n) (h.transport j).law hF
    simp only [law, ← Finset.sum_mul, h.mass, one_mul]
  · exact fun j _ => (Random.samples_integrable hK
      (hF.comp (Minors.continuous_columns (T j)))).const_mul (w j)

namespace Minors

/-- The square determinant moment for a square sample. -/
theorem det_second_moment (hK : Body K) :
    (∫ X, detCols X ^ 2 ∂Samples K n) = (n.factorial : ℝ) * (cov K).det := by
  let _ := hK.prob
  have hi (i j : Fin n) : Integrable (fun x : Vec n => x i * x j) (uniform K) :=
    hK.integrable ((continuous_apply i).mul (continuous_apply j))
  simpa only [sq, Function.id_comp, Samples, cov] using
    (integral_det_prod (uniform K) id id hi).2

theorem minor_second_moment (hK : Body K) (e : Fin n ↪o Fin N) :
    (∫ X, minors X e ^ 2 ∂Samples K N) = (n.factorial : ℝ) * (cov K).det := by
  have hsel := select_samples hK e
  have hc : Continuous (fun X : Fin n → Vec n => detCols X ^ 2) :=
    (continuous_minor (first (le_refl n))).pow 2
  rw [← det_second_moment hK, ← hsel.map_eq,
    integral_map hsel.measurable.aemeasurable hc.aestronglyMeasurable]
  rfl

/-- In the project's normalization, iso K is 12^n times L_K^(2n). -/
theorem normalized_second_moment (hK : Body K) (e : Fin n ↪o Fin N) :
    (∫ X, (minors X e / volume.real K) ^ 2 ∂Samples K N) =
      (n.factorial : ℝ) / 12 ^ n * iso K := by
  simp_rw [div_pow, integral_div, minor_second_moment hK e, iso]
  have ht : (12 : ℝ) ^ n ≠ 0 := by positivity
  rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ ht]

theorem cube_second_moment (e : Fin n ↪o Fin N) :
    (∫ Y, minors Y e ^ 2 ∂Samples (cube n) N) = (n.factorial : ℝ) / 12 ^ n := by
  simpa only [volume_cube, div_one, iso_cube, mul_one] using
    normalized_second_moment (cube_body n) e

end Minors

end Zonotope
