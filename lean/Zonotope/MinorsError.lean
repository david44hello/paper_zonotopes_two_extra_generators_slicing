-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.MinorsSamples

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

variable {n N : ℕ} {K : Set (Vec n)} {ι : Type} [Fintype ι]
  {w : ι → ℝ} {T : ι → Vec n ≃ₜ Vec n}

namespace Minors

/-- Finite second moment about a given mean. -/
private theorem mean_sq_sub (hw : ∑ j, w j = 1) {a : ι → ℝ} {b : ℝ}
    (hb : ∑ j, w j * a j = b) :
    ∑ j, w j * (a j - b) ^ 2 = ∑ j, w j * a j ^ 2 - b ^ 2 := by
  have expand (j : ι) : w j * (a j - b) ^ 2 =
      w j * a j ^ 2 - w j * a j * (2 * b) + w j * b ^ 2 := by ring
  simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hb, hw]
  ring

theorem continuous_mean {F : (Fin N → Vec n) → ℝ} (hF : Continuous F)
    (w : ι → ℝ) (T : ι → Vec n ≃ₜ Vec n) :
    Continuous (fun X => ∑ j, w j * F (T j ∘ X)) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (hF.comp (continuous_columns (T j)))

end Minors

open Minors

/-- The conditional mean-square error of any single coordinate of (4.2). -/
theorem Maps.minor_error_pointwise (h : Maps K w T) (X : Fin N → Vec n)
    (hX : ∀ i, X i ∈ K) (e : Fin n ↪o Fin N) :
    ∑ j, w j * (minors (T j ∘ X) e - minors X e / volume.real K) ^ 2 =
      ∑ j, w j * minors (T j ∘ X) e ^ 2 - (minors X e / volume.real K) ^ 2 :=
  Minors.mean_sq_sub h.mass (a := fun j => minors (T j ∘ X) e)
    (h.signed (X ∘ e) (fun i => hX (e i))).symm

/-- First equality of (4.3), for any specified increasing selection of n columns. -/
theorem Maps.minor_error_difference (h : Maps K w T) (hK : Body K) (e : Fin n ↪o Fin N) :
    (∫ X, ∑ j, w j * (minors (T j ∘ X) e - minors X e / volume.real K) ^ 2
      ∂Samples K N) =
    (∫ Y, minors Y e ^ 2 ∂Samples (cube n) N) -
      ∫ X, (minors X e / volume.real K) ^ 2 ∂Samples K N := by
  have hc : Continuous (fun X => minors X e ^ 2) := (continuous_minor e).pow 2
  have hd : Continuous (fun X => (minors X e / volume.real K) ^ 2) :=
    ((continuous_minor e).div_const (volume.real K)).pow 2
  rw [← h.integral_samples_mean hK hc,
    ← integral_sub (Random.samples_integrable hK (continuous_mean hc w T))
      (Random.samples_integrable hK hd)]
  exact integral_congr_ae ((samples_mem hK N).mono fun X hX => h.minor_error_pointwise X hX e)

/-- Equation (4.3) for any minor, with iso K = 12^n L_K^(2n). -/
theorem Maps.minor_error (h : Maps K w T) (hK : Body K) (e : Fin n ↪o Fin N) :
    (∫ X, ∑ j, w j * (minors (T j ∘ X) e - minors X e / volume.real K) ^ 2
      ∂Samples K N) =
    (n.factorial : ℝ) / 12 ^ n * (1 - iso K) := by
  rw [h.minor_error_difference hK e, cube_second_moment, normalized_second_moment hK,
    mul_sub, mul_one]

theorem Maps.minor_error_pos (h : Maps K w T) (hK : Body K) (hS : Sharp K)
    (hp : ¬ Parallel K) (e : Fin n ↪o Fin N) :
    0 < ∫ X, ∑ j, w j * (minors (T j ∘ X) e - minors X e / volume.real K) ^ 2
      ∂Samples K N := by
  rw [h.minor_error hK e]
  exact mul_pos (by positivity) (sub_pos.mpr (lt_of_le_of_ne hS.1 (mt hS.2.mp hp)))

/-- Both equalities in (4.3) with the first n of N independent columns. -/
theorem Maps.first_minor_error (h : Maps K w T) (hK : Body K) (hn : n ≤ N) :
    (∫ X, ∑ j, w j * (detCols ((T j ∘ X) ∘ Fin.castLE hn) -
        detCols (X ∘ Fin.castLE hn) / volume.real K) ^ 2 ∂Samples K N) =
      (∫ Y, detCols (Y ∘ Fin.castLE hn) ^ 2 ∂Samples (cube n) N) -
      (∫ X, (detCols (X ∘ Fin.castLE hn) / volume.real K) ^ 2 ∂Samples K N) ∧
    (∫ Y, detCols (Y ∘ Fin.castLE hn) ^ 2 ∂Samples (cube n) N) -
      (∫ X, (detCols (X ∘ Fin.castLE hn) / volume.real K) ^ 2 ∂Samples K N) =
      (n.factorial : ℝ) / 12 ^ n * (1 - iso K) := by
  have he := h.minor_error_difference hK (first hn)
  exact ⟨he, he.symm.trans (h.minor_error hK (first hn))⟩

theorem Maps.first_minor_error_pos (h : Maps K w T) (hK : Body K) (hS : Sharp K)
    (hp : ¬ Parallel K) (hn : n ≤ N) :
    0 < ∫ X, ∑ j, w j * (detCols ((T j ∘ X) ∘ Fin.castLE hn) -
        detCols (X ∘ Fin.castLE hn) / volume.real K) ^ 2 ∂Samples K N :=
  h.minor_error_pos hK hS hp (first hn)

/-- Square determinant form of (4.3). -/
theorem Maps.det_error (h : Maps K w T) (hK : Body K) :
    (∫ X, ∑ j, w j * (detCols (T j ∘ X) - detCols X / volume.real K) ^ 2
      ∂Samples K n) =
      (∫ Y, detCols Y ^ 2 ∂Samples (cube n) n) -
      (∫ X, (detCols X / volume.real K) ^ 2 ∂Samples K n) ∧
    (∫ Y, detCols Y ^ 2 ∂Samples (cube n) n) -
      (∫ X, (detCols X / volume.real K) ^ 2 ∂Samples K n) =
      (n.factorial : ℝ) / 12 ^ n * (1 - iso K) :=
  h.first_minor_error hK (le_refl n)

theorem Maps.det_error_pos (h : Maps K w T) (hK : Body K) (hS : Sharp K)
    (hp : ¬ Parallel K) :
    0 < ∫ X, ∑ j, w j * (detCols (T j ∘ X) - detCols X / volume.real K) ^ 2
      ∂Samples K n :=
  h.first_minor_error_pos hK hS hp (le_refl n)

/-- On a parallelepiped the error vanishes in each coordinate and on every
branch, since all weights are positive. -/
theorem Maps.minors_ae_of_parallel (h : Maps K w T) (hK : Body K) (hp : Parallel K) (N : ℕ) :
    ∀ᵐ X ∂Samples K N, ∀ j, minors (T j ∘ X) = (volume.real K)⁻¹ • minors X := by
  have fixed (e : Fin n ↪o Fin N) :
      ∀ᵐ X ∂Samples K N, ∀ j, minors (T j ∘ X) e = minors X e / volume.real K := by
    let err (X : Fin N → Vec n) (j : ι) :=
      w j * (minors (T j ∘ X) e - minors X e / volume.real K) ^ 2
    have hnn (X : Fin N → Vec n) (j : ι) (_ : j ∈ Finset.univ) : 0 ≤ err X j :=
      mul_nonneg (h.pos j).le (sq_nonneg _)
    have hc : Continuous (fun X => ∑ j, err X j) := by
      refine continuous_finsetSum _ fun j _ => continuous_const.mul ?_
      exact (((continuous_minor e).comp (continuous_columns (T j))).sub
        ((continuous_minor e).div_const (volume.real K))).pow 2
    have hz : (∫ X, ∑ j, err X j ∂Samples K N) = 0 := by
      simpa only [iso_para hp, sub_self, mul_zero] using h.minor_error hK e
    have hae := (integral_eq_zero_iff_of_nonneg (fun X => Finset.sum_nonneg (hnn X))
      (Random.samples_integrable hK hc)).mp hz
    filter_upwards [hae] with X hX j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (hnn X)).mp hX j (Finset.mem_univ j)
    simpa only [err, mul_eq_zero, (h.pos j).ne', false_or, sq_eq_zero_iff, sub_eq_zero] using hj
  filter_upwards [ae_all_iff.mpr fixed] with X hX j
  ext e
  exact (hX e j).trans (div_eq_inv_mul _ _)

end Zonotope
