-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.MinorsError

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

variable {n N : ℕ} {K : Set (Vec n)} {ι : Type} [Fintype ι]
  {w : ι → ℝ} {T : ι → Vec n ≃ₜ Vec n}

open Minors

variable {Φ : MinorVec n N → ℝ}

/-- Jensen's inequality for (4.2), before choosing any law for X. -/
theorem Maps.minors_jensen (h : Maps K w T) (hΦ : ConvexOn ℝ univ Φ)
    (X : Fin N → Vec n) (hX : ∀ i, X i ∈ K) :
    Φ ((volume.real K)⁻¹ • minors X) ≤ ∑ j, w j * Φ (minors (T j ∘ X)) := by
  rw [← h.minors_mean X hX]
  exact hΦ.map_sum_le (p := fun j => minors (T j ∘ X))
    (fun j _ => (h.pos j).le) h.mass (fun _ _ => mem_univ _)

/-- Conditional Jensen equality for a strictly convex test forces equality
with the mean simultaneously in all minor coordinates on every branch. -/
theorem Maps.minors_jensen_eq_iff (h : Maps K w T) (hΦ : StrictConvexOn ℝ univ Φ)
    (X : Fin N → Vec n) (hX : ∀ i, X i ∈ K) :
    Φ ((volume.real K)⁻¹ • minors X) = ∑ j, w j * Φ (minors (T j ∘ X)) ↔
      ∀ j, minors (T j ∘ X) = (volume.real K)⁻¹ • minors X := by
  rw [← h.minors_mean X hX]
  simpa only [Finset.mem_univ, true_implies, smul_eq_mul] using
    hΦ.map_sum_eq_iff (p := fun j => minors (T j ∘ X))
      (fun j _ => h.pos j) h.mass (fun _ _ => mem_univ _)

/-- A real-valued convex test on the whole minor space is automatically
continuous. The two expectations are finite, by compactness of the samples. -/
private theorem minors_test_continuous (hΦ : ConvexOn ℝ univ Φ) : Continuous Φ :=
  continuousOn_univ.mp (hΦ.continuousOn isOpen_univ)

private theorem Maps.minors_comparison (h : Maps K w T) (hK : Body K)
    (hΦ : ConvexOn ℝ univ Φ) :
    ((∫ X, Φ ((volume.real K)⁻¹ • minors X) ∂Samples K N) ≤
      ∫ Y, Φ (minors Y) ∂Samples (cube n) N) ∧
    ((∫ X, Φ ((volume.real K)⁻¹ • minors X) ∂Samples K N) =
      (∫ Y, Φ (minors Y) ∂Samples (cube n) N) ↔
      ∀ᵐ X ∂Samples K N,
        Φ ((volume.real K)⁻¹ • minors X) = ∑ j, w j * Φ (minors (T j ∘ X))) := by
  have hc := minors_test_continuous hΦ
  have hf : Continuous (fun X => Φ ((volume.real K)⁻¹ • minors X)) :=
    hc.comp ((continuous_const (y := (volume.real K)⁻¹)).smul continuous_minors)
  have hg : Continuous (fun Y => Φ (minors Y)) := hc.comp continuous_minors
  have hi := Random.samples_integrable hK hf
  have hj := Random.samples_integrable hK (continuous_mean hg w T)
  have hle := (samples_mem hK N).mono fun X hX => h.minors_jensen hΦ X hX
  rw [← h.integral_samples_mean hK hg]
  exact ⟨integral_mono_ae hi hj hle, integral_eq_iff_of_ae_le hi hj hle⟩

/-- Convex order for the entire vector of normalized signed maximal minors. -/
theorem Maps.minors_convex_order (h : Maps K w T) (hK : Body K)
    (hΦ : ConvexOn ℝ univ Φ) :
    (∫ X, Φ ((volume.real K)⁻¹ • minors X) ∂Samples K N) ≤
      ∫ Y, Φ (minors Y) ∂Samples (cube n) N :=
  (h.minors_comparison hK hΦ).1

/-- Equality in expectation for a strictly convex test is equivalent to
agreement of all the branch vectors with the normalized input almost surely. -/
theorem Maps.minors_expectation_eq_iff (h : Maps K w T) (hK : Body K)
    (hΦ : StrictConvexOn ℝ univ Φ) :
    (∫ X, Φ ((volume.real K)⁻¹ • minors X) ∂Samples K N) =
      (∫ Y, Φ (minors Y) ∂Samples (cube n) N) ↔
      ∀ᵐ X ∂Samples K N, ∀ j, minors (T j ∘ X) = (volume.real K)⁻¹ • minors X := by
  rw [(h.minors_comparison hK hΦ.convexOn).2]
  constructor
  · intro he
    filter_upwards [samples_mem hK N, he] with X hX hE
    exact (h.minors_jensen_eq_iff hΦ X hX).mp hE
  · intro he
    filter_upwards [samples_mem hK N, he] with X hX hE
    exact (h.minors_jensen_eq_iff hΦ X hX).mpr hE

/-- Strict convex order in Section 4. It is enough to use the error of the
first minor: equality for the test would make that error vanish almost surely. -/
theorem Maps.minors_strict_convex_order (h : Maps K w T) (hK : Body K) (hS : Sharp K)
    (hp : ¬ Parallel K) (hn : n ≤ N) (hΦ : StrictConvexOn ℝ univ Φ) :
    (∫ X, Φ ((volume.real K)⁻¹ • minors X) ∂Samples K N) <
      ∫ Y, Φ (minors Y) ∂Samples (cube n) N := by
  refine lt_of_le_of_ne (h.minors_convex_order hK hΦ.convexOn) ?_
  intro he
  have hae := (h.minors_expectation_eq_iff hK hΦ).mp he
  apply (h.minor_error_pos hK hS hp (first hn)).ne'
  apply integral_eq_zero_of_ae
  filter_upwards [hae] with X hX
  exact Finset.sum_eq_zero fun j _ => by
    simp only [hX j, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, sub_self,
      zero_pow (by decide : 2 ≠ 0), mul_zero]

/-- Equality case of the comparison for a strictly convex test on all minors. -/
theorem Maps.minors_convex_order_eq_iff (h : Maps K w T) (hK : Body K) (hS : Sharp K)
    (hn : n ≤ N) (hΦ : StrictConvexOn ℝ univ Φ) :
    (∫ X, Φ ((volume.real K)⁻¹ • minors X) ∂Samples K N) =
      (∫ Y, Φ (minors Y) ∂Samples (cube n) N) ↔ Parallel K := by
  constructor
  · intro he
    by_contra hp
    exact (h.minors_strict_convex_order hK hS hp hn hΦ).ne he
  · intro hp
    exact (h.minors_expectation_eq_iff hK hΦ).mpr (h.minors_ae_of_parallel hK hp N)

end Zonotope
