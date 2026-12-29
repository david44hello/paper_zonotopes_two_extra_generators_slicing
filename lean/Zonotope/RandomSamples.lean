-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.Paths

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

namespace Random

variable {n N : ℕ} {K L : Set (Vec n)}

theorem samples_integrable (hK : Body K) {F : (Fin N → Vec n) → ℝ} (hf : Continuous F) :
    Integrable F (Samples K N) := by
  let := hK.prob
  let S := Set.univ.pi (fun _ : Fin N => K)
  have hS : IsCompact S := isCompact_univ_pi (fun _ => hK.compact)
  have hae : ∀ᵐ X ∂Samples K N, X ∈ S := by
    simp only [S, Set.mem_pi, mem_univ, true_implies]
    exact eventually_all.mpr fun i => Measure.tendsto_eval_ae_ae.eventually hK.ae
  have : IsProbabilityMeasure (Samples K N) := by unfold Samples; infer_instance
  have h : IntegrableOn F S (Samples K N) := hf.continuousOn.integrableOn_compact hS
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] at h

/-- Change variables simultaneously in all columns, preserving the joint law. -/
theorem integral_columns (hL : Body L) {T : Vec n → Vec n}
    (hT : MeasurePreserving T (uniform K) (uniform L))
    {F : (Fin N → Vec n) → ℝ} (hf : Continuous F) :
    (∫ X, F (T ∘ X) ∂Samples K N) = ∫ X, F X ∂Samples L N := by
  let := hL.prob
  have hp : MeasurePreserving (fun X : Fin N → Vec n => T ∘ X) (Samples K N) (Samples L N) :=
    measurePreserving_pi (fun _ => uniform K) (fun _ => uniform L) (f := fun _ => T)
      (fun _ => hT)
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable]

open Metric

/-- Every neighborhood of a sample of interior columns has positive probability. -/
theorem samples_pos (hK : Body K) {X : Fin N → Vec n} (hX : ∀ i, X i ∈ interior K)
    {S : Set (Fin N → Vec n)} (hs : S ∈ 𝓝 X) : 0 < Samples K N S := by
  let := hK.prob
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hs
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [ball_pi X hr, Samples, Measure.pi_pi]
  apply pos_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have hint : X i ∈ interior (ball (X i) r ∩ K) :=
    mem_interior_iff_mem_nhds.mpr
      (inter_mem (ball_mem_nhds _ hr) (mem_interior_iff_mem_nhds.mp (hX i)))
  rw [uniform, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_ball]
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr hK.compact.measure_lt_top.ne)
    (Measure.measure_pos_of_nonempty_interior volume ⟨_, hint⟩).ne'

/-- A single interior configuration with strict gain gives a strict gain in
expectation if the gain is continuous and everywhere nonnegative. -/
theorem integral_lt (hK : Body K) {F G : (Fin N → Vec n) → ℝ}
    (hf : Continuous F) (hg : Continuous G) (hle : ∀ X, F X ≤ G X)
    {X : Fin N → Vec n} (hX : ∀ i, X i ∈ interior K) (hlt : F X < G X) :
    (∫ Y, F Y ∂Samples K N) < ∫ Y, G Y ∂Samples K N := by
  have hfi := samples_integrable hK hf
  have hgi := samples_integrable hK hg
  rw [← sub_pos, ← integral_sub hgi hfi]
  apply (integral_pos_iff_support_of_nonneg (fun Y => sub_nonneg.mpr (hle Y)) (hgi.sub hfi)).mpr
  apply samples_pos hK hX
  exact mem_of_superset ((isOpen_lt hf hg).mem_nhds hlt) (fun _ h => (sub_pos.mpr h).ne')

end Random

end Zonotope
