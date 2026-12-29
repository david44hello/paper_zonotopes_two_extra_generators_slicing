-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.CrossProd
public import Zonotope.Paths
public import Zonotope.Coupling

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

variable {n : ℕ} {K : Set (Vec n)} {ι : Type} [Fintype ι] {w : ι → ℝ}
    {T : ι → Vec n ≃ₜ Vec n}

theorem Body.integrable (h : Body K) {f : Vec n → ℝ} (hf : Continuous f) :
    Integrable f (uniform K) :=
  (hf.continuousOn.integrableOn_compact (μ := volume) h.compact).integrable.smul_measure
    (ENNReal.inv_ne_top.mpr h.mass.ne')

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem compact_cross {F X : Ω → Vec n} (hF : Integrable F μ)
    (hm : AEStronglyMeasurable X μ) (hs : ∀ᵐ x ∂μ, X x ∈ K) (hK : IsCompact K)
    (i j : Fin n) : Integrable (fun x => F x i * X x j) μ := by
  obtain ⟨c,hc⟩ := hK.isBounded.exists_norm_le
  have hf : Integrable (fun x => F x i) μ := hF.eval i
  refine hf.mul_bdd (c := c) ((continuous_apply j).comp_aestronglyMeasurable hm) ?_
  exact hs.mono fun x hx => (norm_le_pi_norm _ _).trans (hc _ hx)

/-- Equation 4.1 for any random point in the body and any integrable vector
on the same probability space. Neither independence of these two nor centering is required. -/
theorem Maps.cross_identity (h : Maps K w T) (hK : IsCompact K)
    {F X : Ω → Vec n} (hF : Integrable F μ) (hm : AEStronglyMeasurable X μ)
    (hs : ∀ᵐ x ∂μ, X x ∈ K) :
    ∑ j, w j * (cross μ F (T j ∘ X)).det = (volume.real K)⁻¹ * (cross μ F X).det := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  have hall : ∀ᵐ z : Fin n → Ω ∂ν, ∀ i, X (z i) ∈ K := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin n => μ) i).quasiMeasurePreserving.ae hs
  have hTX (j : ι) := integral_det_prod μ F (T j ∘ X)
    (compact_cross hF ((T j).continuous.comp_aestronglyMeasurable hm)
      (hs.mono fun x hx => (h.transport j).onto ▸ mem_image_of_mem (T j) hx) (cube_body n).compact)
  have hFX := integral_det_prod μ F X (compact_cross hF hm hs hK)
  have hN : (n.factorial : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hN
  calc
    _ = ∑ j, w j * (∫ z : Fin n → Ω, detCols (F ∘ z) *
          detCols ((T j ∘ X) ∘ z) ∂ν) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [(hTX j).2, mul_left_comm]
    _ = ∫ z : Fin n → Ω, ∑ j, w j *
          (detCols (F ∘ z) * detCols ((T j ∘ X) ∘ z)) ∂ν := by
      rw [integral_finsetSum _ (fun j _ => (hTX j).1.const_mul (w j))]
      simp only [integral_const_mul,ν]
    _ = (volume.real K)⁻¹ * ∫ z : Fin n → Ω, detCols (F ∘ z) * detCols (X ∘ z) ∂ν := by
      rw [← integral_const_mul]
      refine integral_congr_ae (hall.mono fun z hz => ?_)
      dsimp only
      rw [← mul_assoc, mul_comm (volume.real K)⁻¹, mul_assoc,
        ← div_eq_inv_mul, h.signed (X ∘ z) hz, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    _ = _ := by rw [hFX.2, mul_left_comm]

theorem Maps.exists_good (h : Maps K w T) (hK : Body K) (hc : cov K = 1) :
    ∃ j, (volume.real K)⁻¹ ≤ (cross (uniform K) id (T j)).det := by
  let _ := hK.prob
  have hi : Integrable (id : Vec n → Vec n) (uniform K) :=
    (continuous_id.continuousOn.integrableOn_compact (μ := volume) hK.compact).integrable.smul_measure
      (ENNReal.inv_ne_top.mpr hK.mass.ne')
  have eq := h.cross_identity hK.compact hi continuous_id.aestronglyMeasurable hK.ae
  change ∑ j, w j * (cross (uniform K) id (T j)).det =
    (volume.real K)⁻¹ * (cov K).det at eq
  rw [hc, Matrix.det_one, mul_one] at eq
  have ne : (Finset.univ : Finset ι).Nonempty := by
    by_contra hn
    have := h.mass
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty] at this
    exact zero_ne_one this
  by_contra! hh
  have lt : ∑ j, w j * (cross (uniform K) id (T j)).det <
      ∑ j, w j * (volume.real K)⁻¹ :=
    Finset.sum_lt_sum_of_nonempty ne (fun j _ => mul_lt_mul_of_pos_left (hh j) (h.pos j))
  rw [eq,← Finset.sum_mul,h.mass,one_mul] at lt
  exact lt_irrefl _ lt

theorem Maps.transport_bound (h : Maps K w T) (hK : Body K) (hc : cov K = 1) :
    CouplingBound K T := by
  obtain ⟨j,hj⟩ := h.exists_good hK hc
  obtain ⟨O,ho,hd,hcost,hb⟩ :=
    coupling_of_cross_det hK hc (cov_cube n) (T j).continuous (h.transport j).law hj
  refine ⟨j,O,(Matrix.mem_orthogonalGroup_iff' _ _).mp ho,hd,?_,hb⟩
  simpa only [cost,rot,dotProduct,Pi.sub_apply,sq] using hcost

end Zonotope
