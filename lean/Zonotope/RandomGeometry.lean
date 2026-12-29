-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.Basic
public import Zonotope.Reciprocal

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

variable {n N : ℕ}

namespace Random

open Matrix

/-- The transpose acts on the pairing by precomposition. -/
private lemma transpose_dot (A : Vec n ≃ₗ[ℝ] Vec n) (u x : Vec n) :
    dotProduct ((LinearMap.toMatrix' A.toLinearMap).transpose.mulVecLin u) x =
      dotProduct u (A x) := by
  rw [mulVecLin_apply, mulVec_transpose, ← dotProduct_mulVec, LinearMap.toMatrix'_mulVec]
  rfl

/-- The polar map is the inverse transpose, at corresponding centers. -/
lemma polarAt_linear (A : Vec n ≃ₗ[ℝ] Vec n) (D : Set (Vec n)) (z : Vec n) :
    polarAt (A '' D) (A z) =
      (LinearMap.toMatrix' A.symm.toLinearMap).transpose.mulVecLin '' polarAt D z := by
  let B (F : Vec n ≃ₗ[ℝ] Vec n) := (LinearMap.toMatrix' F.toLinearMap).transpose.mulVecLin
  have h (F : Vec n ≃ₗ[ℝ] Vec n) (u x : Vec n) :
      dotProduct (B F u) x = dotProduct u (F x) := transpose_dot F u x
  ext u
  constructor
  · intro hu
    refine ⟨B A u, fun x hx => ?_, ?_⟩
    · rw [h, map_sub]
      exact hu _ (mem_image_of_mem A hx)
    · change B A.symm (B A u) = u
      apply (dotProductEquiv ℝ (Fin n)).injective
      apply LinearMap.ext
      intro x
      change dotProduct (B A.symm (B A u)) x = dotProduct u x
      rw [h, h, A.apply_symm_apply]
  · rintro ⟨v, hv, rfl⟩ _ ⟨x, hx, rfl⟩
    change dotProduct (B A.symm v) (A x - A z) ≤ 1
    rw [h, map_sub, A.symm_apply_apply, A.symm_apply_apply]
    exact hv x hx

lemma volume_polarAt_linear (A : Vec n ≃ₗ[ℝ] Vec n) (D : Set (Vec n)) (z : Vec n) :
    volume.real (polarAt (A '' D) (A z)) =
      |LinearMap.det A.toLinearMap|⁻¹ * volume.real (polarAt D z) := by
  rw [polarAt_linear, Measure.real, Measure.addHaar_image_linearMap, det_mulVecLin,
    det_transpose, LinearMap.det_toMatrix', LinearEquiv.det_coe_symm, abs_inv,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

end Random

/-- Change of variables commutes with the infimum over interior centers,
including the convention for bodies without interior. -/
theorem reciprocal_linear (A : Vec n ≃ₗ[ℝ] Vec n) (D : Set (Vec n)) :
    reciprocal (A '' D) = |LinearMap.det A.toLinearMap| * reciprocal D := by
  have hint : interior (A '' D) = A '' interior D :=
    (A.toContinuousLinearEquiv.toHomeomorph.image_interior D).symm
  have he : (interior (A '' D)).Nonempty ↔ (interior D).Nonempty := by
    rw [hint, image_nonempty]
  by_cases hi : (interior D).Nonempty
  · have hj := he.mpr hi
    let := hi.to_subtype
    let := hj.to_subtype
    have hp := abs_pos.mpr A.isUnit_det'.ne_zero
    have hinf : (⨅ w : interior (A '' D), volume.real (polarAt (A '' D) w.val)) =
        |LinearMap.det A.toLinearMap|⁻¹ * (⨅ z : interior D, volume.real (polarAt D z.val)) := by
      apply le_antisymm
      · rw [le_inv_mul_iff₀ hp]
        refine le_ciInf fun z => (le_inv_mul_iff₀ hp).mp ?_
        rw [← Random.volume_polarAt_linear A D z.val]
        exact ReciprocalAux.inf_le (D := A '' D)
          ⟨A z.val, hint.symm ▸ mem_image_of_mem A z.property⟩
      · refine le_ciInf fun w => ?_
        obtain ⟨z, hz, hw⟩ := hint.subset w.property
        rw [← hw, Random.volume_polarAt_linear]
        exact mul_le_mul_of_nonneg_left (ReciprocalAux.inf_le (D := D) ⟨z, hz⟩)
          (inv_pos.mpr hp).le
    rw [reciprocal, reciprocal, ite_eq_left hj, ite_eq_left hi, hinf, mul_inv, inv_inv]
  · rw [reciprocal_eq_zero_of_empty_interior (mt he.mp hi),
      reciprocal_eq_zero_of_empty_interior hi, mul_zero]

namespace Random

open Metric TopologicalSpace

lemma volume_pos_iff {D : Set (Vec n)} (hc : IsCompact D) (hv : Convex ℝ D) :
    0 < volume.real D ↔ (interior D).Nonempty := by
  constructor
  · intro h
    by_contra hi
    rw [Measure.real, ← measure_interior_of_null_frontier (hv.addHaar_frontier volume),
      not_nonempty_iff_eq_empty.mp hi, measure_empty, ENNReal.toReal_zero] at h
    exact (lt_irrefl _ h)
  · intro hi
    exact ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume hi).ne'
      hc.measure_lt_top.ne

/-- The lower bound follows from persistence of compact subsets of the
interior. The boundary is null even for flat sets. -/
theorem continuous_volume :
    Continuous (fun K : ConvexBody (Vec n) => volume.real (K : Set (Vec n))) := by
  rw [continuous_iff_continuousAt]
  intro D
  have near (δ : ℝ) (hd : 0 < δ) :
      ∀ᶠ E : ConvexBody (Vec n) in 𝓝 D,
        ReciprocalAux.Near (D : Set (Vec n)) (E : Set (Vec n)) δ ∧
          ReciprocalAux.Near (E : Set (Vec n)) (D : Set (Vec n)) δ := by
    filter_upwards [Metric.ball_mem_nhds D hd] with E h
    have hdist : hausdorffDist (E : Set (Vec n)) (D : Set (Vec n)) < δ := h
    have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded E.nonempty D.nonempty
      E.isCompact.isBounded D.isCompact.isBounded
    refine ⟨?_, fun x hx => exists_dist_lt_of_hausdorffDist_lt hx hdist hf⟩
    intro x hx
    obtain ⟨y, hy, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt' hx hdist hf
    exact ⟨y, hy, (dist_comm _ _).trans_lt hxy⟩
  suffices ht : Tendsto (fun E : ConvexBody (Vec n) => volume (E : Set (Vec n))) (𝓝 D)
      (𝓝 (volume (D : Set (Vec n)))) from
    (ENNReal.tendsto_toReal D.isCompact.measure_lt_top.ne).comp ht
  rw [tendsto_order]
  constructor
  · intro r hr
    rw [← measure_interior_of_null_frontier (D.convex.addHaar_frontier volume)] at hr
    obtain ⟨S, hs, hc, hlt⟩ := isOpen_interior.exists_lt_isCompact hr
    obtain ⟨δ, hd, hδ⟩ := subset_of_near_of_subset_interior D.isCompact hc hs
    filter_upwards [near δ hd] with E h
    exact hlt.trans_le (measure_mono (hδ _ E.isCompact.isClosed E.convex h.1))
  · intro r hr
    obtain ⟨U, hu, ho, hlt⟩ := Set.exists_isOpen_lt_of_lt _ _ hr
    obtain ⟨δ, hd, hδ⟩ := D.isCompact.exists_cthickening_subset_open ho hu
    filter_upwards [near δ hd] with E h
    exact (measure_mono (h.2.subset_cthickening.trans hδ)).trans_lt hlt

lemma compact_imageBody {C : Set (Vec N)} (hc : IsCompact C) (X : Fin N → Vec n) :
    IsCompact (imageBody X C) := hc.image (by fun_prop)

lemma convex_imageBody {C : Set (Vec N)} (hv : Convex ℝ C) (X : Fin N → Vec n) :
    Convex ℝ (imageBody X C) :=
  hv.linear_image (Fintype.linearCombination ℝ X)

lemma imageBody_linear (X : Fin N → Vec n) (C : Set (Vec N)) (A : Vec n ≃ₗ[ℝ] Vec n) :
    imageBody (A ∘ X) C = A '' imageBody X C := by
  simp only [imageBody, image_image, map_sum, map_smul, Function.comp_apply]

end Random

open TopologicalSpace in
/-- Continuous in all columns, with no rank condition at the limit. -/
theorem continuous_volume_imageBody {C : Set (Vec N)} (hc : IsCompact C) (hv : Convex ℝ C) :
    Continuous (fun X : Fin N → Vec n => volume.real (imageBody X C)) := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp only [imageBody, image_empty]
    exact continuous_const
  let K : NonemptyCompacts (Vec N) := ⟨⟨C, hc⟩, hne⟩
  let F := fun (X : Fin N → Vec n) (c : Vec N) => ∑ i, c i • X i
  have hf : Continuous F.uncurry := by unfold Function.uncurry F; fun_prop
  let G := fun X => K.map (F X) (by fun_prop)
  have hg : Continuous G := Continuous.nonemptyCompacts_map' (f := fun _ : Fin N → Vec n => K)
    continuous_const hf
  let H : (Fin N → Vec n) → ConvexBody (Vec n) :=
    fun X => ⟨G X, Random.convex_imageBody hv X, (G X).isCompact, (G X).nonempty⟩
  have hh : Continuous H :=
    Metric.continuous_iff'.mpr fun x ε hε => Metric.continuous_iff'.mp hg x ε hε
  exact Random.continuous_volume.comp hh

end Zonotope
