-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.CapDefs
public import Zonotope.Reciprocal

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope
namespace Cap

namespace End

variable {n : ℕ} {K : Set (Vec n)} {z d : Vec n} {r : ℝ}

/-- A supporting functional at the endpoint is strictly larger there than at
the interior point of the chord, so it pairs positively with the direction. -/
lemma supporting_direction (hK : Convex ℝ K) (hz : z ∈ interior K) (hr : 0 < r)
    (hboundary : linePoint z d r ∉ interior K) :
    ∃ u : Vec n, 0 < dotProduct u d ∧
      ∀ x ∈ K, dotProduct u (x - linePoint z d r) ≤ 0 := by
  obtain ⟨L, hL, hbound⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point hK hboundary ⟨z, hz⟩
  have hlt : L z < L (linePoint z d r) := by
    have hsub : L '' K ⊆ Iic (L (linePoint z d r)) := image_subset_iff.mpr hbound
    have hi := interior_mono hsub ((L.isOpenMap_of_ne_zero hL).image_interior_subset K
      (mem_image_of_mem L hz))
    rwa [interior_Iic, mem_Iio] at hi
  obtain ⟨u, hu⟩ := (dotProductEquiv ℝ (Fin n)).surjective L.toLinearMap
  have he (x : Vec n) : dotProduct u x = L x := DFunLike.congr_fun hu x
  refine ⟨u, ?_, fun x hx => ?_⟩
  · rw [linePoint, map_add, map_smul, smul_eq_mul, lt_add_iff_pos_right] at hlt
    rw [he]
    exact pos_of_mul_pos_right hlt hr.le
  · rw [he, map_sub, sub_nonpos]
    exact hbound x hx

variable {p u : Vec n} {S : Set (Vec n)}

/-- Every point of `S` is on the forward side and satisfies the polar
inequalities about `p` strictly. -/
def StrictHalf (S K : Set (Vec n)) (p d : Vec n) : Prop :=
  ∀ y ∈ S, 0 < dotProduct y d ∧ ∀ x ∈ K, dotProduct y (x - p) < 1

open Metric

/-- Start with a ball strictly inside the forward half of the polar. -/
lemma small_strictHalf (hc : IsCompact K) (hp : p ∈ K) (hu : 0 < dotProduct u d) :
    ∃ S, IsCompact S ∧ 0 < volume.real S ∧ StrictHalf S K p d := by
  have h0 : ReciprocalAux.StrictPolar {(0 : Vec n)} K := by
    rintro y (rfl : y = 0) x _ z _
    simp
  obtain ⟨U, _, hU, _, hzero, hV, hw⟩ :=
    ReciprocalAux.tube isCompact_singleton hc h0
  have hlim : Tendsto (fun a : ℝ => a • u) (𝓝[>] 0) (𝓝 (0 : Vec n)) := by
    have hcont : Continuous (fun a : ℝ => a • u) := continuous_id.smul continuous_const
    simpa only [zero_smul] using (hcont.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hsmall : ∀ᶠ a : ℝ in 𝓝[>] 0, a • u ∈ U :=
    hlim.eventually (hU.mem_nhds (hzero (mem_singleton _)))
  obtain ⟨a, haU, ha⟩ := (hsmall.and self_mem_nhdsWithin).exists
  have ho : IsOpen {y : Vec n | 0 < dotProduct y d} :=
    isOpen_lt continuous_const (continuous_id.dotProduct continuous_const)
  have hpos : 0 < dotProduct (a • u) d := by
    rw [smul_dotProduct, smul_eq_mul]
    exact mul_pos ha hu
  obtain ⟨ε, hε, hb⟩ := nhds_basis_closedBall.mem_iff.mp
    ((hU.inter ho).mem_nhds (show a • u ∈ _ from ⟨haU, hpos⟩))
  refine ⟨closedBall (a • u) ε, isCompact_closedBall _ _, ?_, ?_⟩
  · exact ENNReal.toReal_pos (measure_closedBall_pos volume _ hε).ne'
      (isCompact_closedBall _ _).measure_lt_top.ne
  · exact fun y hy => ⟨(hb hy).2, fun x hx => hw y (hb hy).1 (x, p) (hV ⟨hx, hp⟩)⟩

/-- Stretch the small ball by adding a multiple of the supporting normal
proportional to the forward projection. This increases the volume by a
prescribed amount while only decreasing the polar pairings at the endpoint. -/
lemma large_strictHalf (hc : IsCompact K) (hp : p ∈ K) (hu : 0 < dotProduct u d)
    (hsupp : ∀ x ∈ K, dotProduct u (x - p) ≤ 0) {M : ℝ} (hM : 0 < M) :
    ∃ S, IsCompact S ∧ M < volume.real S ∧ StrictHalf S K p d := by
  obtain ⟨S, hS, hvol, hs⟩ := small_strictHalf hc hp hu
  have hdu : 0 < dotProduct d u := by rwa [dotProduct_comm]
  let w := ((M / volume.real S) / dotProduct d u) • d
  let A : Mat n := 1 + Matrix.vecMulVec u w
  have hdet : A.det = 1 + M / volume.real S := by
    rw [show A = 1 + Matrix.vecMulVec u w from rfl, Matrix.vecMulVec_eq Unit,
      Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp only [w, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hdu.ne']
  refine ⟨A.mulVecLin '' S, hS.image A.mulVecLin.continuous_of_finiteDimensional, ?_, ?_⟩
  · rw [Measure.real, Measure.addHaar_image_linearMap, Matrix.det_mulVecLin, hdet,
      abs_of_pos (by positivity), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    change M < (1 + M / volume.real S) * volume.real S
    rw [add_mul, one_mul, div_mul_cancel₀ _ hvol.ne']
    exact lt_add_of_pos_left _ hvol
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨hyd, hyK⟩ := hs y hy
    have hwy : 0 < dotProduct w y := by
      dsimp only [w]
      rw [smul_dotProduct, smul_eq_mul, dotProduct_comm d y]
      exact mul_pos (div_pos (div_pos hM hvol) hdu) hyd
    have hmul : (Matrix.vecMulVec u w).mulVec y = (dotProduct w y) • u := by
      rw [Matrix.vecMulVec_mulVec]
      ext i
      exact mul_comm (u i) (dotProduct w y)
    rw [Matrix.mulVecLin_apply, show A = 1 + Matrix.vecMulVec u w from rfl,
      Matrix.add_mulVec, Matrix.one_mulVec, hmul]
    constructor
    · rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
      exact add_pos hyd (mul_pos hwy hu)
    · intro x hx
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hwy.le (hsupp x hx))).trans_lt
        (hyK x hx)

/-- Strict inequalities on the compact product persist uniformly as the
center of the polar varies. -/
lemma StrictHalf.eventually_subset (hs : StrictHalf S K p d) (hS : IsCompact S)
    (hc : IsCompact K) :
    ∀ᶠ q in 𝓝 p, S ⊆ polarAt K q ∩ {y | 0 ≤ dotProduct y d} := by
  have hunif : ∀ᶠ q in 𝓝 p, ∀ a ∈ S ×ˢ K, dotProduct a.1 (a.2 - q) < 1 := by
    apply (hS.prod hc).eventually_forall_of_forall_eventually
    intro a ha
    have hcont : Continuous (fun b : Vec n × Vec n × Vec n =>
        dotProduct b.2.1 (b.2.2 - b.1)) :=
      (continuous_fst.comp continuous_snd).dotProduct
        ((continuous_snd.comp continuous_snd).sub continuous_fst)
    exact (isOpen_lt hcont continuous_const).mem_nhds
      (show (p, a) ∈ _ from (hs a.1 ha.1).2 a.2 ha.2)
  filter_upwards [hunif] with q hq
  exact fun y hy => ⟨fun x hx => (hq (y, x) ⟨hy, hx⟩).le, (hs y hy).1.le⟩

end End

/-- Along an interior chord the forward half-polar volume diverges as its
center tends to the right endpoint from the left. -/
theorem growth_at_end (n : ℕ) : GrowthAtEnd n := by
  intro K z d r hK hz _hd hr hi hp hend
  obtain ⟨u, hu, hsupp⟩ := End.supporting_direction hK.2 hz hr hend
  have hcont : Continuous (linePoint z d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hlim : Tendsto (linePoint z d) (𝓝[<] r) (𝓝 (linePoint z d r)) :=
    hcont.continuousWithinAt.tendsto
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨S, hS, hvol, hs⟩ := End.large_strictHalf hK.1 hp hu hsupp
    (show 0 < max b 1 from lt_max_of_lt_right zero_lt_one)
  filter_upwards [Ioo_mem_nhdsLT hr, hlim.eventually (hs.eventually_subset hS hK.1)] with t ht hsub
  refine (le_max_left b 1).trans (hvol.le.trans (measureReal_mono hsub ?_))
  exact ((polarAt_isBounded (hi t ht)).subset inter_subset_left).measure_lt_top.ne

end Cap
end Zonotope
