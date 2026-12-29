-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.CapDefs
public import Zonotope.PolarBody

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

namespace Cap
namespace HalfSlice

open Polar

variable {n m : ℕ} {K : Set (Vec n)} {z : Vec n}

/-- The support function of a translated body need only scale along positive rays. -/
structure Gauge (f : Vec n → ℝ) : Prop where
  cont : Continuous f
  hom : ∀ (t : ℝ), 0 ≤ t → ∀ u, f (t • u) = t * f u
  pos : ∀ u, u ≠ 0 → 0 < f u

theorem support_continuous (hK : IsCompact K) (z : Vec n) : Continuous (support K z) :=
  hK.continuous_sSup (f := fun u x => dotProduct u (x - z))
    (continuous_fst.dotProduct (continuous_snd.sub continuous_const))

theorem le_support (hK : IsCompact K) (z u : Vec n) {x : Vec n} (hx : x ∈ K) :
    dotProduct u (x - z) ≤ support K z u := by
  have hc : Continuous (fun y => dotProduct u (y - z)) :=
    continuous_const.dotProduct (continuous_id.sub continuous_const)
  exact le_csSup (hK.image hc).bddAbove (mem_image_of_mem _ hx)

theorem support_le_iff (hK : IsCompact K) (hne : K.Nonempty) (z u : Vec n) (c : ℝ) :
    support K z u ≤ c ↔ ∀ x ∈ K, dotProduct u (x - z) ≤ c := by
  refine ⟨fun h _ hx => (le_support hK z u hx).trans h, fun h =>
    csSup_le (hne.image _) ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

theorem support_hom (hK : IsCompact K) (hne : K.Nonempty) (z : Vec n)
    (t : ℝ) (ht : 0 ≤ t) (u : Vec n) : support K z (t • u) = t * support K z u := by
  have he (x : Vec n) : dotProduct (t • u) (x - z) = t * dotProduct u (x - z) := by
    rw [smul_dotProduct, smul_eq_mul]
  apply le_antisymm
  · rw [support_le_iff hK hne]
    intro x hx
    rw [he]
    exact mul_le_mul_of_nonneg_left (le_support hK z u hx) ht
  · have hc : Continuous (fun x => dotProduct u (x - z)) :=
      continuous_const.dotProduct (continuous_id.sub continuous_const)
    obtain ⟨x, hx, heq⟩ := hK.exists_sSup_image_eq hne hc.continuousOn
    rw [support, heq, ← he]
    exact le_support hK z (t • u) hx

/-- A point a short distance from the center in direction `u` gives a positive test. -/
theorem support_pos (hK : IsCompact K) (hz : z ∈ interior K) (u : Vec n) (hu : u ≠ 0) :
    0 < support K z u := by
  have ht : Tendsto (fun t : ℝ => t • u + z) (𝓝[>] 0) (𝓝 z) := by
    have hc : Continuous (fun t : ℝ => t • u + z) :=
      (continuous_id.smul continuous_const).add continuous_const
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hi : ∀ᶠ x in 𝓝 z, x ∈ K := mem_interior_iff_mem_nhds.mp hz
  obtain ⟨t, htK, ht0⟩ := ((ht.eventually hi).and self_mem_nhdsWithin).exists
  have hnn : 0 ≤ dotProduct u u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
  refine lt_of_lt_of_le ?_ (le_support hK z u htK)
  rw [add_sub_cancel_right, dotProduct_smul, smul_eq_mul]
  exact mul_pos ht0 (hnn.lt_of_ne (Ne.symm (mt dotProduct_self_eq_zero.mp hu)))

theorem support_gauge (hK : IsCompact K) (hz : z ∈ interior K) :
    Gauge (support K z) :=
  ⟨support_continuous hK z, support_hom hK ⟨z, interior_subset hz⟩ z, support_pos hK hz⟩

theorem polarAt_eq (hK : IsCompact K) (hne : K.Nonempty) (z : Vec n) :
    polarAt K z = P (support K z) := by
  ext u
  exact (support_le_iff hK hne z u 1).symm

variable {f : Vec n → ℝ}

theorem Gauge.comp_equiv (hf : Gauge f) (L : Vec n ≃ₗ[ℝ] Vec n) : Gauge (f ∘ L) where
  cont := hf.cont.comp L.toLinearMap.continuous_of_finiteDimensional
  hom t ht u := by simp only [Function.comp_apply, map_smul, hf.hom t ht]
  pos u hu := hf.pos _ (L.map_ne_zero_iff.mpr hu)

/-- The unit sphere only requires rescaling by a positive real. -/
theorem Gauge.lower (hf : Gauge f) : ∃ c : ℝ, 0 < c ∧ ∀ u, c * ‖u‖ ≤ f u := by
  have hpos : ∀ v ∈ Metric.sphere (0 : Vec n) 1, 0 < f v := by
    intro v hv
    apply hf.pos
    rintro rfl
    simp at hv
  obtain ⟨c, hc, hl⟩ :=
    (isCompact_sphere (0 : Vec n) 1).exists_forall_le' hf.cont.continuousOn hpos
  refine ⟨c, hc, fun u => ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · have h0 : f 0 = 0 := by simpa using hf.hom 0 le_rfl 0
    simp [h0]
  have hn := norm_pos_iff.mpr hu
  have hv : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : Vec n) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hn.ne']
  have h := hl _ hv
  rw [hf.hom _ (by positivity), ← div_eq_inv_mul] at h
  exact (le_div_iff₀ hn).mp h

theorem Gauge.compact (hf : Gauge f) : IsCompact (P f) := by
  obtain ⟨c, hc, hl⟩ := hf.lower
  refine (isCompact_closedBall (0 : Vec n) c⁻¹).of_isClosed_subset
    (isClosed_le hf.cont continuous_const) ?_
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right, ← one_div, le_div_iff₀ hc, mul_comm]
  exact (hl u).trans hu

/-- Growth on the height-one slice gives the majorant for Fubini and the
hypothesis of `polar_reciprocal_le`. -/
theorem slice_growth {f : Vec (m + 1) → ℝ} (hf : Gauge f) :
    Growth (PolarBody.slice f) := by
  obtain ⟨c, hc, hl⟩ := hf.lower
  refine ⟨hf.cont.comp (continuous_joinVec.comp (continuous_const.prodMk continuous_id)),
    c / 2, by positivity, fun u => le_trans ?_ (hl (joinVec 1 u))⟩
  have h₁ : 1 ≤ ‖joinVec 1 u‖ := by
    simpa [joinVec_eq] using norm_le_pi_norm (joinVec 1 u) 0
  have h₂ := norm_le_joinVec 1 u
  calc
    c / 2 * (1 + ‖u‖) = c * ((1 + ‖u‖) / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hc.le

/-- Restrict the radial Jacobian to the nonnegative first coordinate. -/
def ray (m : ℕ) (q : ℝ) : ℝ → ℝ :=
  (Ici 0).indicator (PolarBody.ray m q)

theorem ray_prod_integrable {r : Vec m → ℝ} (hr : Growth r) :
    Integrable (Function.uncurry (fun u t => ray m (r u) t)) (volume.prod volume) := by
  exact (PolarBody.ray_prod_integrable hr).indicator
    (measurable_snd (t := Ici (0 : ℝ)) measurableSet_Ici)

theorem integral_ray (m : ℕ) {q : ℝ} (hq : 0 < q) :
    (∫ t, ray m q t) = 1 / (m + 1 : ℝ) * (q ^ (m + 1))⁻¹ := by
  have hn : 0 ≤ q⁻¹ := (inv_pos.mpr hq).le
  have he : Ici 0 ∩ Icc (-q⁻¹) q⁻¹ = Icc 0 q⁻¹ := by
    ext t
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (neg_nonpos.mpr hn).trans h.1, h.2⟩⟩
  rw [ray, PolarBody.ray, indicator_indicator, he, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hn]
  calc
    _ = ∫ t in (0 : ℝ)..q⁻¹, t ^ m := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hn] at ht
      simp only [abs_of_nonneg ht.1]
    _ = _ := by
      rw [integral_pow, inv_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
      ring

/-- The unit sublevel in the closed upper half-space. -/
def upper (f : Vec (m + 1) → ℝ) : Set (Vec (m + 1)) :=
  P f ∩ {u | 0 ≤ u 0}

theorem upper_compact {f : Vec (m + 1) → ℝ} (hf : Gauge f) : IsCompact (upper f) :=
  hf.compact.inter_right (isClosed_le continuous_const (continuous_apply _))

/-- Dilate the transverse variables at height `t`. At negative heights both
integrands vanish, so no homogeneity for negative scalars is needed. -/
theorem transverse_integral {f : Vec (m + 1) → ℝ} (hf : Gauge f) {t : ℝ} (ht : t ≠ 0) :
    (∫ u : Vec m, (upper f).indicator (1 : Vec (m + 1) → ℝ) (joinVec t u)) =
      ∫ z, ray m (PolarBody.slice f z) t := by
  let F := fun u : Vec m => (upper f).indicator (1 : Vec (m + 1) → ℝ) (joinVec t u)
  have he (z : Vec m) : ray m (PolarBody.slice f z) t = |t| ^ m * F (t • z) := by
    by_cases ht' : 0 ≤ t
    · rw [ray, indicator_of_mem (show t ∈ Ici 0 from ht'),
        PolarBody.ray_eq m ((slice_growth hf).pos z)]
      have h0 : (joinVec t (t • z)) 0 = t := by simp [joinVec_eq]
      simp only [F, indicator, upper, P, mem_inter_iff, mem_ofPred_eq, Pi.one_apply, h0, ht',
        and_true, PolarBody.slice, abs_of_nonneg ht']
      rw [PolarBody.joinVec_smul, hf.hom t ht']
      split <;> simp
    · simp [ray, F, indicator, upper, ht', joinVec_eq]
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_smul, Module.finrank_pi, Fintype.card_fin,
    abs_inv, abs_pow, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero m (abs_ne_zero.mpr ht)),
    one_mul]

theorem split_volume {f : Vec (m + 1) → ℝ} (hf : Gauge f) :
    volume.real (upper f) = ∫ t : ℝ, ∫ u : Vec m,
      (upper f).indicator (1 : Vec (m + 1) → ℝ) (joinVec t u) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have hp : MeasurePreserving e.symm (volume : Measure (ℝ × Vec m)) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  let F := (upper f).indicator (1 : Vec (m + 1) → ℝ)
  have hc := upper_compact hf
  have hi : Integrable (F ∘ e.symm) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, hp.integrable_comp_emb e.symm.measurableEmbedding]
    exact (integrable_indicator_iff hc.measurableSet).mpr
      (integrableOn_const hc.measure_lt_top.ne)
  rw [← integral_indicator_one hc.measurableSet, ← hp.integral_comp' F, Measure.volume_eq_prod]
  exact integral_prod _ hi

/-- Integrating the positive rays in dimension `m + 1` contributes `1 / (m + 1)`. -/
theorem volume_formula {f : Vec (m + 1) → ℝ} (hf : Gauge f) :
    volume.real (upper f) = 1 / (m + 1 : ℝ) * ∫ z, (PolarBody.slice f z ^ (m + 1))⁻¹ := by
  have hg := slice_growth hf
  calc
    _ = ∫ t : ℝ, ∫ z, ray m (PolarBody.slice f z) t := by
      rw [split_volume hf]
      have hn : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
      exact integral_congr_ae (hn.mono fun _ ht => transverse_integral hf ht)
    _ = ∫ z, ∫ t : ℝ, ray m (PolarBody.slice f z) t :=
      (integral_integral_swap (ray_prod_integrable hg)).symm
    _ = _ := by simp_rw [integral_ray m (hg.pos _), integral_const_mul]

/-- The factor depends only on the coordinate map and dimension, so it is
common to all three bodies in the comparison. -/
def factor (A : Vec (m + 1) ≃ₗ[ℝ] Vec (m + 1)) : ℝ :=
  |LinearMap.det A.toLinearMap| * (1 / (m + 1 : ℝ))

theorem factor_pos (A : Vec (m + 1) ≃ₗ[ℝ] Vec (m + 1)) : 0 < factor A := by
  have hdet : LinearMap.det A.toLinearMap ≠ 0 := by
    rw [← A.coe_det]
    exact Units.ne_zero _
  exact mul_pos (abs_pos.mpr hdet) (by positivity)

/-- In coordinates adapted to `d`, the cut by the half-space becomes the
restriction to nonnegative first coordinate. -/
theorem volume_formula_equiv {f : Vec (m + 1) → ℝ} (hf : Gauge f)
    {d : Vec (m + 1)} {A : Vec (m + 1) ≃ₗ[ℝ] Vec (m + 1)}
    (hA : ∀ u, dotProduct (A u) d = u 0) :
    volume.real (P f ∩ {u | 0 ≤ dotProduct u d}) =
      factor A * ∫ z, (f (A (joinVec 1 z)) ^ (m + 1))⁻¹ := by
  have he (u : Vec (m + 1)) :
      A u ∈ P f ∩ {v | 0 ≤ dotProduct v d} ↔ u ∈ upper (f ∘ A) := by
    simp only [upper, P, mem_inter_iff, mem_ofPred_eq, Function.comp_apply, hA]
  have him : P f ∩ {u | 0 ≤ dotProduct u d} = A.toLinearMap '' upper (f ∘ A) := by
    ext x
    constructor
    · intro hx
      exact ⟨A.symm x, (he _).mp (by rwa [A.apply_symm_apply]), A.apply_symm_apply x⟩
    · rintro ⟨u, hu, rfl⟩
      exact (he u).mpr hu
  rw [measureReal_def, him, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def, volume_formula (hf.comp_equiv A),
    factor, mul_assoc]
  rfl

theorem half_formula {K : Set (Vec (m + 1))} {z d : Vec (m + 1)} (hK : IsCompact K)
    (hz : z ∈ interior K) {A : Vec (m + 1) ≃ₗ[ℝ] Vec (m + 1)}
    (hA : ∀ u, dotProduct (A u) d = u 0) :
    half K z d = factor A * ∫ u, (support K z (A (joinVec 1 u)) ^ (m + 1))⁻¹ := by
  rw [half, polarAt_eq hK ⟨z, interior_subset hz⟩]
  exact volume_formula_equiv (support_gauge hK hz) hA

end HalfSlice

open HalfSlice Polar in
/-- The comparison of reciprocal half-volumes holds for any nonzero cutting
direction. In dimension one the slice is zero-dimensional. -/
theorem half_comparison (n : ℕ) : HalfComparison n := by
  intro K L M x y z d a b hK hL hM hx hy hz hd ha hb hab hc
  cases n with
  | zero => exact (hd (Subsingleton.elim _ _)).elim
  | succ m =>
    obtain ⟨A, hA⟩ := PolarBody.exists_equiv hd
    let e := fun u : Vec m => A (joinVec 1 u)
    have he (u : Vec m) : dotProduct (e u) d = 1 := by simp [e, hA, joinVec_eq]
    have hlin (u v : Vec m) : e (a • u + b • v) = a • e u + b • e v :=
      PolarBody.slice_combo A hab u v
    have hg {S : Set (Vec (m + 1))} {w : Vec (m + 1)}
        (hS : Regular S) (hw : w ∈ interior S) : Growth (support S w ∘ e) :=
      slice_growth ((support_gauge hS.1 hw).comp_equiv A)
    have hs (u v : Vec m) :
        (support M z ∘ e) (a • u + b • v) ≤
          a * (support K x ∘ e) u + b * (support L y ∘ e) v := by
      simp only [Function.comp_apply, hlin]
      exact hc _ _ (he u) (he v)
    have hle := polar_reciprocal_le ha hb (hg hK hx) (hg hL hy) (hg hM hz) hs
    rw [half_formula hM.1 hz hA, half_formula hK.1 hx hA, half_formula hL.1 hy hA,
      mul_inv, mul_inv, mul_inv, mul_left_comm a (factor A)⁻¹,
      mul_left_comm b (factor A)⁻¹, ← mul_add]
    exact mul_le_mul_of_nonneg_left hle (inv_pos.mpr (factor_pos A)).le

end Cap
end Zonotope
