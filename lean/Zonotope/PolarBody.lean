-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.Polar

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

variable {n m : ℕ}

/-- Unit sublevel set. -/
def P (f : Vec n → ℝ) : Set (Vec n) := {u | f u ≤ 1}

/-- Assumptions for the polar volume formula. -/
structure PolarFunction (f : Vec n → ℝ) : Prop where
  cont : Continuous f
  hom : ∀ (a : ℝ) (x : Vec n), f (a • x) = |a| * f x
  pos : ∀ x, x ≠ 0 → 0 < f x

theorem PolarFunction.comp_equiv {f : Vec n → ℝ} (hf : PolarFunction f)
    (L : Vec n ≃ₗ[ℝ] Vec n) : PolarFunction (f ∘ L) where
  cont := hf.cont.comp (L.toLinearMap.continuous_of_finiteDimensional)
  hom a x := by simp only [Function.comp_apply, map_smul, hf.hom]
  pos x hx := hf.pos _ (L.map_ne_zero_iff.mpr hx)

theorem PolarFunction.lower {f : Vec n → ℝ} (hf : PolarFunction f) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ f x := by
  have hpos : ∀ y ∈ Metric.sphere (0 : Vec n) 1, 0 < f y := by
    intro y hy
    apply hf.pos
    rintro rfl
    simp at hy
  obtain ⟨c, hc, hl⟩ :=
    (isCompact_sphere (0 : Vec n) 1).exists_forall_le' hf.cont.continuousOn hpos
  refine ⟨c, hc, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · have h := hf.hom 0 0
    simp at h
    simp [h]
  have hn := norm_pos_iff.mpr hx
  have hy : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Vec n) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hn.ne']
  have h := hl _ hy
  rw [hf.hom, abs_of_pos (by positivity), ← div_eq_inv_mul] at h
  exact (le_div_iff₀ hn).mp h

theorem PolarFunction.compact {f : Vec n → ℝ} (hf : PolarFunction f) :
    IsCompact (P f) := by
  obtain ⟨c, hc, hl⟩ := hf.lower
  refine (isCompact_closedBall (0 : Vec n) c⁻¹).of_isClosed_subset
    (isClosed_le hf.cont continuous_const) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, ← one_div, le_div_iff₀ hc, mul_comm]
  exact (hl x).trans hx

theorem PolarFunction.measurableSet {f : Vec n → ℝ} (hf : PolarFunction f) :
    MeasurableSet (P f) := hf.compact.measurableSet

theorem PolarFunction.volume_pos {f : Vec n → ℝ} (hf : PolarFunction f) :
    0 < volume.real (P f) := by
  have h0 : f 0 = 0 := by simpa using hf.hom 0 0
  have ho : IsOpen {u | f u < 1} := isOpen_lt hf.cont continuous_const
  have hp := ho.measure_pos volume ⟨0, show f 0 < 1 by rw [h0]; exact zero_lt_one⟩
  have hsub : {u | f u < 1} ⊆ P f := fun x hu => (show f x < 1 from hu).le
  exact ENNReal.toReal_pos (hp.trans_le (measure_mono hsub)).ne'
    hf.compact.measure_lt_top.ne

namespace PolarBody

open Polar

/-- Evaluate the function on the affine hyperplane with first coordinate one. -/
def slice (f : Vec (m + 1) → ℝ) (z : Vec m) : ℝ := f (joinVec 1 z)

theorem slice_growth {f : Vec (m + 1) → ℝ} (hf : PolarFunction f) :
    Growth (slice f) := by
  obtain ⟨c, hc, hl⟩ := hf.lower
  refine ⟨hf.cont.comp (continuous_joinVec.comp (continuous_const.prodMk continuous_id)),
    c / 2, by positivity, fun z => le_trans ?_ (hl (joinVec 1 z))⟩
  have h₁ : 1 ≤ ‖joinVec 1 z‖ := by
    simpa [joinVec_eq] using norm_le_pi_norm (joinVec 1 z) 0
  have h₂ := norm_le_joinVec 1 z
  calc
    c / 2 * (1 + ‖z‖) = c * ((1 + ‖z‖) / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hc.le

/-- The radial Jacobian on the interval allowed by the unit sublevel set. -/
def ray (m : ℕ) (q : ℝ) : ℝ → ℝ :=
  (Icc (-q⁻¹) q⁻¹).indicator (fun t => |t| ^ m)

theorem ray_eq (m : ℕ) {q : ℝ} (hq : 0 < q) (t : ℝ) :
    ray m q t = if |t| * q ≤ 1 then |t| ^ m else 0 := by
  simp only [ray, indicator, mem_Icc, ← abs_le]
  simp only [← one_div q, le_div_iff₀ hq]

theorem ray_integrable (m : ℕ) (q : ℝ) : Integrable (ray m q) :=
  (integrable_indicator_iff measurableSet_Icc).mpr
    (continuous_id.abs.pow m).integrableOn_Icc

theorem integral_ray (m : ℕ) {q : ℝ} (hq : 0 < q) :
    (∫ t, ray m q t) = 2 / (m + 1 : ℝ) * (q ^ (m + 1))⁻¹ := by
  have hc : Continuous (fun t : ℝ => |t| ^ m) := continuous_id.abs.pow m
  have hn : 0 ≤ q⁻¹ := (inv_pos.mpr hq).le
  have hpos : (∫ t in (0 : ℝ)..q⁻¹, |t| ^ m) = (q ^ (m + 1))⁻¹ / (m + 1 : ℝ) := by
    calc
      _ = ∫ t in (0 : ℝ)..q⁻¹, t ^ m := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hn] at ht
        simp only [abs_of_nonneg ht.1]
      _ = _ := by rw [integral_pow, inv_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
  have hneg : (∫ t in -q⁻¹..(0 : ℝ), |t| ^ m) = ∫ t in (0 : ℝ)..q⁻¹, |t| ^ m := by
    simpa only [abs_neg, neg_zero] using
      (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := q⁻¹)
        (fun t : ℝ => |t| ^ m)).symm
  unfold ray
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self hn),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-q⁻¹) 0) (hc.intervalIntegrable 0 q⁻¹), hneg, hpos]
  ring

/-- Fubini applies to the radial integral because its marginal is the
integrable reciprocal power from the analytic inequality. -/
theorem ray_prod_integrable {r : Vec m → ℝ} (hr : Growth r) :
    Integrable (Function.uncurry (fun z t => ray m (r z) t)) (volume.prod volume) := by
  let F := Function.uncurry (fun z t => ray m (r z) t)
  have hm : Measurable F := by
    have hset : MeasurableSet {p : Vec m × ℝ | |p.2| * r p.1 ≤ 1} :=
      (isClosed_le (continuous_snd.abs.mul (hr.cont.comp continuous_fst))
        continuous_const).measurableSet
    simp only [F, ray_eq m (hr.pos _)]
    exact Measurable.ite hset (measurable_snd.abs.pow_const _) measurable_const
  have he (z : Vec m) : (∫ t, ‖F (z, t)‖) = 2 / (m + 1 : ℝ) * (r z ^ (m + 1))⁻¹ := by
    rw [← integral_ray m (hr.pos z)]
    refine integral_congr_ae (ae_of_all _ fun t => Real.norm_of_nonneg ?_)
    change 0 ≤ ray m (r z) t
    rw [ray_eq m (hr.pos z)]
    split <;> positivity
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨ae_of_all _ (fun z => ray_integrable m (r z)), ?_⟩
  exact ((hr.profile (Nat.lt_succ_self m)).integ.const_mul (2 / (m + 1 : ℝ))).congr
    (ae_of_all _ fun z => (he z).symm)

theorem joinVec_smul (t : ℝ) (z : Vec m) : joinVec t (t • z) = t • joinVec 1 z := by
  ext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [joinVec_eq]

/-- The change of variables in the transverse coordinates is dilation by `t`. -/
theorem transverse_integral {f : Vec (m + 1) → ℝ} (hf : PolarFunction f) {t : ℝ}
    (ht : t ≠ 0) :
    (∫ u : Vec m, (P f).indicator (1 : Vec (m + 1) → ℝ) (joinVec t u)) =
      ∫ z, ray m (slice f z) t := by
  let F := fun u : Vec m => (P f).indicator (1 : Vec (m + 1) → ℝ) (joinVec t u)
  have he (z : Vec m) : ray m (slice f z) t = |t| ^ m * F (t • z) := by
    rw [ray_eq m ((slice_growth hf).pos z)]
    simp only [F, indicator, P, mem_ofPred_eq, joinVec_smul, hf.hom, Pi.one_apply, slice]
    by_cases h : |t| * f (joinVec 1 z) ≤ 1 <;> simp [h]
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_smul, Module.finrank_pi, Fintype.card_fin,
    abs_inv, abs_pow, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero m (abs_ne_zero.mpr ht)),
    one_mul]

theorem split_volume {f : Vec (m + 1) → ℝ} (hf : PolarFunction f) :
    volume.real (P f) = ∫ t : ℝ, ∫ u : Vec m,
      (P f).indicator (1 : Vec (m + 1) → ℝ) (joinVec t u) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have hp : MeasurePreserving e.symm (volume : Measure (ℝ × Vec m)) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  let F := (P f).indicator (1 : Vec (m + 1) → ℝ)
  have hi : Integrable (F ∘ e.symm) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, hp.integrable_comp_emb e.symm.measurableEmbedding]
    exact (integrable_indicator_iff hf.measurableSet).mpr
      (integrableOn_const hf.compact.measure_lt_top.ne)
  rw [← integral_indicator_one hf.measurableSet, ← hp.integral_comp' F,
    Measure.volume_eq_prod]
  exact integral_prod _ hi

/-- Volume in coordinates `(t, t • z)`, integrating over both signs of `t`. -/
theorem volume_formula {f : Vec (m + 1) → ℝ} (hf : PolarFunction f) :
    volume.real (P f) = 2 / (m + 1 : ℝ) * ∫ z, (slice f z ^ (m + 1))⁻¹ := by
  have hg := slice_growth hf
  calc
    _ = ∫ t : ℝ, ∫ z, ray m (slice f z) t := by
      rw [split_volume hf]
      have hn : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
      exact integral_congr_ae (hn.mono fun _ ht => transverse_integral hf ht)
    _ = ∫ z, ∫ t : ℝ, ray m (slice f z) t :=
      (integral_integral_swap (ray_prod_integrable hg)).symm
    _ = _ := by simp_rw [integral_ray m (hg.pos _), integral_const_mul]

/-- Coordinates adapted to a given nonzero linear form. The rank-one
correction takes place along a vector transverse to both hyperplanes. -/
theorem exists_equiv {d : Vec (m + 1)} (hd : d ≠ 0) :
    ∃ L : Vec (m + 1) ≃ₗ[ℝ] Vec (m + 1), ∀ x, dotProduct (L x) d = x 0 := by
  have hw : ∃ w : Vec (m + 1), w 0 = 1 ∧ dotProduct w d ≠ 0 := by
    by_cases h : d 0 = 0
    · refine ⟨Pi.single 0 1 + d, by simp [h], ?_⟩
      rw [add_dotProduct, single_dotProduct, h, mul_zero, zero_add]
      exact mt dotProduct_self_eq_zero.mp hd
    · exact ⟨Pi.single 0 1, by simp, by simpa only [single_dotProduct, one_mul] using h⟩
  obtain ⟨w, hw₀, hwd⟩ := hw
  let q : Vec (m + 1) →ₗ[ℝ] ℝ :=
    { toFun := fun x => (x 0 - dotProduct x d) / dotProduct w d
      map_add' := by
        intro x y
        simp only [Pi.add_apply, add_dotProduct]
        ring
      map_smul' := by
        intro c x
        simp only [Pi.smul_apply, smul_dotProduct, smul_eq_mul, RingHom.id_apply]
        ring }
  let A : Vec (m + 1) →ₗ[ℝ] Vec (m + 1) := LinearMap.id + q.smulRight w
  have hA (x : Vec (m + 1)) : dotProduct (A x) d = x 0 := by
    change dotProduct (x + ((x 0 - dotProduct x d) / dotProduct w d) • w) d = _
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hwd]
    ring
  have hi : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).mpr fun x hx => ?_
    have hx₀ : x 0 = 0 := by rw [← hA x, hx, zero_dotProduct]
    change x + q x • w = 0 at hx
    have hq : q x = 0 := by simpa [hx₀, hw₀] using congrFun hx 0
    simpa only [hq, zero_smul, add_zero] using hx
  exact ⟨LinearEquiv.ofInjectiveEndo A hi, hA⟩

/-- The constant Jacobian for a linear coordinate system followed by the
radial integration in `volume_formula`. -/
def factor (L : Vec (m + 1) ≃ₗ[ℝ] Vec (m + 1)) : ℝ :=
  |LinearMap.det L.toLinearMap| * (2 / (m + 1 : ℝ))

theorem factor_pos (L : Vec (m + 1) ≃ₗ[ℝ] Vec (m + 1)) : 0 < factor L := by
  have hdet : LinearMap.det L.toLinearMap ≠ 0 := by
    rw [← L.coe_det]
    exact Units.ne_zero _
  exact mul_pos (abs_pos.mpr hdet) (by positivity)

theorem volume_formula_equiv {f : Vec (m + 1) → ℝ} (hf : PolarFunction f)
    (L : Vec (m + 1) ≃ₗ[ℝ] Vec (m + 1)) :
    volume.real (P f) = factor L * ∫ z, (f (L (joinVec 1 z)) ^ (m + 1))⁻¹ := by
  have him : P f = L.toLinearMap '' P (f ∘ L) := by
    ext x
    constructor
    · intro hx
      exact ⟨L.symm x, show f (L (L.symm x)) ≤ 1 by rwa [L.apply_symm_apply],
        L.apply_symm_apply x⟩
    · rintro ⟨u, hu, rfl⟩
      exact hu
  rw [measureReal_def, him, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def, volume_formula (hf.comp_equiv L),
    factor, mul_assoc]
  rfl

/-- The adapted coordinates parametrize the entire affine hyperplane. -/
theorem slice_surj {d : Vec (m + 1)} {L : Vec (m + 1) ≃ₗ[ℝ] Vec (m + 1)}
    (hL : ∀ x, dotProduct (L x) d = x 0) {u : Vec (m + 1)}
    (hu : dotProduct u d = 1) : ∃ z : Vec m, L (joinVec 1 z) = u := by
  obtain ⟨x, z, hx⟩ := joinVec_exists (L.symm u)
  have he : L (joinVec x z) = u := by rw [hx, L.apply_symm_apply]
  have h1 : x = 1 := by
    have h := hL (joinVec x z)
    rw [he, hu, joinVec_eq, Fin.cons_zero] at h
    exact h.symm
  exact ⟨z, h1 ▸ he⟩

theorem slice_combo (L : Vec (m + 1) ≃ₗ[ℝ] Vec (m + 1))
    {a b : ℝ} (hab : a + b = 1) (x y : Vec m) :
    L (joinVec 1 (a • x + b • y)) = a • L (joinVec 1 x) + b • L (joinVec 1 y) := by
  have h := joinVec_combo a b 1 1 x y
  rw [mul_one, mul_one, hab] at h
  rw [h, map_add, map_smul, map_smul]

/-- Reciprocal volume comparison, with a necessary condition for equality
on every point of the distinguished hyperplane. -/
theorem interpolation {d : Vec n} {a b : ℝ} {f g h : Vec n → ℝ}
    (hd : d ≠ 0) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hf : PolarFunction f) (hg : PolarFunction g) (hh : PolarFunction h)
    (hc : ∀ u v, dotProduct u d = 1 → dotProduct v d = 1 →
      h (a • u + b • v) ≤ a * f u + b * g v) :
    (volume.real (P h))⁻¹ ≤ a * (volume.real (P f))⁻¹ + b * (volume.real (P g))⁻¹ ∧
    ((volume.real (P h))⁻¹ = a * (volume.real (P f))⁻¹ + b * (volume.real (P g))⁻¹ →
      ∀ u, dotProduct u d = 1 → ∃ v, dotProduct v d = 1 ∧
        h (a • u + b • v) = a * f u + b * g v) := by
  cases n with
  | zero => exact (hd (Subsingleton.elim _ _)).elim
  | succ m =>
    obtain ⟨L, hL⟩ := exists_equiv hd
    let e := fun z : Vec m => L (joinVec 1 z)
    have he (z : Vec m) : dotProduct (e z) d = 1 := by simp [e, hL, joinVec_eq]
    have hlin (x y : Vec m) : e (a • x + b • y) = a • e x + b • e y :=
      slice_combo L hab x y
    have hgr (r : Vec (m + 1) → ℝ) (hr : PolarFunction r) : Growth (r ∘ e) :=
      slice_growth (hr.comp_equiv L)
    have hv (r : Vec (m + 1) → ℝ) (hr : PolarFunction r) :
        (volume.real (P r))⁻¹ = (factor L)⁻¹ * radius 1 (mass (m + 1) (r ∘ e)) := by
      rw [volume_formula_equiv hr L, mul_inv, radius_one]
      rfl
    have hs (x y : Vec m) :
        (h ∘ e) (a • x + b • y) ≤ a * (f ∘ e) x + b * (g ∘ e) y := by
      simp only [Function.comp_apply, hlin]
      exact hc _ _ (he x) (he y)
    obtain ⟨hle, heq⟩ :=
      reciprocal_power m Nat.one_pos ha hb (hgr f hf) (hgr g hg) (hgr h hh) hs
    rw [hv h hh, hv f hf, hv g hg, mul_left_comm a (factor L)⁻¹,
      mul_left_comm b (factor L)⁻¹, ← mul_add]
    have hpos := inv_pos.mpr (factor_pos L)
    refine ⟨mul_le_mul_of_nonneg_left hle hpos.le, fun hvEq u hu => ?_⟩
    obtain ⟨x, hx⟩ := slice_surj hL hu
    obtain ⟨y, hy⟩ := heq (mul_left_cancel₀ hpos.ne' hvEq) x
    refine ⟨e y, he y, ?_⟩
    change e x = u at hx
    simpa only [Function.comp_apply, hlin, hx] using hy

end PolarBody

section

variable {d : Vec n} {a b : ℝ} {f g h : Vec n → ℝ}

/-- Interpolation of reciprocal polar volumes in an arbitrary direction. -/
theorem polarBody_reciprocal_le
    (hd : d ≠ 0) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hf : PolarFunction f) (hg : PolarFunction g) (hh : PolarFunction h)
    (hc : ∀ u v, dotProduct u d = 1 → dotProduct v d = 1 →
      h (a • u + b • v) ≤ a * f u + b * g v) :
    (volume.real (P h))⁻¹ ≤ a * (volume.real (P f))⁻¹ + b * (volume.real (P g))⁻¹ :=
  (PolarBody.interpolation hd ha hb hab hf hg hh hc).1

/-- Strict interpolation when a single source point gives strict inequality
against every partner in the transverse hyperplane. -/
theorem polarBody_reciprocal_lt
    (hd : d ≠ 0) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hf : PolarFunction f) (hg : PolarFunction g) (hh : PolarFunction h)
    (hc : ∀ u v, dotProduct u d = 1 → dotProduct v d = 1 →
      h (a • u + b • v) ≤ a * f u + b * g v)
    (hs : ∃ u, dotProduct u d = 1 ∧ ∀ v, dotProduct v d = 1 →
      h (a • u + b • v) < a * f u + b * g v) :
    (volume.real (P h))⁻¹ < a * (volume.real (P f))⁻¹ + b * (volume.real (P g))⁻¹ := by
  obtain ⟨hle, he⟩ := PolarBody.interpolation hd ha hb hab hf hg hh hc
  obtain ⟨u, hu, hstrict⟩ := hs
  refine hle.lt_of_ne fun heq => ?_
  obtain ⟨v, hv, he'⟩ := he heq u hu
  exact (hstrict v hv).ne he'

end

end Zonotope
