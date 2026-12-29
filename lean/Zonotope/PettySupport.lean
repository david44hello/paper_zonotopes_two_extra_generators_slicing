-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.PettyApprox

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope
namespace Petty

variable {n m : ℕ} {K : Set (Vec n)}

open scoped Pointwise

/-- At exponent one the definition in terms of a scalar law is just
the first absolute moment, by change of variables. -/
theorem mem_centroid {x : Vec n} : x ∈ centroid (powerNorm 1) K ↔
    ∀ u, dotProduct u x ≤ moment (uniform K) id u := by
  apply forall_congr'
  intro u
  have hf : Continuous (fun z : Vec n => |dotProduct u z|) :=
    (continuous_const.dotProduct continuous_id).abs
  simp only [evalNorm, powerNorm, inv_one, Real.rpow_one, moment, id_eq]
  rw [integral_map (f := fun t : ℝ => t) hf.measurable.aemeasurable
    measurable_id.aestronglyMeasurable]

/-- Coordinate bounds give finite measure without a dimension restriction. -/
theorem centroid_finite (K : Set (Vec n)) : volume (centroid (powerNorm 1) K) ≠ ∞ := by
  let b : Fin n → Vec n := fun i => Pi.single i (1 : ℝ)
  let r := fun i => moment (uniform K) id (b i)
  have h : centroid (powerNorm 1) K ⊆ Icc (-r) r := by
    intro x hx
    have h' := mem_centroid.mp hx
    constructor
    · intro i
      have hi := h' ((-1 : ℝ) • b i)
      rw [smul_dotProduct, smul_eq_mul, moment_smul, abs_neg, abs_one, one_mul, neg_one_mul] at hi
      exact neg_le.mp (by simpa [b, single_dotProduct, r] using hi)
    · intro i
      simpa [b, single_dotProduct, r] using h' (b i)
  exact (measure_mono h).trans_lt isCompact_Icc.measure_lt_top |>.ne

private theorem linear_repr (f : Vec n →L[ℝ] ℝ) :
    ∃ u : Vec n, ∀ x, f x = dotProduct u x := by
  let b : Fin n → Vec n := fun i => Pi.single i (1 : ℝ)
  refine ⟨fun i => f (b i), fun x => ?_⟩
  have e : ∑ i, x i • b i = x := by
    ext j
    simp [b, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← e, map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct, mul_comm]


/-- A centered zonotope is cut out by the sums of absolute projections.
For the reverse implication use a separating functional, taking the
sign of each projected generator to attain the upper bound. -/
theorem mem_zone {a : Fin m → Vec n} {x : Vec n} :
    x ∈ zone a ↔ ∀ u, dotProduct u x ≤ ∑ i, |dotProduct u (a i)| := by
  constructor
  · rintro ⟨c, hc, rfl⟩ u
    rw [dotProduct_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [dotProduct_smul, smul_eq_mul]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr (Zono.mem_box.mp hc i))
  · intro h
    by_contra hx
    obtain ⟨f, t, hf, ht⟩ := geometric_hahn_banach_closed_point (Zono.convex a)
      (Zono.compact a).isClosed hx
    obtain ⟨u, hu⟩ := linear_repr f
    let c := fun i => if 0 ≤ dotProduct u (a i) then (1 : ℝ) else -1
    have hc : c ∈ box m := by
      apply Zono.mem_box.mpr
      intro i
      unfold c
      split <;> norm_num
    have hy := hf _ (show ∑ i, c i • a i ∈ zone a from ⟨c, hc, rfl⟩)
    rw [hu, dotProduct_sum] at hy
    rw [hu] at ht
    have he (i : Fin m) : dotProduct u (c i • a i) = |dotProduct u (a i)| := by
      rw [dotProduct_smul, smul_eq_mul]
      unfold c
      split
      · next hpos => rw [one_mul, abs_of_nonneg hpos]
      · next hneg => rw [neg_one_mul, abs_of_neg (lt_of_not_ge hneg)]
    simp_rw [he] at hy
    exact (h u).not_gt (hy.trans ht)

/-- For a finite law the generators are the atoms weighted by their masses. -/
theorem mem_weighted_zone (ν : Measure (Fin m)) [IsFiniteMeasure ν] (a : Fin m → Vec n)
    {x : Vec n} :
    x ∈ zone (fun i => ν.real {i} • a i) ↔ ∀ u, dotProduct u x ≤ moment ν a u := by
  rw [mem_zone]
  apply forall_congr'
  intro u
  simp only [moment, integral_fintype Integrable.of_finite, dotProduct_smul, smul_eq_mul,
    abs_mul, abs_of_nonneg measureReal_nonneg]


/-- Homogeneity extends the multiplicative bounds from unit directions
to all directions. -/
theorem moment_compare (ν : Measure (Fin m)) (a : Fin m → Vec n)
    {r ε : ℝ} (hε : 0 < ε)
    (hr : ∀ u ∈ Metric.sphere (0 : Vec n) 1, r ≤ moment (uniform K) id u)
    (hd : ∀ u ∈ Metric.sphere (0 : Vec n) 1,
      dist (moment ν a u) (moment (uniform K) id u) ≤ ε * r) (u : Vec n) :
    (1 - ε) * moment (uniform K) id u ≤ moment ν a u ∧
      moment ν a u ≤ (1 + ε) * moment (uniform K) id u := by
  by_cases hu : u = 0
  · simp [hu, moment_zero]
  let v := ‖u‖⁻¹ • u
  have hv : v ∈ Metric.sphere (0 : Vec n) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm hu
  have h := hd v hv
  rw [Real.dist_eq, abs_le] at h
  have hb := mul_le_mul_of_nonneg_left (hr v hv) hε.le
  have hl : (1 - ε) * moment (uniform K) id v ≤ moment ν a v := by linarith
  have hh : moment ν a v ≤ (1 + ε) * moment (uniform K) id v := by linarith
  have he : ‖u‖ • v = u := smul_inv_smul₀ (norm_ne_zero_iff.mpr hu) u
  rw [← he, moment_smul (uniform K) id ‖u‖ v, moment_smul ν a ‖u‖ v, abs_norm,
    mul_left_comm (1 - ε), mul_left_comm (1 + ε)]
  exact ⟨mul_le_mul_of_nonneg_left hl (norm_nonneg _),
    mul_le_mul_of_nonneg_left hh (norm_nonneg _)⟩


private theorem volume_scale {c : ℝ} (hc : 0 ≤ c) (D : Set (Vec n)) :
    volume.real (c • D) = c ^ n * volume.real D := by
  rw [Measure.real, Measure.addHaar_smul_of_nonneg _ hc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp [Vec, Measure.real]

/-- Inclusion between two dilates of the centroid body gives the volume
bounds, with no spanning hypothesis on the finite support. -/
theorem volume_compare (ν : Measure (Fin m)) [IsFiniteMeasure ν] (a : Fin m → Vec n)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (h : ∀ u, (1 - ε) * moment (uniform K) id u ≤ moment ν a u ∧
      moment ν a u ≤ (1 + ε) * moment (uniform K) id u) :
    (1 - ε) ^ n * volume.real (centroid (powerNorm 1) K) ≤
      volume.real (zone (fun i => ν.real {i} • a i)) ∧
    volume.real (zone (fun i => ν.real {i} • a i)) ≤
      (1 + ε) ^ n * volume.real (centroid (powerNorm 1) K) := by
  have hl : 0 ≤ 1 - ε := sub_nonneg.mpr hε'.le
  have hu : 0 < 1 + ε := by positivity
  rw [← volume_scale hl, ← volume_scale hu.le]
  constructor
  · apply measureReal_mono _ (Zono.compact _).measure_lt_top.ne
    rintro _ ⟨x, hx, rfl⟩
    apply (mem_weighted_zone ν a).mpr
    intro u
    rw [dotProduct_smul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (mem_centroid.mp hx u) hl).trans (h u).1
  · apply measureReal_mono
    · intro x hx
      rw [mem_smul_set_iff_inv_smul_mem₀ hu.ne', mem_centroid]
      intro u
      rw [dotProduct_smul, smul_eq_mul, inv_mul_le_iff₀ hu]
      exact ((mem_weighted_zone ν a).mp hx u).trans (h u).2
    · rw [Measure.addHaar_smul_of_nonneg _ hu.le]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (centroid_finite _)

end Petty
end Zonotope
