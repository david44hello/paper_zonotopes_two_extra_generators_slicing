-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

variable {n m : ℕ} {K : Set (Vec n)}
namespace Zono

/-- The matrix with columns given by the generating list. -/
def matrix (a : Fin m → Vec n) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j => a j i

theorem mulVec (a : Fin m → Vec n) (c : Vec m) :
    (matrix a).mulVec c = ∑ i, c i • a i := by
  ext j
  simp [Matrix.mulVec, dotProduct, matrix, Finset.sum_apply, mul_comm]

theorem image_box (a : Fin m → Vec n) :
    zone a = (matrix a).mulVecLin '' box m := by
  simp only [zone, Matrix.coe_mulVecLin, funext (mulVec a)]

theorem span_iff (a : Fin m → Vec n) :
    Submodule.span ℝ (range a) = ⊤ ↔ Function.Surjective (matrix a).mulVecLin := by
  rw [← LinearMap.range_eq_top, Matrix.range_mulVecLin]
  rfl

theorem card_le {a : Fin m → Vec n} (ha : Submodule.span ℝ (range a) = ⊤) : n ≤ m := by
  simpa using LinearMap.finrank_le_finrank_of_surjective ((span_iff a).mp ha)

theorem mem_box {x : Vec m} : x ∈ box m ↔ ∀ i, x i ∈ Icc (-1 : ℝ) 1 := by
  simp [box, mem_Icc, Pi.le_def, forall_and]

theorem box_nhds (m : ℕ) : box m ∈ 𝓝 (0 : Vec m) := by
  refine mem_of_superset (Metric.closedBall_mem_nhds (0 : Vec m) one_pos) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  exact mem_box.mpr fun i => abs_le.mp ((norm_le_pi_norm x i).trans hx)

theorem compact (a : Fin m → Vec n) : IsCompact (zone a) := by
  rw [image_box]
  exact isCompact_Icc.image (matrix a).mulVecLin.continuous_of_finiteDimensional

theorem convex (a : Fin m → Vec n) : Convex ℝ (zone a) := by
  rw [image_box]
  exact (convex_Icc _ _).linear_image _

theorem symm (a : Fin m → Vec n) (x : Vec n) :
    x ∈ zone a ↔ -x ∈ zone a := by
  have h : ∀ y ∈ zone a, -y ∈ zone a := by
    rw [image_box]
    rintro _ ⟨c, hc, rfl⟩
    refine ⟨-c, mem_box.mpr (fun i => ?_), map_neg _ _⟩
    have := mem_box.mp hc i
    simp only [Pi.neg_apply, mem_Icc] at *
    constructor <;> linarith [this.1, this.2]
  exact ⟨h x, fun hx => by simpa using h _ hx⟩

theorem full {a : Fin m → Vec n} (ha : Submodule.span ℝ (range a) = ⊤) :
    (interior (zone a)).Nonempty := by
  rw [image_box]
  exact ⟨_, mem_interior_iff_mem_nhds.mpr
    (((matrix a).mulVecLin.isOpenMap_of_finiteDimensional ((span_iff a).mp ha)).image_mem_nhds
      (box_nhds m))⟩

theorem vol_pos {a : Fin m → Vec n} (ha : Submodule.span ℝ (range a) = ⊤) :
    0 < volume.real (zone a) := by
  exact ENNReal.toReal_pos
    ((isOpen_interior.measure_pos volume (full ha)).trans_le (measure_mono interior_subset)).ne'
    (compact a).measure_lt_top.ne

theorem image {k : ℕ} (L : Vec n →ₗ[ℝ] Vec k) (a : Fin m → Vec n) :
    L '' zone a = zone (L ∘ a) := by
  simp [zone, Set.image_image, map_sum]


theorem body {a : Fin m → Vec n} (ha : Spanning a) : Body (zone a) := by
  refine ⟨compact a, convex a, symm a, ?_⟩
  rw [image_box, mem_interior_iff_mem_nhds]
  simpa only [map_zero] using
    ((matrix a).mulVecLin.isOpenMap_of_finiteDimensional ((span_iff a).mp ha)).image_mem_nhds
      (box_nhds m)

end Zono

theorem Body.mass (h : Body K) : 0 < volume K :=
  (isOpen_interior.measure_pos volume ⟨_, h.full⟩).trans_le (measure_mono interior_subset)

theorem Body.pos (h : Body K) : 0 < volume.real K :=
  ENNReal.toReal_pos h.mass.ne' h.compact.measure_lt_top.ne

theorem Body.prob (h : Body K) : IsProbabilityMeasure (uniform K) := by
  constructor
  rw [uniform, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, ENNReal.inv_mul_cancel h.mass.ne' h.compact.measure_lt_top.ne]

theorem Body.ae (h : Body K) : ∀ᵐ x ∂uniform K, x ∈ K := by
  exact Measure.ae_smul_measure (ae_restrict_mem h.compact.measurableSet) _

def avg (K : Set (Vec n)) (f : Vec n → ℝ) := (∫ x in K, f x) / volume.real K

theorem uniform_avg (K : Set (Vec n)) (f : Vec n → ℝ) :
    (∫ x, f x ∂uniform K) = avg K f := by
  simp [uniform, integral_smul_measure, avg, Measure.real, div_eq_mul_inv, mul_comm]

theorem cov_entry (K : Set (Vec n)) (i j : Fin n) :
    cov K i j = avg K (fun x => x i * x j) := uniform_avg _ _

theorem integral_linear (A : Vec n ≃ₗ[ℝ] Vec n) (hK : IsCompact K) (f : Vec n → ℝ) :
    (∫ x in A '' K, f x) = |LinearMap.det A.toLinearMap| * ∫ x in K, f (A x) := by
  let L := A.toLinearMap.toContinuousLinearMap
  have hd (x : Vec n) (_ : x ∈ K) : HasFDerivWithinAt A L K x :=
    L.hasFDerivAt.hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hK.measurableSet
    (f' := fun _ => L) hd A.injective.injOn f]
  simp only [smul_eq_mul, integral_const_mul]
  rfl

theorem volume_linear (A : Vec n ≃ₗ[ℝ] Vec n) (hK : IsCompact K) :
    volume.real (A '' K) = |LinearMap.det A.toLinearMap| * volume.real K := by
  simpa using integral_linear A hK (fun _ => 1)

theorem avg_linear (A : Vec n ≃ₗ[ℝ] Vec n) (hK : IsCompact K) (f : Vec n → ℝ) :
    avg (A '' K) f = avg K (fun x => f (A x)) := by
  rw [avg, avg, integral_linear A hK, volume_linear A hK]
  exact mul_div_mul_left _ _ (abs_ne_zero.mpr A.isUnit_det'.ne_zero)

theorem avg_sum (hK : IsCompact K) (a : Vec n) (f : Fin n → Vec n → ℝ)
    (hf : ∀ i, Continuous (f i)) :
    avg K (fun x => ∑ k, a k * f k x) = ∑ k, a k * avg K (f k) := by
  simp only [avg]
  rw [integral_finsetSum, Finset.sum_div]
  · simp_rw [integral_const_mul, mul_div_assoc]
  · exact fun i _ => ((continuous_const (y := a i)).mul (hf i)).continuousOn.integrableOn_compact hK

theorem cov_linear (A : Vec n ≃ₗ[ℝ] Vec n) (hK : IsCompact K) :
    cov (A '' K) = (LinearMap.toMatrix' A.toLinearMap) * cov K *
      (LinearMap.toMatrix' A.toLinearMap).transpose := by
  let M := LinearMap.toMatrix' A.toLinearMap
  have hA (x : Vec n) (i : Fin n) : A x i = ∑ k, M i k * x k := by
    change A x i = M.mulVec x i
    dsimp [M]
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  ext i j
  rw [cov_entry, avg_linear A hK]
  simp_rw [hA _ i, Finset.sum_mul, mul_assoc]
  rw [avg_sum hK (M i) (fun k x => x k * A x j) (fun k =>
    (continuous_apply k).mul ((continuous_apply j).comp A.continuous_of_finiteDimensional))]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  simp_rw [hA _ j, Finset.mul_sum,
    show ∀ (x : Vec n) (l : Fin n), x k * (M j l * x l) = M j l * (x k * x l) from
      fun _ _ => mul_left_comm _ _ _]
  rw [avg_sum hK (M j) (fun l x => x k * x l)
    (fun l => (continuous_apply k).mul (continuous_apply l)), Matrix.mul_apply]
  simp_rw [cov_entry]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem iso_linear (A : Vec n ≃ₗ[ℝ] Vec n) (hK : IsCompact K) :
    iso (A '' K) = iso K := by
  rw [iso, iso, cov_linear A hK, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    LinearMap.det_toMatrix', volume_linear A hK, mul_pow, sq_abs]
  have hd : LinearMap.det A.toLinearMap ≠ 0 := A.isUnit_det'.ne_zero
  rw [show 12 ^ n * (LinearMap.det A.toLinearMap * (cov K).det * LinearMap.det A.toLinearMap) =
    LinearMap.det A.toLinearMap ^ 2 * (12 ^ n * (cov K).det) by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hd)


private theorem cube_integral (f : Fin n → ℝ → ℝ) :
    (∫ x in cube n, ∏ i, f i (x i)) =
      ∏ i, ∫ t in Icc (-(1/2) : ℝ) (1/2), f i t := by
  rw [cube, ← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod _

theorem volume_cube (n : ℕ) : volume.real (cube n) = 1 := by
  have h := cube_integral (n := n) (fun _ _ => 1)
  norm_num [Real.volume_real_Icc] at h
  exact h

theorem one_moment : (∫ t in Icc (-(1/2) : ℝ) (1/2), t) = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-(1/2) : ℝ) ≤ 1/2),
    integral_id]
  norm_num

theorem two_moment : (∫ t in Icc (-(1/2) : ℝ) (1/2), t * t) = 1/12 := by
  simp_rw [← sq]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-(1/2) : ℝ) ≤ 1/2),
    integral_pow]
  norm_num

theorem cov_cube (n : ℕ) : cov (cube n) = (1/12 : ℝ) • (1 : Mat n) := by
  ext i j
  let f := fun k : Fin n => fun t : ℝ => (if k = i then t else 1) * (if k = j then t else 1)
  have h (x : Vec n) : x i * x j = ∏ k, f k (x k) := by
    simp only [f, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [cov_entry, avg, h, cube_integral, volume_cube, div_one,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    have h' (k : Fin n) : (∫ t in Icc (-(1/2) : ℝ) (1/2), f k t) =
        (if k = i then (1/12 : ℝ) else 1) := by
      by_cases hk : k = i
      · norm_num [f, hk, two_moment]
      · norm_num [f, hk, Real.volume_real_Icc]
    simp only [h']
    simp
  · have hi : (∫ t in Icc (-(1/2) : ℝ) (1/2), f i t) = 0 := by simpa [f, hij] using one_moment
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi]
    simp [hij]

theorem iso_cube (n : ℕ) : iso (cube n) = 1 := by
  rw [iso, cov_cube, Matrix.det_smul, Matrix.det_one, Fintype.card_fin,
    mul_one, volume_cube, ← mul_pow]
  norm_num

theorem iso_para {K : Set (Vec n)} (hK : Parallel K) : iso K = 1 := by
  obtain ⟨A, rfl⟩ := hK
  rw [iso_linear A (show IsCompact (cube n) from isCompact_Icc), iso_cube]


theorem cube_body (n : ℕ) : Body (cube n) := by
  refine ⟨isCompact_Icc, convex_Icc _ _, ?_, ?_⟩
  · intro x
    simp only [cube, mem_Icc, Pi.le_def, Pi.neg_apply, neg_le, neg_neg, and_comm]
  · rw [mem_interior_iff_mem_nhds]
    refine mem_of_superset (Metric.closedBall_mem_nhds (0 : Vec n)
      (by norm_num : (0 : ℝ) < 1/2)) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact ⟨fun i => (abs_le.mp ((norm_le_pi_norm x i).trans hx)).1,
      fun i => (abs_le.mp ((norm_le_pi_norm x i).trans hx)).2⟩

end Zonotope
