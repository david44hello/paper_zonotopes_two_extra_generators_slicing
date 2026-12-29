-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

open Matrix
variable {n : ℕ} {K : Set (Vec n)}

section Polar
open scoped MatrixOrder

/-- The positive square root for the left polar decomposition. -/
private lemma coupling_sqrt (A : Mat n) :
    ∃ S : Mat n, S.PosSemidef ∧ S * S = A * Aᵀ := by
  have hA : (0 : Mat n) ≤ A * Aᵀ := by
    apply Matrix.nonneg_iff_posSemidef.mpr
    have ht : Aᴴ = Aᵀ := by ext i j; simp
    rw [← ht]
    exact Matrix.posSemidef_self_mul_conjTranspose A
  refine ⟨CFC.sqrt (A * Aᵀ), ?_, CFC.sqrt_mul_sqrt_self _ hA⟩
  exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)

end Polar

/-- Rotate the second vector so the cross matrix is positive semidefinite.
Positivity of the original determinant ensures the rotation preserves it. -/
private lemma coupling_polar (A : Mat n) (ha : 0 < A.det) :
    ∃ O : Mat n, O ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      (A * Oᵀ).PosSemidef ∧ (A * Oᵀ).det = A.det := by
  obtain ⟨S, hs, hsq⟩ := coupling_sqrt A
  have hst : Sᵀ = S := by
    ext i j
    simpa using congrFun (congrFun hs.isHermitian.eq i) j
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr ha.ne'
  let O := (A⁻¹ * S)ᵀ
  have hot : Oᵀ = A⁻¹ * S := Matrix.transpose_transpose _
  have ho : Oᵀ * O = 1 := by
    rw [hot]
    change A⁻¹ * S * (A⁻¹ * S)ᵀ = 1
    rw [Matrix.transpose_mul, hst, ← mul_assoc, mul_assoc A⁻¹ S S, hsq,
      ← mul_assoc, Matrix.nonsing_inv_mul A hu, one_mul,
      ← Matrix.transpose_mul, Matrix.nonsing_inv_mul A hu, Matrix.transpose_one]
  refine ⟨O, (Matrix.mem_orthogonalGroup_iff' _ _).mpr ho, ?_⟩
  rw [hot, ← mul_assoc, Matrix.mul_nonsing_inv A hu, one_mul]
  refine ⟨hs, (sq_eq_sq₀ hs.det_nonneg ha.le).mp ?_⟩
  rw [sq, ← Matrix.det_mul, hsq, Matrix.det_mul, Matrix.det_transpose, sq]

/-- Arithmetic-geometric mean on the eigenvalues of the rotated matrix. -/
private lemma coupling_trace {A : Mat n} (ha : A.PosSemidef) {g : ℝ}
    (hdet : Real.exp (-g / 2) ≤ A.det) :
    (n : ℝ) * Real.exp (-g / (2 * n)) ≤ A.trace := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hamgm : A.det ^ (n : ℝ)⁻¹ ≤ A.trace / n := by
    rw [ha.isHermitian.det_eq_prod_eigenvalues, ha.isHermitian.trace_eq_sum_eigenvalues]
    simpa using Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin n => (1 : ℝ))
      ha.isHermitian.eigenvalues (by simp) (by simpa using hn')
      (fun i _ => ha.eigenvalues_nonneg i)
  rw [mul_comm, ← le_div_iff₀ hn']
  refine le_trans ?_ hamgm
  have hpow := Real.rpow_le_rpow (Real.exp_pos _).le hdet (inv_nonneg.mpr hn'.le)
  rwa [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← div_eq_mul_inv,
    div_div] at hpow

/-- The tangent line to the exponential gives the second cost bound.
In dimension zero the determinant bound itself implies that the deficit is nonnegative. -/
private lemma coupling_exp_bound {A : Mat n} {g : ℝ}
    (hdet : Real.exp (-g / 2) ≤ A.det) :
    2 * (n : ℝ) * (1 - Real.exp (-g / (2 * n))) ≤ g := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Matrix.det_fin_zero, Real.exp_le_one_iff] at hdet
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    linarith
  have hpos : 0 < 2 * (n : ℝ) := by positivity
  rw [← le_div_iff₀' hpos, neg_div]
  linarith [Real.add_one_le_exp (-(g / (2 * n)))]

private lemma coupling_vol_pos (hK : Body K) : 0 < volume K :=
  Measure.measure_pos_of_nonempty_interior _ ⟨0, hK.full⟩

/-- With identity covariance the square root of the isotropic ratio
is exactly the scaled reciprocal volume. -/
private lemma coupling_scaled_det (hK : Body K) (hc : cov K = 1)
    {B : Mat n} (hb : (volume.real K)⁻¹ ≤ B.det) :
    Real.exp (-deficit K / 2) ≤ (Real.sqrt 12 • B).det := by
  have hv : 0 < volume.real K :=
    ENNReal.toReal_pos (coupling_vol_pos hK).ne' hK.compact.measure_lt_top.ne
  have hiso : iso K = (Real.sqrt 12 ^ n * (volume.real K)⁻¹) ^ 2 := by
    rw [iso, hc, Matrix.det_one, mul_one, mul_pow, ← pow_mul, mul_comm n 2,
      pow_mul, Real.sq_sqrt (by norm_num), inv_pow, div_eq_mul_inv]
  rw [deficit, neg_neg, Real.exp_half, hiso, Real.exp_log (by positivity),
    Real.sqrt_sq (by positivity), Matrix.det_smul, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

/-- All continuous real test functions used in the moment computations
are integrable on the compact support of the uniform law. -/
private lemma coupling_integrable (hK : Body K) {f : Vec n → ℝ} (hf : Continuous f) :
    Integrable f (uniform K) := by
  exact (hf.continuousOn.integrableOn_compact (μ := volume) hK.compact).integrable.smul_measure
    (ENNReal.inv_ne_top.mpr (coupling_vol_pos hK).ne')

private lemma coupling_cross_map {T : Vec n → Vec n}
    (hmap : MeasurePreserving T (uniform K) (uniform (cube n))) :
    cross (uniform K) T T = cov (cube n) := by
  ext i j
  change (∫ x, T x i * T x j ∂uniform K) = ∫ y, y i * y j ∂uniform (cube n)
  rw [← hmap.map_eq, integral_map (f := fun y : Vec n => y i * y j) hmap.measurable.aemeasurable
    (by fun_prop)]

private lemma coupling_cross_transpose (μ : Measure (Vec n)) (X Y : Vec n → Vec n) :
    (cross μ X Y)ᵀ = cross μ Y X := by
  ext i j
  simp only [Matrix.transpose_apply, cross, Matrix.of_apply, mul_comm]

private lemma coupling_cross_mulVec (hK : Body K) {X Y : Vec n → Vec n}
    (hX : Continuous X) (hY : Continuous Y) (D : Mat n) :
    cross (uniform K) X (fun x => D.mulVec (Y x)) = cross (uniform K) X Y * Dᵀ := by
  ext i j
  simp only [cross, Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
    Matrix.mul_apply, Matrix.transpose_apply]
  rw [integral_finsetSum _ (fun k _ => coupling_integrable hK (by fun_prop))]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [mul_left_comm (X _ i) (D j k), integral_const_mul, mul_comm (D j k)]

private lemma coupling_second_moment (hK : Body K)
    (hQ : cov (cube n) = (1 / 12 : ℝ) • (1 : Mat n))
    {T : Vec n → Vec n} (hT : Continuous T)
    (hmap : MeasurePreserving T (uniform K) (uniform (cube n)))
    {O : Mat n} (ho : O ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    let Y := fun x => Real.sqrt 12 • O.mulVec (T x)
    cross (uniform K) Y Y = 1 := by
  let D := Real.sqrt 12 • O
  have hD : Continuous (fun x => D.mulVec (T x)) :=
    (continuous_const (y := D)).matrix_mulVec hT
  have hDD : D * Dᵀ = (12 : ℝ) • (1 : Mat n) := by
    rw [show D = Real.sqrt 12 • O from rfl, Matrix.transpose_smul, Matrix.smul_mul,
      Matrix.mul_smul, (Matrix.mem_orthogonalGroup_iff _ _).mp ho, smul_smul,
      Real.mul_self_sqrt (by norm_num)]
  have h : cross (uniform K) (fun x => D.mulVec (T x)) (fun x => D.mulVec (T x)) = 1 := by
    rw [coupling_cross_mulVec hK hD hT, ← coupling_cross_transpose _ T,
      coupling_cross_mulVec hK hT hT, Matrix.transpose_mul, Matrix.transpose_transpose,
      coupling_cross_transpose, coupling_cross_map hmap, hQ, Matrix.mul_smul, mul_one,
      Matrix.smul_mul, hDD, smul_smul]
    norm_num
  simpa only [D, Matrix.smul_mulVec] using h

/-- Expand the squared Euclidean cost using the two unit second moments. -/
private lemma coupling_cost (hK : Body K) (hc : cov K = 1)
    {Y : Vec n → Vec n} (hY : Continuous Y) (hYY : cross (uniform K) Y Y = 1) :
    (∫ x, ∑ i, (x i - Y x i) ^ 2 ∂uniform K) =
      2 * (n : ℝ) - 2 * (cross (uniform K) id Y).trace := by
  have hcoord (i : Fin n) :
      (∫ x, (x i - Y x i) ^ 2 ∂uniform K) = 2 - 2 * cross (uniform K) id Y i i := by
    have hx : (∫ x, x i * x i ∂uniform K) = 1 := by
      change cov K i i = 1
      rw [hc, Matrix.one_apply_eq]
    have hy : (∫ x, Y x i * Y x i ∂uniform K) = 1 := by
      change cross (uniform K) Y Y i i = 1
      rw [hYY, Matrix.one_apply_eq]
    have hexp (x : Vec n) :
        (x i - Y x i) ^ 2 = x i * x i + Y x i * Y x i - 2 * (x i * Y x i) := by ring
    simp_rw [hexp]
    rw [integral_sub, integral_add, integral_const_mul, hx, hy, one_add_one_eq_two]
    · rfl
    all_goals
      apply coupling_integrable hK
      fun_prop
  rw [integral_finsetSum _ (fun i _ => coupling_integrable hK (by fun_prop))]
  simp_rw [hcoord]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_comm (n : ℝ) 2]
  rfl

/-- Corollary 1.2 after selecting a transport with the required cross determinant.
The integral is the squared Euclidean cost of coupling the identity with the
rotated, isotropically rescaled image of the transport. -/
theorem coupling_of_cross_det (hK : Body K) (hc : cov K = 1)
    (hQ : cov (cube n) = (1 / 12 : ℝ) • (1 : Mat n))
    {T : Vec n → Vec n} (hT : Continuous T)
    (hmap : MeasurePreserving T (uniform K) (uniform (cube n)))
    (hdet : (volume.real K)⁻¹ ≤ (cross (uniform K) id T).det) :
    ∃ O : Mat n, O ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      let Y := fun x => Real.sqrt 12 • O.mulVec (T x)
      Real.exp (-deficit K / 2) ≤ (cross (uniform K) id Y).det ∧
      (∫ x, ∑ i, (x i - Y x i) ^ 2 ∂uniform K) ≤
        2 * (n : ℝ) * (1 - Real.exp (-deficit K / (2 * n))) ∧
      2 * (n : ℝ) * (1 - Real.exp (-deficit K / (2 * n))) ≤ deficit K := by
  let A := Real.sqrt 12 • cross (uniform K) id T
  have ha : Real.exp (-deficit K / 2) ≤ A.det := coupling_scaled_det hK hc hdet
  obtain ⟨O, ho, hpsd, heq⟩ := coupling_polar A ((Real.exp_pos _).trans_le ha)
  let Y := fun x => Real.sqrt 12 • O.mulVec (T x)
  have hY : Continuous Y :=
    (continuous_const (y := Real.sqrt 12)).smul ((continuous_const (y := O)).matrix_mulVec hT)
  have hxy : cross (uniform K) id Y = A * Oᵀ := by
    simpa only [A, Y, Matrix.smul_mulVec, Matrix.transpose_smul, Matrix.mul_smul,
      Matrix.smul_mul] using coupling_cross_mulVec hK continuous_id hT (Real.sqrt 12 • O)
  have hbound : Real.exp (-deficit K / 2) ≤ (A * Oᵀ).det := heq.symm ▸ ha
  refine ⟨O, ho, ?_, ?_, coupling_exp_bound ha⟩
  · change Real.exp (-deficit K / 2) ≤ (cross (uniform K) id Y).det
    rw [hxy]
    exact hbound
  · rw [coupling_cost hK hc hY (coupling_second_moment hK hQ hT hmap ho), hxy]
    linarith only [coupling_trace hpsd hbound]

end Zonotope
