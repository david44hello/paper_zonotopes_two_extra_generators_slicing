-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.Cross
public import Zonotope.Reduction

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

variable {n : ℕ} {K : Set (Vec n)} {μ ν : Measure (Vec n)}

theorem sqEuclidean_eq_sum (p : Vec n × Vec n) :
    sqEuclidean p = ∑ i, (p.1 i - p.2 i) ^ 2 := by
  simp only [sqEuclidean, dotProduct, Pi.sub_apply, sq]

theorem continuous_sqEuclidean : Continuous (sqEuclidean (n := n)) := by
  simp_rw [funext (sqEuclidean_eq_sum (n := n))]
  fun_prop

theorem quadraticCosts_nonneg {c : ℝ} (hc : c ∈ quadraticCosts μ ν) : 0 ≤ c := by
  obtain ⟨π, _, rfl⟩ := hc
  apply integral_nonneg
  intro p
  rw [sqEuclidean_eq_sum]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem wassersteinSq_nonneg (h : (quadraticCosts μ ν).Nonempty) :
    0 ≤ wassersteinSq μ ν :=
  le_csInf h fun _ => quadraticCosts_nonneg

theorem wassersteinSq_le {c : ℝ} (hc : c ∈ quadraticCosts μ ν) :
    wassersteinSq μ ν ≤ c :=
  csInf_le ⟨0, fun _ => quadraticCosts_nonneg⟩ hc

/-- The law of the pair `(x, Y x)` has the prescribed marginals. Its cost is integrable
because the graph map and the squared distance are continuous on the compact body. -/
theorem Body.graph_coupling (hK : Body K) {Y : Vec n → Vec n} (hY : Continuous Y) :
    IsQuadraticCoupling (uniform K) ((uniform K).map Y)
      ((uniform K).map (fun x => (x, Y x))) := by
  have hg : Continuous (fun x => (x, Y x)) := continuous_id.prodMk hY
  constructor
  · exact (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr hK.prob
  · rw [Measure.map_map measurable_fst hg.measurable]
    exact Measure.map_id
  · rw [Measure.map_map measurable_snd hg.measurable]
    rfl
  · rw [integrable_map_measure continuous_sqEuclidean.aestronglyMeasurable hg.aemeasurable]
    exact hK.integrable (continuous_sqEuclidean.comp hg)

theorem Body.cost_mem_quadraticCosts (hK : Body K) {Y : Vec n → Vec n} (hY : Continuous Y) :
    cost K Y ∈ quadraticCosts (uniform K) ((uniform K).map Y) := by
  refine ⟨_, hK.graph_coupling hY, ?_⟩
  exact integral_map (continuous_id.prodMk hY).aemeasurable
    continuous_sqEuclidean.aestronglyMeasurable

theorem continuous_rot (O : Mat n) {Y : Vec n → Vec n} (hY : Continuous Y) :
    Continuous (rot O Y) :=
  (continuous_const (y := Real.sqrt 12)).smul ((continuous_const (y := O)).matrix_mulVec hY)

theorem Transport.rot_law {δ : ℝ} {F : Vec n ≃ₜ Vec n}
    (h : Transport K (cube n) δ F) (O : Mat n) :
    (uniform K).map (rot O F) = orientedCubeLaw O := by
  change (uniform K).map (rot O id ∘ F) = (uniform (cube n)).map (rot O id)
  rw [← Measure.map_map (continuous_rot O continuous_id).measurable h.law.measurable,
    h.law.map_eq]

/-- A specific finite cost for the pair of laws, valid for every transport in the family. -/
theorem Transport.rot_cost_mem {δ : ℝ} {F : Vec n ≃ₜ Vec n}
    (h : Transport K (cube n) δ F) (hK : Body K) (O : Mat n) :
    cost K (rot O F) ∈ quadraticCosts (uniform K) (orientedCubeLaw O) := by
  rw [← h.rot_law O]
  exact hK.cost_mem_quadraticCosts (continuous_rot O F.continuous)

/-- Corollary 1.2, including its last sentence. The same transport and orthogonal
matrix witness the cross determinant, coupling cost and squared Wasserstein bounds. -/
theorem Maps.wasserstein_bound {ι : Type} [Fintype ι] {w : ι → ℝ}
    {T : ι → Vec n ≃ₜ Vec n} (h : Maps K w T) (hK : Body K) (hc : cov K = 1) :
    ∃ j, ∃ O : Mat n, O.transpose * O = 1 ∧
      Real.exp (-deficit K / 2) ≤ (cross (uniform K) id (rot O (T j))).det ∧
      cost K (rot O (T j)) ≤ 2*n*(1 - Real.exp (-deficit K/(2*n))) ∧
      2*n*(1 - Real.exp (-deficit K/(2*n))) ≤ deficit K ∧
      0 ≤ wassersteinSq (uniform K) (orientedCubeLaw O) ∧
      wassersteinSq (uniform K) (orientedCubeLaw O) ≤ 2*n*(1 - Real.exp (-deficit K/(2*n))) := by
  obtain ⟨j, O, ho, hd, hcost, hb⟩ := h.transport_bound hK hc
  have hm := (h.transport j).rot_cost_mem hK O
  exact ⟨j, O, ho, hd, hcost, hb, wassersteinSq_nonneg ⟨_, hm⟩,
    (wassersteinSq_le hm).trans hcost⟩

/-- Every continuous observable of the scaled cube is integrable, in particular
the identity and all products of two coordinates. -/
theorem orientedCubeLaw_integrable (O : Mat n) {E : Type*} [NormedAddCommGroup E]
    {f : Vec n → E} (hf : Continuous f) : Integrable f (orientedCubeLaw O) := by
  have hR := continuous_rot O continuous_id
  change Integrable f ((uniform (cube n)).map (rot O id))
  rw [integrable_map_measure hf.aestronglyMeasurable hR.aemeasurable]
  exact ((hf.comp hR).continuousOn.integrableOn_compact (μ := volume)
    (cube_body n).compact).integrable.smul_measure
      (ENNReal.inv_ne_top.mpr (cube_body n).mass.ne')

private theorem cube_linear_mean (A : Vec n →ₗ[ℝ] Vec n) :
    (∫ x, A x ∂uniform (cube n)) = 0 := by
  let N : Vec n ≃ₗ[ℝ] Vec n := LinearEquiv.neg ℝ
  have him : N '' cube n = cube n := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ((cube_body n).symm y).mp hy
    · intro hx
      exact ⟨-x, ((cube_body n).symm x).mp hx, neg_neg x⟩
  have hm := uniform_linear N (cube n)
  rw [him] at hm
  have he := integral_map (μ := uniform (cube n)) hm.measurable.aemeasurable
    A.continuous_of_finiteDimensional.aestronglyMeasurable
  rw [hm.map_eq] at he
  change (∫ x, A x ∂uniform (cube n)) = ∫ x, A (-x) ∂uniform (cube n) at he
  simp_rw [map_neg, integral_neg] at he
  exact neg_eq_self.mp he.symm

/-- For orthogonal `O`, the target is a centered probability law with identity second
moment matrix. All these moments are finite by `orientedCubeLaw_integrable`. -/
theorem orientedCubeLaw_isotropic {O : Mat n} (ho : O.transpose * O = 1) :
    IsProbabilityMeasure (orientedCubeLaw O) ∧
    (∫ y, y ∂orientedCubeLaw O) = 0 ∧ cross (orientedCubeLaw O) id id = 1 := by
  let D := Real.sqrt 12 • O
  have hd : IsUnit D.det := by
    rw [show D = Real.sqrt 12 • O from rfl, Matrix.det_smul]
    exact IsUnit.mul (isUnit_iff_ne_zero.mpr (by positivity)) (Matrix.isUnit_det_of_left_inverse ho)
  let A := D.toLinearEquiv' (D.invertibleOfIsUnitDet hd)
  have hmap : orientedCubeLaw O = (uniform (cube n)).map A := by
    have he : (fun x => Real.sqrt 12 • O.mulVec x) = ⇑A := by
      funext x
      change Real.sqrt 12 • O.mulVec x = D.mulVec x
      rw [show D = Real.sqrt 12 • O from rfl, Matrix.smul_mulVec]
    rw [orientedCubeLaw, he]
  have hA := uniform_linear A (cube n)
  rw [hmap]
  refine ⟨(Measure.isProbabilityMeasure_map_iff hA.measurable.aemeasurable).mpr
    (cube_body n).prob, ?_, ?_⟩
  · rw [integral_map (f := fun y => y) hA.measurable.aemeasurable
      continuous_id.aestronglyMeasurable]
    exact cube_linear_mean A.toLinearMap
  · rw [hA.map_eq]
    change cov (A '' cube n) = 1
    have hM : LinearMap.toMatrix' A.toLinearMap = D := D.toMatrix'_mulVecLin
    have hDD : D * D.transpose = (12 : ℝ) • (1 : Mat n) := by
      rw [show D = Real.sqrt 12 • O from rfl, Matrix.transpose_smul, Matrix.smul_mul,
        Matrix.mul_smul, mul_eq_one_comm.mp ho, smul_smul, Real.mul_self_sqrt (by norm_num)]
    rw [cov_linear A (cube_body n).compact, hM, cov_cube, Matrix.mul_smul, mul_one,
      Matrix.smul_mul, hDD, smul_smul]
    norm_num

end Zonotope
