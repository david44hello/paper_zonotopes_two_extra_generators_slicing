-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal Matrix
namespace Zonotope

variable {n : ℕ} {K : Set (Vec n)} {d : Vec n} {β : Vec n → ℝ}

/-! ## Positivity of second moments -/

private lemma integrable_uniform_of_continuous (hK : Body K) {f : Vec n → ℝ}
    (hf : Continuous f) : Integrable f (uniform K) := by
  have hvol : 0 < volume K := Measure.measure_pos_of_nonempty_interior _ ⟨0, hK.full⟩
  exact Integrable.smul_measure (hf.continuousOn.integrableOn_compact hK.compact)
    (ENNReal.inv_ne_top.mpr hvol.ne')

private lemma sq_integral_pos (hK : Body K) {f : Vec n → ℝ} (hf : Continuous f)
    {x : Vec n} (hx : x ∈ interior K) (hne : f x ≠ 0) :
    0 < ∫ y, f y ^ 2 ∂uniform K := by
  have hc : Continuous (fun y => f y ^ 2) := hf.pow 2
  apply (integral_pos_iff_support_of_nonneg (fun y => sq_nonneg (f y))
    (integrable_uniform_of_continuous hK hc)).mpr
  rw [uniform, smul_apply, smul_eq_mul,
    Measure.restrict_apply hc.isOpen_support.measurableSet]
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hK.compact.measure_lt_top.ne) ?_
  apply ne_of_gt
  exact Measure.measure_pos_of_mem_nhds _ (inter_mem
    (hc.isOpen_support.mem_nhds (show f x ^ 2 ≠ 0 from pow_ne_zero 2 hne))
    (mem_interior_iff_mem_nhds.mp hx))

private lemma dot_ne_zero_interior (hK : Body K) {F : Vec n → Vec n}
    (heq : ∀ᶠ x in 𝓝 (0 : Vec n), F x = x) {v : Vec n} (hv : v ≠ 0) :
    ∃ x ∈ interior K, F x ⬝ᵥ v ≠ 0 := by
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝[≠] 0) (𝓝 (0 : Vec n)) := by
    have hc : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hi : ∀ᶠ x in 𝓝 (0 : Vec n), x ∈ interior K := isOpen_interior.mem_nhds hK.full
  obtain ⟨t, ⟨htK, he⟩, ht0⟩ := ((ht.eventually (hi.and heq)).and self_mem_nhdsWithin).exists
  refine ⟨t • v, htK, ?_⟩
  rw [he, smul_dotProduct, smul_eq_mul]
  exact mul_ne_zero ht0 (mt dotProduct_self_eq_zero.mp hv)

private lemma integral_dot (hK : Body K) {F : Vec n → Vec n} (hF : Continuous F)
    (v : Vec n) :
    (∫ x, F x ⬝ᵥ v ∂uniform K) = (fun i => ∫ x, F x i ∂uniform K) ⬝ᵥ v := by
  have hint (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable (fun x => F x i * v i) (uniform K) :=
    integrable_uniform_of_continuous hK (((continuous_apply i).comp hF).mul continuous_const)
  simp only [dotProduct, integral_finsetSum _ hint, integral_mul_const]

private lemma cross_quadratic (hK : Body K) {F : Vec n → Vec n} (hF : Continuous F)
    (v : Vec n) :
    v ⬝ᵥ (cross (uniform K) F F *ᵥ v) = ∫ x, (F x ⬝ᵥ v) ^ 2 ∂uniform K := by
  have hrow (i : Fin n) :
      (cross (uniform K) F F *ᵥ v) i = ∫ x, F x i * (F x ⬝ᵥ v) ∂uniform K := by
    have hc : Continuous (fun x => F x i • F x) := ((continuous_apply i).comp hF).smul hF
    simpa only [cross, Matrix.mulVec, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      smul_dotProduct] using (integral_dot hK hc v).symm
  have hc : Continuous (fun x => (F x ⬝ᵥ v) • F x) := (hF.dotProduct continuous_const).smul hF
  rw [dotProduct_comm, show (cross (uniform K) F F *ᵥ v) = _ from funext hrow]
  simpa only [Pi.smul_apply, smul_dotProduct, smul_eq_mul, sq, mul_comm] using
    (integral_dot hK hc v).symm

/-- A continuous map agreeing with the identity near the origin has a
positive definite second moment matrix under the uniform measure. -/
theorem Body.cross_posDef_of_eq_id (hK : Body K) {F : Vec n → Vec n} (hF : Continuous F)
    (heq : ∀ᶠ x in 𝓝 (0 : Vec n), F x = x) : (cross (uniform K) F F).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp [cross, mul_comm]
  intro v hv
  obtain ⟨x, hx, hne⟩ := dot_ne_zero_interior hK heq hv
  rw [star_trivial, cross_quadratic hK hF]
  exact sq_integral_pos hK (hF.dotProduct continuous_const) hx hne

theorem Body.cov_posDef (hK : Body K) : (cov K).PosDef :=
  hK.cross_posDef_of_eq_id continuous_id (Eventually.of_forall fun _ => rfl)

theorem Body.det_cov_pos (hK : Body K) : 0 < (cov K).det :=
  hK.cov_posDef.det_pos

/-! ## A rank-one update along an affine line -/

private lemma det_rank_one {Q : Mat n} (hQ : Q.PosDef) (s : ℝ) (v : Vec n) :
    (Q + Matrix.vecMulVec v (s • v)).det = Q.det * (1 + s * (v ⬝ᵥ Q⁻¹ *ᵥ v)) := by
  rw [Matrix.vecMulVec_eq Unit, Matrix.det_add_replicateCol_mul_replicateRow
    (isUnit_iff_ne_zero.mpr hQ.det_pos.ne'), Matrix.mul_assoc, ← Matrix.replicateCol_mulVec,
    Matrix.det_unique (n := Unit), Matrix.add_apply, Matrix.one_apply_eq,
    Matrix.replicateRow_mul_replicateCol_apply, smul_dotProduct, smul_eq_mul]

private lemma det_rank_one_quadratic {Q : Mat n} (hQ : Q.PosDef) {s : ℝ} (hs : 0 < s)
    (r : Vec n) (hd : d ≠ 0) :
    ∃ A B : ℝ, 0 < A ∧ ∀ t : ℝ,
      (Q + Matrix.vecMulVec (r + t • d) (s • (r + t • d))).det =
        A * t ^ 2 + B * t + (Q + Matrix.vecMulVec r (s • r)).det := by
  have hpos : 0 < d ⬝ᵥ Q⁻¹ *ᵥ d := by
    simpa only [star_trivial] using hQ.inv.dotProduct_mulVec_pos hd
  refine ⟨Q.det * s * (d ⬝ᵥ Q⁻¹ *ᵥ d),
    Q.det * s * (r ⬝ᵥ Q⁻¹ *ᵥ d + d ⬝ᵥ Q⁻¹ *ᵥ r),
    mul_pos (mul_pos hQ.det_pos hs) hpos, fun t => ?_⟩
  simp only [det_rank_one hQ, Matrix.mulVec_add, Matrix.mulVec_smul,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-! ## Projection onto the speed -/

/-- Adding a multiple of the speed to every residual coordinate gives a
rank-one update, since the residuals are orthogonal to the speed. -/
private lemma cross_orthogonal_add (hK : Body K) {R : Vec n → Vec n} (hR : Continuous R)
    (hc : Continuous β) (ho : ∀ i, (∫ x, R x i * β x ∂uniform K) = 0) (v : Vec n) :
    cross (uniform K) (fun x => R x + β x • v) (fun x => R x + β x • v) =
      cross (uniform K) R R + Matrix.vecMulVec v ((∫ x, β x ^ 2 ∂uniform K) • v) := by
  ext i j
  have he (x : Vec n) :
      (R x i + β x * v i) * (R x j + β x * v j) =
        R x i * R x j + (R x i * β x) * v j + (R x j * β x) * v i +
          β x ^ 2 * (v i * v j) := by ring
  simp only [cross, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.add_apply, Matrix.vecMulVec_apply, he]
  rw [integral_add, integral_add, integral_add]
  · simp only [integral_mul_const, ho]
    ring
  all_goals exact integrable_uniform_of_continuous hK (by fun_prop)

private lemma residual_orthogonal (hK : Body K) (hc : Continuous β)
    (hs : 0 < ∫ x, β x ^ 2 ∂uniform K) (i : Fin n) :
    let r := (∫ x, x i * β x ∂uniform K) / (∫ x, β x ^ 2 ∂uniform K)
    (∫ x, (x i - β x * r) * β x ∂uniform K) = 0 := by
  intro r
  have he (x : Vec n) : (x i - β x * r) * β x = x i * β x - β x ^ 2 * r := by ring
  simp_rw [he]
  rw [integral_sub, integral_mul_const]
  · exact sub_eq_zero.mpr (mul_div_cancel₀ _ hs.ne').symm
  all_goals exact integrable_uniform_of_continuous hK (by fun_prop)

/-- The determinant of the sheared second moment matrix is a quadratic with
strictly positive leading coefficient. Projecting the coordinates onto the
speed leaves a fixed residual with positive definite second moment matrix. -/
theorem Body.det_cross_shear_quadratic (hK : Body K) (hβ : Speed K d β) :
    ∃ A B : ℝ, 0 < A ∧ ∀ t : ℝ,
      (cross (uniform K) (shear d β t) (shear d β t)).det =
        A * t ^ 2 + B * t + (cov K).det := by
  let s := ∫ x, β x ^ 2 ∂uniform K
  have hs : 0 < s := by
    obtain ⟨x, hx, hne⟩ := hβ.moves
    exact sq_integral_pos hK hβ.cont hx hne
  let r : Vec n := fun i => (∫ x, x i * β x ∂uniform K) / s
  let R : Vec n → Vec n := fun x => x - β x • r
  have hc : Continuous R := continuous_id.sub (hβ.cont.smul continuous_const)
  have ho : ∀ i, (∫ x, R x i * β x ∂uniform K) = 0 :=
    fun i => residual_orthogonal hK hβ.cont hs i
  let Q := cross (uniform K) R R
  have hQ : Q.PosDef := by
    apply hK.cross_posDef_of_eq_id hc
    filter_upwards [hβ.zero] with x hx
    simp [R, hx]
  have hupdate (t : ℝ) :
      cross (uniform K) (shear d β t) (shear d β t) =
        Q + Matrix.vecMulVec (r + t • d) (s • (r + t • d)) := by
    have he : shear d β t = fun x => R x + β x • (r + t • d) := by
      funext x
      rw [shear, show R x = x - β x • r from rfl, smul_add, smul_smul, mul_comm (β x),
        ← add_assoc, sub_add_cancel]
    rw [he]
    exact cross_orthogonal_add hK hc hβ.cont ho _
  have hzero : cov K = Q + Matrix.vecMulVec r (s • r) := by
    have h0 : shear d β 0 = id := by
      funext x
      simp [shear]
    simpa only [h0, zero_smul, add_zero, cov] using hupdate 0
  obtain ⟨A, B, hA, hdet⟩ := det_rank_one_quadratic hQ hs r hβ.ne
  refine ⟨A, B, hA, fun t => ?_⟩
  rw [hupdate, hzero, hdet]

end Zonotope
