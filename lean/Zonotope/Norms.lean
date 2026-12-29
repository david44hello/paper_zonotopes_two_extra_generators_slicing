-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.Basic

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

variable {n : ℕ} {K : Set (Vec n)} {f g : Vec n → ℝ}

/-- Continuity promotes uniform almost everywhere equality to equality even at
boundary points, since the interior of a body is dense in it. -/
private theorem eqOn_of_uniform_ae (hK : Body K) (hf : Continuous f) (hg : Continuous g)
    (h : f =ᵐ[uniform K] g) : EqOn f g K := by
  have hc : (volume K)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hK.compact.measure_lt_top.ne
  rw [uniform, Measure.ae_ennreal_smul_measure_eq hc] at h
  apply Measure.eqOn_of_ae_eq h hf.continuousOn hg.continuousOn
  rw [hK.convex.closure_interior_eq_closure_of_nonempty_interior ⟨_, hK.full⟩]
  exact subset_closure

private theorem memLp_uniform (hK : Body K) (hf : Continuous f) (q : ℝ≥0∞) :
    MemLp f q (uniform K) := by
  have := hK.prob
  obtain ⟨x, _, hx⟩ := hK.compact.exists_isMaxOn
    ⟨_, interior_subset hK.full⟩ hf.norm.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable ‖f x‖ (hK.ae.mono fun _ hy => hx hy)

private theorem evalNorm_power {p : ℝ} (hp : 0 < p) (hf : Continuous f) :
    evalNorm (powerNorm p) K f = (∫ x, |f x| ^ p ∂uniform K) ^ p⁻¹ := by
  have hc : Continuous (fun t : ℝ => t ^ p) :=
    continuous_id.rpow_const (fun _ => Or.inr hp.le)
  rw [evalNorm, powerNorm, integral_map hf.abs.aemeasurable hc.aestronglyMeasurable]

private theorem power_eq_lpNorm {p : ℝ} (hp : 0 < p) (hf : Continuous f) :
    evalNorm (powerNorm p) K f = lpNorm f (ENNReal.ofReal p) (uniform K) := by
  rw [evalNorm_power hp hf, lpNorm_eq_integral_norm_rpow_toReal
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  simp only [Real.norm_eq_abs]

theorem evalNorm_power_one (hK : Body K) {f : Vec n → ℝ} (hf : Continuous f) :
    evalNorm (powerNorm 1) K f = ∫ x, |f x| ∂uniform K := by
  rw [power_eq_lpNorm one_pos hf, ENNReal.ofReal_one,
    lpNorm_one_eq_integral_norm (memLp_uniform hK hf 1).aestronglyMeasurable]
  simp only [Real.norm_eq_abs]

theorem admissible_power {p : ℝ} (hp : 1 ≤ p) : Admissible (powerNorm p) := by
  have hp₀ := zero_lt_one.trans_le hp
  constructor
  · intro n K hK f hf
    rw [power_eq_lpNorm hp₀ hf]
    exact lpNorm_nonneg
  · intro n K hK f hf
    rw [power_eq_lpNorm hp₀ hf,
      lpNorm_eq_zero (memLp_uniform hK hf _) (ENNReal.ofReal_pos.mpr hp₀).ne']
    exact ⟨fun h x hx => eqOn_of_uniform_ae hK hf continuous_zero h hx,
      fun h => hK.ae.mono fun x hx => h x hx⟩
  · intro n K hK f hf a
    rw [power_eq_lpNorm hp₀ (hf.const_smul a), power_eq_lpNorm hp₀ hf,
      lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs]
  · intro n K hK f g hf hg
    rw [power_eq_lpNorm hp₀ (hf.add hg), power_eq_lpNorm hp₀ hf, power_eq_lpNorm hp₀ hg]
    exact lpNorm_add_le (memLp_uniform hK hf _) (by simpa using ENNReal.ofReal_le_ofReal hp)

/-- The comparison for unequal absolute values is strict by convexity on
the nonnegative half-line. Distinct arguments with equal absolute
values are opposites. -/
private theorem abs_rpow_mid_lt {p : ℝ} (hp : 1 < p) {x y : ℝ} (hne : x ≠ y) :
    |(x + y) / 2| ^ p < (|x| ^ p + |y| ^ p) / 2 := by
  have hp₀ := zero_lt_one.trans hp
  by_cases ha : |x| = |y|
  · have hxy := (abs_eq_abs.mp ha).resolve_left hne
    have hy : y ≠ 0 := by
      rintro rfl
      exact hne (by simpa using hxy)
    rw [ha, hxy, neg_add_cancel, zero_div, abs_zero, Real.zero_rpow hp₀.ne']
    exact div_pos (add_pos (Real.rpow_pos_of_pos (abs_pos.mpr hy) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hy) _)) two_pos
  · have h := (strictConvexOn_rpow hp).2 (mem_Ici.mpr (abs_nonneg x))
      (mem_Ici.mpr (abs_nonneg y)) ha (half_pos one_pos) (half_pos one_pos)
      (add_halves (1 : ℝ))
    simp only [smul_eq_mul, one_div, inv_mul_eq_div, ← add_div] at h
    apply lt_of_le_of_lt _ h
    apply Real.rpow_le_rpow (abs_nonneg _) _ hp₀.le
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) two_pos.le

private theorem integral_abs_pow_eq_one {p : ℝ} (hp : 0 < p)
    (hf : Continuous f) (h : evalNorm (powerNorm p) K f = 1) :
    (∫ x, |f x| ^ p ∂uniform K) = 1 := by
  rw [evalNorm_power hp hf] at h
  have h₀ : 0 ≤ ∫ x, |f x| ^ p ∂uniform K :=
    integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  rw [← Real.rpow_inv_rpow h₀ hp.ne', h, Real.one_rpow]

private theorem uniform_integral_lt (hK : Body K) (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ x, f x ≤ g x) (hne : ¬ EqOn f g K) :
    (∫ x, f x ∂uniform K) < ∫ x, g x ∂uniform K := by
  have hfi := memLp_one_iff_integrable.mp (memLp_uniform hK hf 1)
  have hgi := memLp_one_iff_integrable.mp (memLp_uniform hK hg 1)
  refine lt_of_le_of_ne (integral_mono hfi hgi hle) fun he => hne ?_
  exact eqOn_of_uniform_ae hK hf hg
    ((integral_eq_iff_of_ae_le hfi hgi (Eventually.of_forall hle)).mp he)

private theorem integral_midpoint_lt_one {p : ℝ} (hp : 1 < p) (hK : Body K)
    (hf : Continuous f) (hg : Continuous g)
    (hf₁ : evalNorm (powerNorm p) K f = 1) (hg₁ : evalNorm (powerNorm p) K g = 1)
    (hne : ¬ EqOn f g K) :
    (∫ x, |(f x + g x) / 2| ^ p ∂uniform K) < 1 := by
  have hp₀ := zero_lt_one.trans hp
  have hf' := hf.abs.rpow_const (p := p) (fun _ => Or.inr hp₀.le)
  have hg' := hg.abs.rpow_const (p := p) (fun _ => Or.inr hp₀.le)
  calc
    _ < ∫ x, (|f x| ^ p + |g x| ^ p) / 2 ∂uniform K := by
      refine uniform_integral_lt hK
        (((hf.add hg).div_const 2).abs.rpow_const (fun _ => Or.inr hp₀.le))
        ((hf'.add hg').div_const 2) ?_ ?_
      · intro x
        by_cases he : f x = g x
        · simp only [he, add_self_div_two, le_refl]
        · exact (abs_rpow_mid_lt hp he).le
      · intro he
        apply hne
        intro x hx
        by_contra h
        exact (abs_rpow_mid_lt hp h).ne (he hx)
    _ = 1 := by
      rw [integral_div, integral_add (memLp_one_iff_integrable.mp (memLp_uniform hK hf' 1))
        (memLp_one_iff_integrable.mp (memLp_uniform hK hg' 1)),
        integral_abs_pow_eq_one hp₀ hf hf₁, integral_abs_pow_eq_one hp₀ hg hg₁, add_self_div_two]

theorem strict_power {p : ℝ} (hp : 1 < p) : StrictNorm (powerNorm p) := by
  intro n K hK f g hf hg hf₁ hg₁ hne
  have hp₀ := zero_lt_one.trans hp
  have h : evalNorm (powerNorm p) K ((1 / 2 : ℝ) • (f + g)) < 1 := by
    rw [evalNorm_power hp₀ ((hf.add hg).const_smul _)]
    simp only [Pi.smul_apply, smul_eq_mul, one_div, inv_mul_eq_div, Pi.add_apply]
    exact Real.rpow_lt_one (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _)
      (integral_midpoint_lt_one hp hK hf hg hf₁ hg₁ hne) (inv_pos.mpr hp₀)
  rw [(admissible_power hp.le).hom hK _ (hf.add hg), abs_of_pos (half_pos one_pos)] at h
  linarith only [h]

/-- For continuous functions the essential supremum is attained on the body. -/
private theorem evalNorm_max_of_isMaxOn (hK : Body K) (hf : Continuous f)
    {y : Vec n} (hy : y ∈ K) (hmax : IsMaxOn (fun x => |f x|) K y) :
    evalNorm maxNorm K f = |f y| := by
  unfold evalNorm maxNorm
  apply IsLeast.csInf_eq
  constructor
  · exact (ae_map_iff hf.abs.aemeasurable measurableSet_Iic).mpr
      (hK.ae.mono fun _ hx => hmax hx)
  · intro a ha
    have hb : ∀ᵐ x ∂uniform K, |f x| ≤ a := ae_of_ae_map hf.abs.aemeasurable ha
    have he : (fun x => max |f x| a) =ᵐ[uniform K] (fun _ => a) :=
      hb.mono fun _ hx => max_eq_right hx
    exact max_eq_right_iff.mp
      (eqOn_of_uniform_ae hK (hf.abs.max continuous_const) continuous_const he hy)

private theorem evalNorm_max_spec (hK : Body K) (hf : Continuous f) :
    (∃ x ∈ K, evalNorm maxNorm K f = |f x|) ∧
      ∀ x ∈ K, |f x| ≤ evalNorm maxNorm K f := by
  obtain ⟨x, hx, hm⟩ := hK.compact.exists_isMaxOn
    ⟨_, interior_subset hK.full⟩ hf.abs.continuousOn
  rw [evalNorm_max_of_isMaxOn hK hf hx hm]
  exact ⟨⟨x, hx, rfl⟩, isMaxOn_iff.mp hm⟩

theorem admissible_max : Admissible maxNorm := by
  constructor
  · intro n K hK f hf
    obtain ⟨x, _, he⟩ := (evalNorm_max_spec hK hf).1
    exact he.symm ▸ abs_nonneg (f x)
  · intro n K hK f hf
    obtain ⟨⟨x, hx, he⟩, hbound⟩ := evalNorm_max_spec hK hf
    constructor
    · exact fun h y hy => abs_nonpos_iff.mp ((hbound y hy).trans_eq h)
    · intro h
      rw [he, h x hx, abs_zero]
  · intro n K hK f hf a
    obtain ⟨⟨x, hx, he⟩, hb⟩ := evalNorm_max_spec hK hf
    obtain ⟨⟨y, hy, he'⟩, hb'⟩ := evalNorm_max_spec hK (hf.const_smul a)
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul] at he' hb'
    apply le_antisymm
    · rw [he']
      exact mul_le_mul_of_nonneg_left (hb y hy) (abs_nonneg _)
    · rw [he]
      exact hb' x hx
  · intro n K hK f g hf hg
    obtain ⟨x, hx, he⟩ := (evalNorm_max_spec hK (hf.add hg)).1
    rw [he, Pi.add_apply]
    exact (abs_add_le _ _).trans
      (add_le_add ((evalNorm_max_spec hK hf).2 x hx) ((evalNorm_max_spec hK hg).2 x hx))

/-- Symmetry turns the maximum of the absolute value into a supporting
bound in each direction. Separation then recovers the original body. -/
theorem centroid_max (hK : Body K) : centroid maxNorm K = K := by
  have hc (u : Vec n) : Continuous (fun x => dotProduct u x) :=
    (dotProductEquiv ℝ (Fin n) u).continuous_of_finiteDimensional
  apply Subset.antisymm
  · intro y hy
    by_contra hn
    obtain ⟨l, a, hlt, hay⟩ :=
      geometric_hahn_banach_closed_point hK.convex hK.compact.isClosed hn
    obtain ⟨u, hu⟩ := (dotProductEquiv ℝ (Fin n)).surjective l.toLinearMap
    have hd (x : Vec n) : dotProduct u x = l x := DFunLike.congr_fun hu x
    obtain ⟨x, hx, he⟩ := (evalNorm_max_spec hK (hc u)).1
    have h := hy u
    rw [he, hd, hd] at h
    have hneg := hlt (-x) ((hK.symm x).mp hx)
    rw [map_neg] at hneg
    exact (abs_lt.mpr ⟨by simpa using neg_lt_neg hneg, hlt x hx⟩).not_ge
      (hay.le.trans h)
  · intro y hy u
    exact (le_abs_self _).trans ((evalNorm_max_spec hK (hc u)).2 y hy)

end Zonotope
