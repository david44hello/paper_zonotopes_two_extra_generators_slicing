-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.Basic

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

variable {n : ℕ} {K : Set (Vec n)} {E : LawNorm} {f g : Vec n → ℝ}

/-- Midpoint strictness on the unit sphere implies strictness for any
two positive coefficients. Split off the smaller coefficient in both terms. -/
theorem StrictNorm.smul_add_lt_of_unit (hstrict : StrictNorm E) (h : Admissible E)
    (hK : Body K) (hf : Continuous f) (hg : Continuous g)
    (hf₁ : evalNorm E K f = 1) (hg₁ : evalNorm E K g = 1) (hne : ¬ EqOn f g K)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    evalNorm E K (a • f + b • g) < a + b := by
  let c := min a b
  have hc : 0 < c := lt_min ha hb
  have hca : 0 ≤ a - c := sub_nonneg.mpr (min_le_left _ _)
  have hcb : 0 ≤ b - c := sub_nonneg.mpr (min_le_right _ _)
  have he : a • f + b • g =
      c • (f + g) + ((a - c) • f + (b - c) • g) := by
    rw [smul_add, sub_smul, sub_smul]
    abel
  have hF : Continuous ((a - c) • f) := continuous_const.smul hf
  have hG : Continuous ((b - c) • g) := continuous_const.smul hg
  have hs := mul_lt_mul_of_pos_left (hstrict hK f g hf hg hf₁ hg₁ hne) hc
  rw [he]
  refine lt_of_le_of_lt (h.triangle hK _ _ (continuous_const.smul (hf.add hg))
    (hF.add hG)) ?_
  refine lt_of_le_of_lt (add_le_add le_rfl (h.triangle hK _ _ hF hG)) ?_
  rw [h.hom hK _ (hf.add hg), h.hom hK _ hf, h.hom hK _ hg,
    abs_of_pos hc, abs_of_nonneg hca, abs_of_nonneg hcb, hf₁, hg₁]
  linarith

/-- Strict triangle inequality for two functions of positive norm whose
positive multiples never agree on the body. -/
theorem StrictNorm.triangle_lt (hstrict : StrictNorm E) (h : Admissible E)
    (hK : Body K) (hf : Continuous f) (hg : Continuous g)
    (hfpos : 0 < evalNorm E K f) (hgpos : 0 < evalNorm E K g)
    (hne : ∀ a b : ℝ, 0 < a → 0 < b → ¬ EqOn (a • f) (b • g) K) :
    evalNorm E K (f + g) < evalNorm E K f + evalNorm E K g := by
  have hf₁ : evalNorm E K ((evalNorm E K f)⁻¹ • f) = 1 := by
    rw [h.hom hK f hf, abs_of_pos (inv_pos.mpr hfpos), inv_mul_cancel₀ hfpos.ne']
  have hg₁ : evalNorm E K ((evalNorm E K g)⁻¹ • g) = 1 := by
    rw [h.hom hK g hg, abs_of_pos (inv_pos.mpr hgpos), inv_mul_cancel₀ hgpos.ne']
  have hs := hstrict.smul_add_lt_of_unit h hK (hf.const_smul (evalNorm E K f)⁻¹)
    (hg.const_smul (evalNorm E K g)⁻¹) hf₁ hg₁
    (hne _ _ (inv_pos.mpr hfpos) (inv_pos.mpr hgpos)) hfpos hgpos
  rwa [smul_inv_smul₀ hfpos.ne', smul_inv_smul₀ hgpos.ne'] at hs

private theorem dual_eval_pos (h : Admissible E) (hK : Body K) (hf : Continuous f)
    {x : Vec n} (hx : x ∈ K) (hfx : f x ≠ 0) : 0 < evalNorm E K f := by
  refine (h.nonneg hK _ hf).lt_of_ne fun he => hfx ?_
  exact (h.sep hK _ hf).mp he.symm x hx

private theorem dual_abs_add_lt {u v : ℝ} (huv : u * v < 0) :
    |u + v| < |u| + |v| := by
  rcases mul_neg_iff.mp huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [abs_of_pos hu, abs_of_neg hv, abs_lt]
    constructor <;> linarith
  · rw [abs_of_neg hu, abs_of_pos hv, abs_lt]
    constructor <;> linarith

/-- In the L1 case the triangle defect is itself the norm of a nonnegative
continuous function. Separation detects strictness at a single point. -/
private theorem dual_L1_triangle_lt (h : Admissible (powerNorm 1))
    (hL1 : ∀ {K : Set (Vec n)}, Body K → ∀ {f : Vec n → ℝ}, Continuous f →
      evalNorm (powerNorm 1) K f = ∫ x, |f x| ∂uniform K)
    (hK : Body K) (hf : Continuous f) (hg : Continuous g)
    {x : Vec n} (hx : x ∈ K) (hopp : f x * g x < 0) :
    evalNorm (powerNorm 1) K (f + g) <
      evalNorm (powerNorm 1) K f + evalNorm (powerNorm 1) K g := by
  let δ := fun y => |f y| + |g y| - |(f + g) y|
  have hδ : Continuous δ := (hf.abs.add hg.abs).sub (hf.add hg).abs
  have hn (y) : |δ y| = |f y| + |g y| - |(f + g) y| :=
    abs_of_nonneg (sub_nonneg.mpr (abs_add_le (f y) (g y)))
  have hp := dual_eval_pos h hK hδ hx (sub_pos.mpr (dual_abs_add_lt hopp)).ne'
  have hi {F : Vec n → ℝ} (hF : Continuous F) : Integrable (fun y => |F y|) (uniform K) :=
    Integrable.smul_measure (hF.abs.continuousOn.integrableOn_compact hK.compact)
      (ENNReal.inv_ne_top.mpr hK.mass.ne')
  rw [hL1 hK hδ] at hp
  simp_rw [hn] at hp
  have hsum : Integrable (fun y => |f y| + |g y|) (uniform K) := (hi hf).add (hi hg)
  rw [integral_sub hsum (hi (hf.add hg)), integral_add (hi hf) (hi hg)] at hp
  rw [hL1 hK (hf.add hg), hL1 hK hf, hL1 hK hg]
  exact sub_pos.mp hp

private theorem dual_smul_opp {u v a b : ℝ} (huv : u * v < 0) (ha : 0 < a) (hb : 0 < b) :
    a * u * (b * v) < 0 := by
  rw [mul_mul_mul_comm]
  exact mul_neg_of_pos_of_neg (mul_pos ha hb) huv

/-- The same opposite-sign witness works for a strictly convex norm and for L1. -/
theorem Admissible.triangle_lt_of_opposite (h : Admissible E)
    (hL1 : ∀ {K : Set (Vec n)}, Body K → ∀ {f : Vec n → ℝ}, Continuous f →
      evalNorm (powerNorm 1) K f = ∫ x, |f x| ∂uniform K)
    (hcase : StrictNorm E ∨ E = powerNorm 1)
    (hK : Body K) (hf : Continuous f) (hg : Continuous g)
    {x : Vec n} (hx : x ∈ K) (hopp : f x * g x < 0) :
    evalNorm E K (f + g) < evalNorm E K f + evalNorm E K g := by
  rcases hcase with hs | rfl
  · have hf0 : f x ≠ 0 := left_ne_zero_of_mul hopp.ne
    have hg0 : g x ≠ 0 := right_ne_zero_of_mul hopp.ne
    refine hs.triangle_lt h hK hf hg (dual_eval_pos h hK hf hx hf0)
      (dual_eval_pos h hK hg hx hg0) ?_
    intro a b ha hb he
    have hneg : (a • f) x * (b • g) x < 0 := dual_smul_opp hopp ha hb
    rw [he hx] at hneg
    exact (mul_self_nonneg _).not_gt hneg
  · exact dual_L1_triangle_lt h hL1 hK hf hg hx hopp

/-- Positive rescaling preserves the opposite signs. -/
theorem Admissible.smul_add_lt_of_opposite (h : Admissible E)
    (hL1 : ∀ {K : Set (Vec n)}, Body K → ∀ {f : Vec n → ℝ}, Continuous f →
      evalNorm (powerNorm 1) K f = ∫ x, |f x| ∂uniform K)
    (hcase : StrictNorm E ∨ E = powerNorm 1)
    (hK : Body K) (hf : Continuous f) (hg : Continuous g)
    {x : Vec n} (hx : x ∈ K) (hopp : f x * g x < 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    evalNorm E K (a • f + b • g) < a * evalNorm E K f + b * evalNorm E K g := by
  have hs := h.triangle_lt_of_opposite hL1 hcase hK (hf.const_smul a) (hg.const_smul b)
    hx (dual_smul_opp hopp ha hb)
  rwa [h.hom hK _ hf, h.hom hK _ hg, abs_of_pos ha, abs_of_pos hb] at hs

end Zonotope
