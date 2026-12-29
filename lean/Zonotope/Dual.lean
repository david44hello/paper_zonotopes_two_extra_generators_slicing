-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.Basic
public import Zonotope.CentroidDefs
public import Zonotope.DualNorm
public import Zonotope.DualSign
public import Zonotope.PolarBody
public import Zonotope.Shears

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

variable {n : ℕ} {K : Set (Vec n)} {d : Vec n} {β : Vec n → ℝ} {l r : ℝ} {E : LawNorm}

namespace Dual

/-- On the normalized hyperplane, pulling the projection back along the
shear gives the original projection plus the speed times the parameter. -/
theorem supp_shear (hβ : Speed K d β) (E : LawNorm) (t : ℝ) {u : Vec n}
    (hu : dotProduct u d = 1) :
    supp E (shear d β t '' K) u = evalNorm E K (form β t u) := by
  have hp := hβ.measurePreserving_shear_uniform t K
  have hc : Continuous (fun x : Vec n => |dotProduct u x|) :=
    (continuous_const.dotProduct continuous_id).abs
  unfold supp evalNorm
  rw [← hp.map_eq, Measure.map_map hc.measurable hp.measurable]
  simp only [Function.comp_def, shear, dotProduct_add, dotProduct_smul, hu,
    smul_eq_mul, mul_one, form]

variable {t₀ t₁ a b : ℝ}

/-- The random variable inside the norm is jointly linear in direction and time. -/
theorem supp_mix (hβ : Speed K d β) (E : LawNorm) (t₀ t₁ : ℝ) (hab : a + b = 1)
    {u v : Vec n} (hu : dotProduct u d = 1) (hv : dotProduct v d = 1) :
    supp E (shear d β (a * t₀ + b * t₁) '' K) (a • u + b • v) =
      evalNorm E K (a • form β t₀ u + b • form β t₁ v) := by
  have hdir : dotProduct (a • u + b • v) d = 1 := by
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hu, hv, mul_one, hab]
  rw [supp_shear hβ E _ hdir]
  apply congrArg (evalNorm E K)
  funext x
  simp only [form, Pi.add_apply, Pi.smul_apply, add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

/-- Convexity in the two normalized directions and times. -/
theorem supp_le (hK : Body K) (hβ : Speed K d β) (h : Admissible E)
    (t₀ t₁ : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (u v : Vec n) (hu : dotProduct u d = 1) (hv : dotProduct v d = 1) :
    supp E (shear d β (a * t₀ + b * t₁) '' K) (a • u + b • v) ≤
      a * supp E (shear d β t₀ '' K) u + b * supp E (shear d β t₁ '' K) v := by
  rw [supp_mix hβ E t₀ t₁ hab hu hv, supp_shear hβ E t₀ hu, supp_shear hβ E t₁ hv]
  have hf := continuous_form hβ.cont t₀ u
  have hg := continuous_form hβ.cont t₁ v
  have hle := h.triangle hK _ _ (hf.const_smul a) (hg.const_smul b)
  rwa [h.hom hK _ hf, h.hom hK _ hg, abs_of_pos ha, abs_of_pos hb] at hle

/-- A single direction giving strict inequality against every normalized partner. -/
theorem exists_supp_lt (hK : Body K) (hβ : Speed K d β) (h : Admissible E)
    (hL1 : ∀ {K : Set (Vec n)}, Body K → ∀ {f : Vec n → ℝ}, Continuous f →
      evalNorm (powerNorm 1) K f = ∫ x, |f x| ∂uniform K)
    (hcase : StrictNorm E ∨ E = powerNorm 1)
    (ht : t₀ ≠ t₁) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    ∃ u, dotProduct u d = 1 ∧ ∀ v, dotProduct v d = 1 →
      supp E (shear d β (a * t₀ + b * t₁) '' K) (a • u + b • v) <
        a * supp E (shear d β t₀ '' K) u + b * supp E (shear d β t₁ '' K) v := by
  obtain ⟨u, hu, hall⟩ := exists_opposite hK hβ ht
  refine ⟨u, hu, fun v hv => ?_⟩
  obtain ⟨x, hx, hopp⟩ := hall v hv
  rw [supp_mix hβ E t₀ t₁ hab hu hv, supp_shear hβ E t₀ hu, supp_shear hβ E t₁ hv]
  exact h.smul_add_lt_of_opposite hL1 hcase hK (continuous_form hβ.cont t₀ u)
    (continuous_form hβ.cont t₁ v) (interior_subset hx) hopp ha hb

end Dual

/-- Theorem 6.1, convexity of the reciprocal polar volume along a slide. -/
theorem Slide.dualConvex (s : Slide K d β l r) (h : Admissible E)
    (hpolar : ∀ {K : Set (Vec n)}, Body K → PolarFunction (supp E K))
    (hunit : ∀ {K : Set (Vec n)}, Body K → polarAt (centroid E K) 0 = P (supp E K)) :
    DualConvex E K d β l r := by
  refine convexOn_iff_forall_pos.mpr ⟨convex_Icc _ _, ?_⟩
  intro t₀ ht₀ t₁ ht₁ a b ha hb hab
  have h₀ := s.body t₀ ht₀
  have h₁ := s.body t₁ ht₁
  have hm := s.body _ (convex_Icc l r ht₀ ht₁ ha.le hb.le hab)
  simp only [smul_eq_mul] at hm ⊢
  rw [hunit hm, hunit h₀, hunit h₁]
  exact polarBody_reciprocal_le s.speed.ne ha hb hab (hpolar h₀) (hpolar h₁) (hpolar hm)
    (Dual.supp_le s.base s.speed h t₀ t₁ ha hb hab)

/-- Theorem 6.1, strict convexity for a strictly convex norm or L1. -/
theorem Slide.dualStrict (s : Slide K d β l r) (h : Admissible E)
    (hpolar : ∀ {K : Set (Vec n)}, Body K → PolarFunction (supp E K))
    (hunit : ∀ {K : Set (Vec n)}, Body K → polarAt (centroid E K) 0 = P (supp E K))
    (hL1 : ∀ {K : Set (Vec n)}, Body K → ∀ {f : Vec n → ℝ}, Continuous f →
      evalNorm (powerNorm 1) K f = ∫ x, |f x| ∂uniform K)
    (hcase : StrictNorm E ∨ E = powerNorm 1) :
    DualStrict E K d β l r := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro t₀ ht₀ t₁ ht₁ ht a b ha hb hab
  have h₀ := s.body t₀ ht₀
  have h₁ := s.body t₁ ht₁
  have hm := s.body _ (convex_Icc l r ht₀ ht₁ ha.le hb.le hab)
  simp only [smul_eq_mul] at hm ⊢
  rw [hunit hm, hunit h₀, hunit h₁]
  exact polarBody_reciprocal_lt s.speed.ne ha hb hab (hpolar h₀) (hpolar h₁) (hpolar hm)
    (Dual.supp_le s.base s.speed h t₀ t₁ ha hb hab)
    (Dual.exists_supp_lt s.base s.speed h hL1 hcase ht ha hb hab)

/-- Both polar conclusions of Theorem 6.1 for a single slide. -/
theorem Slide.dual (s : Slide K d β l r) (h : Admissible E)
    (hpolar : ∀ {K : Set (Vec n)}, Body K → PolarFunction (supp E K))
    (hunit : ∀ {K : Set (Vec n)}, Body K → polarAt (centroid E K) 0 = P (supp E K))
    (hL1 : ∀ {K : Set (Vec n)}, Body K → ∀ {f : Vec n → ℝ}, Continuous f →
      evalNorm (powerNorm 1) K f = ∫ x, |f x| ∂uniform K) :
    DualConvex E K d β l r ∧ ((StrictNorm E ∨ E = powerNorm 1) → DualStrict E K d β l r) :=
  ⟨s.dualConvex h hpolar hunit, s.dualStrict h hpolar hunit hL1⟩

end Zonotope
