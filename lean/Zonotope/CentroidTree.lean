-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Random
public import Zonotope.Norms
public import Zonotope.Support
public import Zonotope.Direct
public import Zonotope.Dual

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

variable {n D : ℕ} {K : Set (Vec n)} {E : LawNorm}

namespace Centroid

def scales (f : Set (Vec n) → ℝ) : Prop :=
  ∀ (A : Vec n ≃ₗ[ℝ] Vec n), f (A '' cube n) = |LinearMap.det A.toLinearMap| * f (cube n)

def along (f : Set (Vec n) → ℝ) : Prop :=
  ∀ {K : Set (Vec n)} {d β l r}, Slide K d β l r →
    ConvexOn ℝ (Icc l r) (fun t => f (shear d β t '' K))

def strictly (f : Set (Vec n) → ℝ) : Prop :=
  ∀ {K : Set (Vec n)} {d β l r}, Slide K d β l r →
    StrictConvexOn ℝ (Icc l r) (fun t => f (shear d β t '' K))

variable {f : Set (Vec n) → ℝ}

theorem equality (hs : scales f) (hp : Parallel K) : f K = f (cube n) * volume.real K := by
  obtain ⟨A,rfl⟩ := hp
  rw [hs A, volume_linear A (cube_body n).compact, volume_cube, mul_one, mul_comm]

theorem compare (h : Reduces D K) (hs : scales f) (hc : along f) :
    f K ≤ f (cube n) * volume.real K ∧
    (strictly f → (f K = f (cube n) * volume.real K ↔ Parallel K)) := by
  induction h with
  | leaf _ hp => exact ⟨(equality hs hp).le, fun _ => ⟨fun _ => hp,equality hs⟩⟩
  | @node K D d β l r s _ _ il ir =>
    obtain ⟨a,b,ha,hb,hab,ht⟩ := weights s.left s.right
    have hlr := s.left.trans s.right
    have bound := add_le_add (mul_le_mul_of_nonneg_left il.1 ha.le)
      (mul_le_mul_of_nonneg_left ir.1 hb.le)
    rw [s.speed.volume_real,s.speed.volume_real,← add_mul,hab,one_mul] at bound
    have h0 : shear d β 0 '' K = K := by simp [show shear d β 0 = id from funext (shear_zero_param _ _)]
    constructor
    · have hmid := (hc s).2 (left_mem_Icc.mpr hlr.le) (right_mem_Icc.mpr hlr.le) ha.le hb.le hab
      simp only [smul_eq_mul,ht,h0] at hmid
      exact hmid.trans bound
    · intro hst
      have hmid := (hst s).2 (left_mem_Icc.mpr hlr.le) (right_mem_Icc.mpr hlr.le)
        hlr.ne ha hb hab
      simp only [smul_eq_mul,ht,h0] at hmid
      exact ⟨fun h => ((hmid.trans_le bound).ne h).elim,equality hs⟩

theorem direct_compare (h : Reduces D K) (he : Admissible E) :
    ratio E K ≤ ratio E (cube n) ∧
      (StrictNorm E → (ratio E K = ratio E (cube n) ↔ Parallel K)) := by
  let v (K : Set (Vec n)) := volume.real (centroid E K)
  have hs : scales v := by
    intro A
    unfold v
    rw [centroid_linear,volume_linear _ (centroid_body he (cube_body n)).compact]
  obtain ⟨hle,heq⟩ := compare h hs (fun s => s.directConvex he)
  simp only [ratio,volume_cube,div_one,div_le_iff₀ h.body.pos,div_eq_iff h.body.pos.ne']
  exact ⟨hle,fun ht => heq (fun s => s.directStrict he ht)⟩

theorem dual_compare (h : Reduces D K) (he : Admissible E) :
    productRatio E (cube n) ≤ productRatio E K ∧
      ((StrictNorm E ∨ E = powerNorm 1) →
        (productRatio E K = productRatio E (cube n) ↔ Parallel K)) := by
  let v (K : Set (Vec n)) := (volume.real (polarAt (centroid E K) 0))⁻¹
  have hs : scales v := by
    intro A
    have hp := Random.volume_polarAt_linear A (centroid E (cube n)) 0
    rw [map_zero] at hp
    unfold v
    rw [centroid_linear,hp,mul_inv,inv_inv]
  have ha : along v := by
    intro L d β l r s
    exact (s.dual he (supp_polarFunction he) (polar_centroid he) evalNorm_power_one).1
  have ht (ht : StrictNorm E ∨ E = powerNorm 1) : strictly v := by
    intro L d β l r s
    exact (s.dual he (supp_polarFunction he) (polar_centroid he) evalNorm_power_one).2 ht
  obtain ⟨hle,heq⟩ := compare h hs ha
  have pos (L : Set (Vec n)) (hL : Body L) : 0 < volume.real (polarAt (centroid E L) 0) := by
    rw [polar_centroid he hL]
    exact (supp_polarFunction he hL).volume_pos
  have hp := pos K h.body
  have hq := pos _ (cube_body n)
  unfold v at hle heq
  simp only [productRatio,volume_cube,one_mul]
  rw [inv_eq_one_div,inv_eq_one_div,div_mul_eq_mul_div,one_mul,
    div_le_div_iff₀ hp hq,one_mul] at hle
  refine ⟨hle,fun hx => ?_⟩
  have he' := heq (ht hx)
  rw [inv_eq_one_div,inv_eq_one_div,div_mul_eq_mul_div,one_mul,
    div_eq_div_iff hp.ne' hq.ne',one_mul,eq_comm] at he'
  exact he'

end Centroid

theorem general_centroid_of_tree (h : Reduces D K) (he : Admissible E) :
    CentroidComparison K E ∧ (StrictNorm E → CentroidEquality K E) := by
  obtain ⟨hd,hd'⟩ := Centroid.direct_compare h he
  obtain ⟨hp,hp'⟩ := Centroid.dual_compare h he
  exact ⟨⟨hd,hp⟩,fun ht => ⟨hd' ht,hp' (Or.inl ht)⟩⟩

theorem maximum_centroid_of_tree (h : Reduces D K) :
    CentroidComparison K maxNorm ∧ ratio maxNorm K = 1 := by
  refine ⟨(general_centroid_of_tree h admissible_max).1,?_⟩
  rw [ratio, centroid_max h.body,div_self h.body.pos.ne']

end Zonotope
