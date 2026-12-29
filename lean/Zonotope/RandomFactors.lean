-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.RandomGeometry
public import Zonotope.Rebase
public import Zonotope.Sharp
public import Zonotope.Volumes

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

namespace Random

variable {n N : ℕ}

/-- Common properties used for both direct and reciprocal volume. -/
structure Factor (f : Set (Vec n) → ℝ) : Prop where
  nonneg : ∀ D, 0 ≤ f D
  pos : ∀ {D}, IsCompact D → Convex ℝ D → (0 < f D ↔ (interior D).Nonempty)
  linear : ∀ (A : Vec n ≃ₗ[ℝ] Vec n) {D}, IsCompact D →
    f (A '' D) = |LinearMap.det A.toLinearMap| * f D
  cont : ∀ {N : ℕ} {C : Set (Vec N)}, TestSet n C →
    Continuous (fun X : Fin N → Vec n => f (imageBody X C))
  rankOne : ∀ {N : ℕ} {C : Set (Vec N)}, TestSet n C →
    ∀ (X : Vec N →ₗ[ℝ] Vec n) (b : Vec N →ₗ[ℝ] ℝ) (d : Vec n),
    ConvexOn ℝ univ (fun t : ℝ => f ((fun c => X c + (t * b c) • d) '' C))

theorem volume_factor : Factor (n := n) volume.real where
  nonneg _ := measureReal_nonneg
  pos := volume_pos_iff
  linear A := volume_linear A
  cont hC := continuous_volume_imageBody hC.1 hC.2.1
  rankOne hC := convexOn_volume_linear_image _ hC.1 hC.2.1

theorem reciprocal_factor (hMR : Published.MeyerReisner) (hn : 1 ≤ n) :
    Factor (n := n) reciprocal where
  nonneg := reciprocal_nonneg
  pos hc _ := reciprocal_pos_iff hc
  linear A {D} _ := reciprocal_linear A D
  cont := continuous_reciprocal_imageBody
  rankOne {N} {C} hC := by
    have hne : C.Nonempty := by
      apply Set.ne_empty_iff_nonempty.mp
      intro h
      have hd := hC.2.2
      rw [h, vectorSpan_empty, finrank_bot] at hd
      omega
    exact polar_shadow hMR hn hC.1 hC.2.1 hne

variable {f : Set (Vec n) → ℝ} {K : Set (Vec n)} {C : Set (Vec N)}
  {d : Vec n} {β : Vec n → ℝ} {l r a b : ℝ}

def coordinate (f : Set (Vec n) → ℝ) (C : Set (Vec N)) (K : Set (Vec n))
    (X : Fin N → Vec n) := f (imageBody X C) / volume.real K

lemma Factor.coordinate_nonneg (hf : Factor f) (C : Set (Vec N)) (K : Set (Vec n))
    (X : Fin N → Vec n) : 0 ≤ coordinate f C K X :=
  div_nonneg (hf.nonneg _) measureReal_nonneg

lemma Factor.coordinate_cont (hf : Factor f) (hC : TestSet n C) (K : Set (Vec n)) :
    Continuous (coordinate f C K) := (hf.cont hC).div_const _

lemma Factor.coordinate_linear (hf : Factor f) (hC : TestSet n C) (hK : Body K)
    (A : Vec n ≃ₗ[ℝ] Vec n) (X : Fin N → Vec n) :
    coordinate f C (A '' K) (A ∘ X) = coordinate f C K X := by
  rw [coordinate, coordinate, imageBody_linear, hf.linear A (compact_imageBody hC.1 X),
    volume_linear A hK.compact, mul_div_mul_left _ _ (abs_ne_zero.mpr A.isUnit_det'.ne_zero)]

lemma imageBody_shear (C : Set (Vec N)) (d : Vec n) (β : Vec n → ℝ)
    (X : Fin N → Vec n) (t : ℝ) :
    imageBody (shear d β t ∘ X) C =
      (fun c => Fintype.linearCombination ℝ X c +
        (t * Fintype.linearCombination ℝ (β ∘ X) c) • d) '' C := by
  unfold imageBody
  congr 1
  funext c
  simp only [Function.comp_apply, shear, smul_add, Finset.sum_add_distrib,
    Fintype.linearCombination_apply, smul_eq_mul, smul_smul, Finset.mul_sum, Finset.sum_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm]

/-- At fixed columns the normalized volume coordinate is convex along a slide.
The base volume is identical at the two endpoints. -/
lemma Factor.coordinate_slide (hf : Factor f) (hC : TestSet n C) (s : Slide K d β l r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (ht : a*l + b*r = 0)
    (X : Fin N → Vec n) :
    coordinate f C K X ≤
      a * coordinate f C (shear d β l '' K) (shear d β l ∘ X) +
      b * coordinate f C (shear d β r '' K) (shear d β r ∘ X) := by
  have hc : ConvexOn ℝ univ (fun t => f (imageBody (shear d β t ∘ X) C)) := by
    simp_rw [imageBody_shear]
    exact hf.rankOne hC _ _ _
  have h := hc.2 (mem_univ l) (mem_univ r) ha hb hab
  have hz : shear d β 0 ∘ X = X := by ext; simp [shear]
  simp only [smul_eq_mul, ht, hz] at h
  rw [coordinate, coordinate, coordinate, s.speed.volume_real, s.speed.volume_real,
    ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right h s.base.pos.le

end Random

end Zonotope
