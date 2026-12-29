-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Basic
public import Zonotope.Shears
public import Zonotope.Moments

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

variable {n m : ℕ} {K : Set (Vec n)} {d : Vec n} {β : Vec n → ℝ} {l r : ℝ}

theorem Speed.volume_real (h : Speed K d β) (t : ℝ) (L : Set (Vec n)) :
    volume.real (shear d β t '' L) = volume.real L := by
  simp [Measure.real, h.volume_shear_image]

theorem Speed.cov_eq (h : Speed K d β) (t : ℝ) :
    cov (shear d β t '' K) = cross (uniform K) (shear d β t) (shear d β t) := by
  ext i j
  exact ((h.measurePreserving_shear_uniform t K).integral_comp
    (h.measurableEmbedding_shear t) (fun y => y i * y j)).symm

/-- The normalized covariance determinant is a quadratic with strictly positive
leading coefficient on the entire family of sheared probability laws. -/
theorem Speed.iso_quadratic (h : Speed K d β) (hK : Body K) :
    ∃ A B : ℝ, 0 < A ∧ ∀ t, iso (shear d β t '' K) = A*t^2 + B*t + iso K := by
  obtain ⟨A, B, ha, he⟩ := hK.det_cross_shear_quadratic h
  have hp := hK.pos
  refine ⟨12^n * A / volume.real K^2, 12^n * B / volume.real K^2, by positivity, fun t => ?_⟩
  rw [iso, h.volume_real, h.cov_eq, he, iso]
  ring

private theorem strict_quad {a b c u v : ℝ} (ha : 0 < a) (hu : u < 0) (hv : 0 < v) :
    c < a*u^2+b*u+c ∨ c < a*v^2+b*v+c := by
  rcases le_total b 0 with h | h
  · left
    exact lt_add_of_pos_left _ (add_pos_of_pos_of_nonneg
      (mul_pos ha (sq_pos_of_ne_zero hu.ne)) (mul_nonneg_of_nonpos_of_nonpos h hu.le))
  · right
    exact lt_add_of_pos_left _ (add_pos_of_pos_of_nonneg
      (mul_pos ha (sq_pos_of_ne_zero hv.ne')) (mul_nonneg h hv.le))

theorem Slide.improvement (h : Slide K d β l r) {u v : ℝ} (hu : u < 0) (hv : 0 < v) :
    iso K < iso (shear d β u '' K) ∨ iso K < iso (shear d β v '' K) := by
  obtain ⟨a,b,ha,e⟩ := h.speed.iso_quadratic h.base
  rw [e u,e v]
  exact strict_quad ha hu hv

theorem Tree.body {P : Set (Vec n) → Prop} {D : ℕ} (h : Tree P D K) : Body K := by
  cases h with
  | leaf hK _ => exact hK
  | node h _ _ => exact h.base

theorem Tree.sharp {D : ℕ} (h : Reduces D K) : Sharp K := by
  induction h with
  | leaf _ hp => exact ⟨(iso_para hp).le, fun _ => hp, iso_para⟩
  | node s _ _ il ir =>
    have hs := s.improvement s.left s.right
    have ht := hs.elim (fun h => h.trans_le il.1) (fun h => h.trans_le ir.1)
    exact ⟨ht.le, fun h => (ht.ne h).elim, iso_para⟩

theorem Lift.improves {a : Fin m → Vec n} (h : Lift a) (hp : ¬ Parallel (zone a)) :
    Improves a := by
  obtain ⟨u,f,l,r,b,s,hb,hzero,he⟩ := h.resolve_left hp
  intro ε hε
  have close : ∀ᶠ t in 𝓝 (0 : ℝ), dist (b t) a < ε := by
    simpa [hzero, Metric.mem_ball] using
      (hb.eventually (Metric.ball_mem_nhds (b 0) hε))
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem close (Icc_mem_nhds s.left s.right))
  have near (t : ℝ) (ht : |t| < δ) :
      dist (b t) a < ε ∧ t ∈ Icc l r :=
    hd (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
  have good (t : ℝ) (ht : |t| < δ) (hi : iso (zone a) < iso (shear u f t '' zone a)) :
      ∃ c, Spanning c ∧ dist c a < ε ∧ iso (zone a) < iso (zone c) := by
    obtain ⟨small,mem⟩ := near t ht
    obtain ⟨span,eq⟩ := he t mem
    exact ⟨b t,span,small,eq.symm ▸ hi⟩
  rcases s.improvement (u := -(δ/2)) (v := δ/2) (by linarith) (by linarith) with h|h
  · exact good _ (by rw [abs_neg, abs_of_pos (by linarith : 0 < δ/2)]; linarith) h
  · exact good _ (by rw [abs_of_pos (by linarith : 0 < δ/2)]; linarith) h

end Zonotope
