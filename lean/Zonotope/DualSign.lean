-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

namespace Dual

variable {n : ℕ} {K : Set (Vec n)} {d : Vec n} {β : Vec n → ℝ}

/-- The scalar random variable on the original body for a normalized direction. -/
def form (β : Vec n → ℝ) (t : ℝ) (u : Vec n) (x : Vec n) : ℝ :=
  dotProduct u x + t * β x

theorem continuous_form (hβ : Continuous β) (t : ℝ) (u : Vec n) :
    Continuous (form β t u) :=
  (continuous_const.dotProduct continuous_id).add (continuous_const.mul hβ)

/-- A moving point cannot lie on the line through the origin in direction
`d`. Its transverse component lets us prescribe a second dot product. -/
theorem normalized_at (hβ : Speed K d β) {x : Vec n} (hx : β x ≠ 0) (c : ℝ) :
    ∃ u, dotProduct u d = 1 ∧ dotProduct u x = c := by
  have hd : dotProduct d d ≠ 0 := mt dotProduct_self_eq_zero.mp hβ.ne
  let w := (dotProduct d d)⁻¹ • d
  have hw : dotProduct w d = 1 := by
    dsimp only [w]
    rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hd]
  let t := dotProduct x d / dotProduct d d
  let y := x - t • d
  have hyd : dotProduct y d = 0 := by
    dsimp only [y, t]
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hd, sub_self]
  have hy : y ≠ 0 := by
    intro he
    have h : β y = β x := by
      dsimp only [y]
      rw [sub_eq_add_neg, ← neg_smul, hβ.inv]
    rw [he, hβ.zero.self_of_nhds] at h
    exact hx h.symm
  have hyx : dotProduct y x ≠ 0 := by
    intro h
    apply hy
    apply dotProduct_self_eq_zero.mp
    change dotProduct y (x - t • d) = 0
    rw [dotProduct_sub, dotProduct_smul, hyd, smul_zero, h, sub_zero]
  refine ⟨w + ((c - dotProduct w x) / dotProduct y x) • y, ?_, ?_⟩
  · rw [add_dotProduct, hw, smul_dotProduct, hyd, smul_zero, add_zero]
  · rw [add_dotProduct, smul_dotProduct _ y x, smul_eq_mul, div_mul_cancel₀ _ hyx]
    ring

private theorem centered_mul_neg {a b : ℝ} (h : a - b ≠ 0) :
    (a - (a + b) / 2) * (b - (a + b) / 2) < 0 := by
  nlinarith [sq_pos_of_ne_zero h]

/-- Subtract a multiple of `d` from `u - v` to center the two evaluations
at zero, preserving their nonzero difference. -/
private theorem opposite_direction {u v : Vec n} (hu : dotProduct u d = 1)
    (hv : dotProduct v d = 1) (hne : u ≠ v) :
    ∃ q, dotProduct u q * dotProduct v q < 0 := by
  let w := u - v
  have h : dotProduct u w - dotProduct v w ≠ 0 := by
    rw [← sub_dotProduct]
    exact mt dotProduct_self_eq_zero.mp (sub_ne_zero.mpr hne)
  refine ⟨w - ((dotProduct u w + dotProduct v w) / 2) • d, ?_⟩
  rw [dotProduct_sub u w, dotProduct_sub v w, dotProduct_smul, dotProduct_smul,
    hu, hv, smul_eq_mul, mul_one]
  exact centered_mul_neg h

/-- Scale the separating direction into the open zero region of the speed. -/
theorem opposite_of_ne (hK : Body K) (hβ : Speed K d β) (s t : ℝ) {u v : Vec n}
    (hu : dotProduct u d = 1) (hv : dotProduct v d = 1) (hne : u ≠ v) :
    ∃ x ∈ interior K, form β s u x * form β t v x < 0 := by
  obtain ⟨q, hq⟩ := opposite_direction hu hv hne
  have ht : Tendsto (fun a : ℝ => a • q) (𝓝[≠] 0) (𝓝 (0 : Vec n)) := by
    have hc : Continuous (fun a : ℝ => a • q) := continuous_id.smul continuous_const
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hi : ∀ᶠ x in 𝓝 (0 : Vec n), x ∈ interior K := isOpen_interior.mem_nhds hK.full
  obtain ⟨a, ⟨haK, haβ⟩, ha⟩ := ((ht.eventually (hi.and hβ.zero)).and self_mem_nhdsWithin).exists
  refine ⟨a • q, haK, ?_⟩
  simp only [form, haβ, mul_zero, add_zero, dotProduct_smul, smul_eq_mul]
  rw [mul_mul_mul_comm]
  exact mul_neg_of_pos_of_neg (mul_self_pos.mpr ha) hq

/-- Select the midpoint of the open slab at a moving point. This handles
the partner `v = u`, while other partners separate near the origin. -/
theorem exists_opposite (hK : Body K) (hβ : Speed K d β) {s t : ℝ} (hst : s ≠ t) :
    ∃ u, dotProduct u d = 1 ∧ ∀ v, dotProduct v d = 1 →
      ∃ x ∈ interior K, form β s u x * form β t v x < 0 := by
  obtain ⟨x, hx, hmove⟩ := hβ.moves
  obtain ⟨u, hu, hux⟩ := normalized_at hβ hmove (-((s * β x + t * β x) / 2))
  refine ⟨u, hu, fun v hv => ?_⟩
  rcases eq_or_ne u v with rfl | hne
  · refine ⟨x, hx, ?_⟩
    have h : s * β x - t * β x ≠ 0 := by
      rw [← sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr hst) hmove
    simp only [form, hux, neg_add_eq_sub]
    exact centered_mul_neg h
  · exact opposite_of_ne hK hβ s t hu hv hne

end Dual
end Zonotope
