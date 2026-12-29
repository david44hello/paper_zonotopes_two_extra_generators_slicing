-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.PettyFinite
public import Zonotope.PettySupport

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

variable {n : ℕ} {K : Set (Vec n)}

namespace Petty

/-- Use one net for both estimates. Its weighted zonotope has the exact
finite-law volume and lies between the two centroid body dilates. -/
theorem estimate (hK : Body K) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    (1 - ε) ^ n * volume.real (centroid (powerNorm 1) K) ≤
      2 ^ n / (n.factorial : ℝ) * ((∫ X : Fin n → Vec n, |detCols X| ∂Samples K n) + ε) ∧
    2 ^ n / (n.factorial : ℝ) * ((∫ X : Fin n → Vec n, |detCols X| ∂Samples K n) - ε) ≤
      (1 + ε) ^ n * volume.real (centroid (powerNorm 1) K) := by
  let _ := hK.prob
  obtain ⟨r, hr, hmin⟩ := moment_lower hK
  obtain ⟨s, hs, hsupport⟩ := support_approx hK (mul_pos hε hr)
  obtain ⟨d, hd, hdet⟩ := determinant_approx hK hε
  obtain ⟨m, a, q, hq, ha, hclose⟩ := rounding hK (lt_min hs hd)
  have hu := hsupport a q hq ha (fun x hx => (lt_min_iff.mp (hclose x hx)).1)
  have hv := hdet a q hq ha (fun x hx => (lt_min_iff.mp (hclose x hx)).2)
  let ν := (uniform K).map q
  have hb := volume_compare ν a hε hε' (moment_compare ν a hε hmin hu)
  rw [finite_law a ν] at hb
  rw [Real.dist_eq, abs_le] at hv
  have hp : 0 ≤ 2 ^ n / (n.factorial : ℝ) := by positivity
  constructor
  · refine hb.1.trans (mul_le_mul_of_nonneg_left ?_ hp)
    exact sub_le_iff_le_add'.mp hv.2
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hp) hb.2
    rw [sub_eq_add_neg]
    exact le_sub_iff_add_le'.mp hv.1

private theorem squeeze {V c D : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 →
      (1 - ε) ^ n * V ≤ c * (D + ε) ∧ c * (D - ε) ≤ (1 + ε) ^ n * V) :
    V = c * D := by
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (1 - ε) ^ n * V ≤ c * (D + ε) ∧ c * (D - ε) ≤ (1 + ε) ^ n * V := by
    have hlt : Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)
    filter_upwards [self_mem_nhdsWithin, hlt] with ε hp hε using h ε hp hε
  have lim (f : ℝ → ℝ) (hf : Continuous f) : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    (hf.tendsto 0).mono_left nhdsWithin_le_nhds
  apply le_antisymm
  · simpa using le_of_tendsto_of_tendsto
      (lim (fun ε => (1 - ε) ^ n * V) (by fun_prop))
      (lim (fun ε => c * (D + ε)) (by fun_prop)) (he.mono fun _ h => h.1)
  · simpa using le_of_tendsto_of_tendsto
      (lim (fun ε => c * (D - ε)) (by fun_prop))
      (lim (fun ε => (1 + ε) ^ n * V) (by fun_prop)) (he.mono fun _ h => h.2)

end Petty

/-- Petty's volume formula for the L¹ centroid body of a uniform body. -/
theorem petty (hK : Body K) :
    volume.real (centroid (powerNorm 1) K) =
      2 ^ n / (n.factorial : ℝ) * (∫ X : Fin n → Vec n, |detCols X| ∂Samples K n) :=
  Petty.squeeze (n := n) fun _ hε hε' => Petty.estimate hK hε hε'

end Zonotope
