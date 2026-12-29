-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.CapDefs

@[expose] public section
noncomputable section

open Set
namespace Zonotope

namespace Cap
namespace IVT

/-- At an end of the overlap, at least one fraction takes its endpoint
value. The other fraction cannot take the same value. -/
theorem edge_lt {F G : ℝ → ℝ} {l r m n x y : ℝ}
    (hl : F l = 0) (hn : G n = 1)
    (hF : MapsTo F (Ioo l r) (Ioo 0 1)) (hG : MapsTo G (Ioo m n) (Ioo 0 1))
    (hx : x ∈ Ico l r) (hy : y ∈ Ioc m n) (he : x = l ∨ y = n) :
    F x < G y := by
  rcases hx.1.eq_or_lt with h | h
  · rw [← h, hl]
    rcases hy.2.eq_or_lt with h' | h'
    · rw [h', hn]
      exact zero_lt_one
    · exact (hG ⟨hy.1, h'⟩).1
  · rw [he.resolve_left h.ne', hn]
    exact (hF ⟨h, hx.2⟩).2

/-- Scaling a half-volume inequality by the common fraction gives a lower
bound for that half's contribution to the total volume. -/
theorem part_le {a b u s U S p : ℝ}
    (hu : 0 < u) (hs : 0 < s) (hU : 0 < U) (hp : 0 < p)
    (hD : 0 < a * U⁻¹ + b * S⁻¹) (hr : u / U = s / S)
    (h : p⁻¹ ≤ a * u⁻¹ + b * s⁻¹) :
    (u / U) / (a * U⁻¹ + b * S⁻¹) ≤ p := by
  rw [div_le_iff₀' hD, ← div_le_iff₀ hp, div_eq_mul_inv (u / U) p]
  refine (mul_le_mul_of_nonneg_left h (div_pos hu hU).le).trans_eq ?_
  rw [mul_add, mul_left_comm _ a, mul_left_comm _ b,
    div_mul_eq_mul_div, mul_inv_cancel₀ hu.ne', one_div, hr,
    div_mul_eq_mul_div, mul_inv_cancel₀ hs.ne', one_div]

end IVT

/-- Move the two centers in opposite directions while preserving their
weighted sum, until their half-volume fractions agree. -/
theorem balance {n : ℕ} {K L : Set (Vec n)} {x y d : Vec n} {a b : ℝ}
    (hK : Bracket K x d) (hL : Bracket L y d) (ha : 0 < a) (hb : 0 < b) :
    ∃ r q : ℝ, a * r + b * q = 0 ∧ linePoint x d r ∈ interior K ∧
      linePoint y d q ∈ interior L ∧
      fraction K (linePoint x d r) d = fraction L (linePoint y d q) d := by
  obtain ⟨l, r, F, hl, hr, hFc, hFl, hFr, hFx⟩ := hK
  obtain ⟨u, v, G, hu, hv, hGc, hGu, hGv, hGy⟩ := hL
  have hF : MapsTo F (Ioo l r) (Ioo 0 1) := fun t ht => (hFx t ht).2.2
  have hG : MapsTo G (Ioo u v) (Ioo 0 1) := fun t ht => (hGy t ht).2.2
  let f : ℝ → ℝ := fun t => b * t
  let g : ℝ → ℝ := fun t => a * (-t)
  have hf : StrictMono f := fun _ _ h => mul_lt_mul_of_pos_left h hb
  have hg : StrictAnti g := fun _ _ h => mul_lt_mul_of_pos_left (neg_lt_neg h) ha
  -- Intersect the parameter intervals for the two chords.
  let lo := max (l / b) (-(v / a))
  let hi := min (r / b) (-(u / a))
  have hneg : lo < 0 := max_lt (div_neg_of_neg_of_pos hl hb) (neg_neg_of_pos (div_pos hv ha))
  have hpos : 0 < hi := lt_min (div_pos hr hb) (neg_pos.mpr (div_neg_of_neg_of_pos hu ha))
  have hlt := hneg.trans hpos
  have hfl : l ≤ f lo := (div_le_iff₀' hb).mp (le_max_left _ _)
  have hfr : f hi ≤ r := (le_div_iff₀' hb).mp (min_le_left _ _)
  have hgu : u ≤ g hi := (div_le_iff₀' ha).mp (le_neg.mp (min_le_right _ _))
  have hgv : g lo ≤ v := (le_div_iff₀' ha).mp (neg_le.mp (le_max_right _ _))
  have hlo : F (f lo) < G (g lo) := by
    refine IVT.edge_lt hFl hGv hF hG ⟨hfl, (hf hlt).trans_le hfr⟩
      ⟨hgu.trans_lt (hg hlt), hgv⟩ ?_
    rcases max_choice (l / b) (-(v / a)) with h | h
    · left
      rw [show lo = l / b from h]
      exact mul_div_cancel₀ _ hb.ne'
    · right
      rw [show lo = -(v / a) from h]
      simp only [g, neg_neg, mul_div_cancel₀ _ ha.ne']
  have hhi : G (g hi) < F (f hi) := by
    refine IVT.edge_lt hGu hFr hG hF ⟨hgu, (hg hlt).trans_le hgv⟩
      ⟨hfl.trans_lt (hf hlt), hfr⟩ ?_
    rcases min_choice (r / b) (-(u / a)) with h | h
    · right
      rw [show hi = r / b from h]
      exact mul_div_cancel₀ _ hb.ne'
    · left
      rw [show hi = -(u / a) from h]
      simp only [g, neg_neg, mul_div_cancel₀ _ ha.ne']
  have hfc : Continuous f := continuous_const.mul continuous_id
  have hgc : Continuous g := continuous_const.mul continuous_id.neg
  have hc : ContinuousOn (fun t => F (f t) - G (g t)) (Icc lo hi) :=
    (hFc.comp hfc.continuousOn (hf.monotone.mapsTo_Icc.mono_right (Icc_subset_Icc hfl hfr))).sub
      (hGc.comp hgc.continuousOn (hg.antitone.mapsTo_Icc.mono_right (Icc_subset_Icc hgu hgv)))
  obtain ⟨t, ht, he⟩ := intermediate_value_Ioo hlt.le hc
    (mem_Ioo.mpr ⟨sub_neg.mpr hlo, sub_pos.mpr hhi⟩)
  obtain ⟨hx, hfx, _⟩ := hFx (f t) (Ioo_subset_Ioo hfl hfr (hf.mapsTo_Ioo ht))
  obtain ⟨hy, hgy, _⟩ := hGy (g t) (Ioo_subset_Ioo hgu hgv (hg.mapsTo_Ioo ht))
  refine ⟨f t, g t, ?_, hx, hy, hfx.symm.trans ((sub_eq_zero.mp he).trans hgy)⟩
  dsimp only [f, g]
  ring

/-- Combine the two reciprocal bounds when the half-volume fractions agree. -/
theorem add_halves {a b u v s t p q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (hs : 0 < s) (ht : 0 < t) (hp : 0 < p) (hq : 0 < q)
    (hr : u / (u + v) = s / (s + t))
    (h1 : p⁻¹ ≤ a * u⁻¹ + b * s⁻¹) (h2 : q⁻¹ ≤ a * v⁻¹ + b * t⁻¹) :
    (p + q)⁻¹ ≤ a * (u + v)⁻¹ + b * (s + t)⁻¹ := by
  have hU := add_pos hu hv
  have hS := add_pos hs ht
  have hD := add_pos (mul_pos ha (inv_pos.mpr hU)) (mul_pos hb (inv_pos.mpr hS))
  have hr' : v / (u + v) = t / (s + t) := by
    apply add_left_cancel (a := u / (u + v))
    rw [← add_div, div_self hU.ne', hr, ← add_div, div_self hS.ne']
  have h := add_le_add (IVT.part_le hu hs hU hp hD hr h1)
    (IVT.part_le hv ht hU hq hD hr' h2)
  rw [← add_div, ← add_div, div_self hU.ne', one_div] at h
  exact (inv_le_comm₀ (add_pos hp hq) hD).mpr h

end Cap

end Zonotope
