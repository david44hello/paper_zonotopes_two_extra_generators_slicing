-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.PettySupport

@[expose] public section
noncomputable section

open Set
namespace Zonotope
namespace Polygon

/-!
# Symmetric planar polygons

Follow the upper boundary from left to right. Each edge adds the absolute
projection of its half-vector to the support function, after centering at
the midpoint of the two endpoints of the chain.
-/

private theorem dot_two (u v : Vec 2) :
    dotProduct u v = u 0 * v 0 + u 1 * v 1 := by
  simp [dotProduct, Fin.sum_univ_two]

/-- Highest point of the finite set on a given vertical line. -/
private def TopAt (s : Finset (Vec 2)) (p : Vec 2) : Prop :=
  ∀ x ∈ s, x 0 = p 0 → x 1 ≤ p 1

private theorem exists_top (s : Finset (Vec 2)) {v : Vec 2} (hv : v ∈ s) :
    ∃ p ∈ s, p 0 = v 0 ∧ TopAt s p := by
  let t := s.filter fun x => x 0 = v 0
  obtain ⟨p, hp, hmax⟩ := t.exists_max_image (fun x => x 1)
    ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
  obtain ⟨hps, hpv⟩ := Finset.mem_filter.mp hp
  exact ⟨p, hps, hpv, fun x hx hxp =>
    hmax x (Finset.mem_filter.mpr ⟨hx, hxp.trans hpv⟩)⟩

/-- From the leftmost upper vertex take a step of maximal slope. The
line through the two vertices lies above every point of the finite set. -/
private theorem next_vertex {s : Finset (Vec 2)} {p q : Vec 2}
    (hmin : ∀ x ∈ s, p 0 ≤ x 0) (hp : TopAt s p)
    (hq : q ∈ s) (hpq : p 0 < q 0) :
    ∃ r ∈ s, p 0 < r 0 ∧
      ∀ x ∈ s, (x 1 - p 1) * (r 0 - p 0) ≤ (r 1 - p 1) * (x 0 - p 0) := by
  let t := s.filter fun x => p 0 < x 0
  obtain ⟨r, hr, hmax⟩ := t.exists_max_image (fun x => (x 1 - p 1) / (x 0 - p 0))
    ⟨q, Finset.mem_filter.mpr ⟨hq, hpq⟩⟩
  obtain ⟨hrs, hpr⟩ := Finset.mem_filter.mp hr
  refine ⟨r, hrs, hpr, fun x hx => ?_⟩
  rcases (hmin x hx).eq_or_lt with he | hlt
  · rw [← he, sub_self, mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hp x hx he.symm))
      (sub_nonneg.mpr hpr.le)
  · exact (div_le_div_iff₀ (sub_pos.mpr hlt) (sub_pos.mpr hpr)).mp
      (hmax x (Finset.mem_filter.mpr ⟨hx, hlt⟩))

private theorem projected_slope {u p r x : Vec 2} (hu : 0 ≤ u 1)
    (h : (x 1 - p 1) * (r 0 - p 0) ≤ (r 1 - p 1) * (x 0 - p 0)) :
    (dotProduct u x - dotProduct u p) * (r 0 - p 0) ≤
      (dotProduct u r - dotProduct u p) * (x 0 - p 0) := by
  simp only [dot_two]
  linear_combination mul_le_mul_of_nonneg_left h hu

/-- Before the next vertex, a bound at both endpoints suffices. -/
private theorem before_step {u p r x : Vec 2} {b : ℝ}
    (hpr : p 0 < r 0) (hpx : p 0 ≤ x 0) (hxr : x 0 ≤ r 0)
    (h : (dotProduct u x - dotProduct u p) * (r 0 - p 0) ≤
      (dotProduct u r - dotProduct u p) * (x 0 - p 0))
    (hp : dotProduct u p ≤ b) (hr : dotProduct u r ≤ b) :
    dotProduct u x ≤ b := by
  apply (sub_le_sub_iff_right (dotProduct u p)).mp
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hpr)
  exact h.trans (mul_le_mul (sub_le_sub hr le_rfl) (sub_le_sub hxr le_rfl)
    (sub_nonneg.mpr hpx) (sub_nonneg.mpr hp))

/-- If the projection falls along the step, all later points project
at most as high as its right endpoint. -/
private theorem after_step {u p r x : Vec 2}
    (hpr : p 0 < r 0) (hrx : r 0 ≤ x 0)
    (h : (dotProduct u x - dotProduct u p) * (r 0 - p 0) ≤
      (dotProduct u r - dotProduct u p) * (x 0 - p 0))
    (hrp : dotProduct u r ≤ dotProduct u p) :
    dotProduct u x ≤ dotProduct u r := by
  apply (sub_le_sub_iff_right (dotProduct u p)).mp
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hpr)
  exact h.trans (mul_le_mul_of_nonpos_left (sub_le_sub hrx le_rfl)
    (sub_nonpos.mpr hrp))

/-- Change the center from the midpoint of `r,q` to that of `p,q`
and add the absolute contribution of the half-edge. -/
private theorem center_step {p r q a b : ℝ}
    (hr : r ≤ (r + q) / 2 + a) (hfall : r ≤ p → (r + q) / 2 + a ≤ r) :
    (p ≤ b ∧ (r + q) / 2 + a ≤ b) ↔
      (p + q) / 2 + (|(1 / 2 : ℝ) * (r - p)| + a) ≤ b := by
  rcases le_total p r with h | h
  · rw [abs_of_nonneg (show 0 ≤ (1 / 2 : ℝ) * (r - p) by linarith)]
    constructor
    · rintro ⟨-, ha⟩
      linarith
    · intro hb
      constructor <;> linarith
  · have ha := hfall h
    rw [abs_of_nonpos (show (1 / 2 : ℝ) * (r - p) ≤ 0 by linarith)]
    constructor
    · rintro ⟨hp, -⟩
      linarith
    · intro hb
      constructor <;> linarith

private def Chain (s : Finset (Vec 2)) (p q : Vec 2) : Prop :=
  ∃ m, ∃ a : Fin m → Vec 2, ∀ u : Vec 2, 0 ≤ u 1 → ∀ b : ℝ,
    (∀ x ∈ s, dotProduct u x ≤ b) ↔
      (dotProduct u p + dotProduct u q) / 2 + ∑ i, |dotProduct u (a i)| ≤ b

/-- If the extreme abscissas agree, the upper chain is a single point. -/
private theorem chain_point {s : Finset (Vec 2)} {p q : Vec 2}
    (hp : p ∈ s) (htp : TopAt s p) (hq : q ∈ s) (htq : TopAt s q)
    (hmin : ∀ x ∈ s, p 0 ≤ x 0) (hmax : ∀ x ∈ s, x 0 ≤ q 0)
    (he : p 0 = q 0) : Chain s p q := by
  have he' : p 1 = q 1 := le_antisymm (htq p hp he) (htp q hq he.symm)
  refine ⟨0, Fin.elim0, fun u hu b => ?_⟩
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, dot_two, ← he, ← he']
  constructor
  · intro h
    linarith only [h p hp]
  · intro hb x hx
    have hex := le_antisymm ((hmax x hx).trans_eq he.symm) (hmin x hx)
    rw [hex]
    linarith only [hb, mul_le_mul_of_nonneg_left (htp x hx hex) hu]

/-- Prepend the edge from `p` to `r` to the chain on the right. -/
private theorem chain_step {s t : Finset (Vec 2)} {p r q : Vec 2}
    (hp : p ∈ s) (hr : r ∈ s) (hmin : ∀ x ∈ s, p 0 ≤ x 0)
    (hpr : p 0 < r 0)
    (hslope : ∀ x ∈ s, (x 1 - p 1) * (r 0 - p 0) ≤ (r 1 - p 1) * (x 0 - p 0))
    (ht : ∀ x, x ∈ t ↔ x ∈ s ∧ r 0 ≤ x 0)
    (hchain : Chain t r q) : Chain s p q := by
  obtain ⟨m, a, ha⟩ := hchain
  refine ⟨m + 1, Fin.cons ((1 / 2 : ℝ) • (r - p)) a, fun u hu b => ?_⟩
  have hrt : r ∈ t := (ht r).mpr ⟨hr, le_rfl⟩
  have hsplit : (∀ x ∈ s, dotProduct u x ≤ b) ↔
      dotProduct u p ≤ b ∧ (∀ x ∈ t, dotProduct u x ≤ b) := by
    constructor
    · exact fun h => ⟨h p hp, fun x hx => h x ((ht x).mp hx).1⟩
    · rintro ⟨hp', ht'⟩ x hx
      rcases le_total (r 0) (x 0) with h | h
      · exact ht' x ((ht x).mpr ⟨hx, h⟩)
      · exact before_step hpr (hmin x hx) h (projected_slope hu (hslope x hx)) hp' (ht' r hrt)
  rw [hsplit, ha u hu b, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, dotProduct_smul, smul_eq_mul, dotProduct_sub]
  apply center_step
  · exact ((ha u hu _).mpr le_rfl) r hrt
  · intro hrp
    refine (ha u hu _).mp fun x hx => ?_
    obtain ⟨hxs, hrx⟩ := (ht x).mp hx
    exact after_step hpr hrx (projected_slope hu (hslope x hxs)) hrp

/-- The upper support bounds of any finite planar set are those of a
translated sum of segments. No assumption of general position is needed. -/
private theorem upper_chain (s : Finset (Vec 2)) (p q : Vec 2)
    (hp : p ∈ s) (htp : TopAt s p) (hq : q ∈ s) (htq : TopAt s q)
    (hmin : ∀ x ∈ s, p 0 ≤ x 0) (hmax : ∀ x ∈ s, x 0 ≤ q 0) :
    Chain s p q := by
  induction s using Finset.strongInductionOn generalizing p with
  | _ s ih =>
    rcases (hmin q hq).eq_or_lt with he | hlt
    · exact chain_point hp htp hq htq hmin hmax he
    obtain ⟨r, hr, hpr, hslope⟩ := next_vertex hmin htp hq hlt
    let t := s.filter fun x => r 0 ≤ x 0
    have ht (x : Vec 2) : x ∈ t ↔ x ∈ s ∧ r 0 ≤ x 0 := Finset.mem_filter
    have hsub : t ⊂ s := by
      refine ⟨fun x hx => ((ht x).mp hx).1, fun h => ?_⟩
      exact hpr.not_ge ((ht p).mp (h hp)).2
    have htr : TopAt t r := by
      intro x hx he
      have h := hslope x ((ht x).mp hx).1
      rw [he] at h
      exact (sub_le_sub_iff_right (p 1)).mp (le_of_mul_le_mul_right h (sub_pos.mpr hpr))
    apply chain_step hp hr hmin hpr hslope ht
    exact ih t hsub r ((ht r).mpr ⟨hr, le_rfl⟩) htr ((ht q).mpr ⟨hq, hmax r hr⟩)
      (fun x hx => htq x ((ht x).mp hx).1)
      (fun x hx => ((ht x).mp hx).2)
      (fun x hx => hmax x ((ht x).mp hx).1)

/-- For a symmetric vertex set the endpoints of the upper chain lie
above opposite abscissas. Their midpoint lies on the nonnegative vertical ray. -/
private theorem symmetric_chain (s : Finset (Vec 2)) (hne : s.Nonempty)
    (hs : ∀ x ∈ s, -x ∈ s) :
    ∃ p q : Vec 2, Chain s p q ∧ p 0 + q 0 = 0 ∧ 0 ≤ p 1 + q 1 := by
  obtain ⟨v, hv, hmin⟩ := s.exists_min_image (fun x => x 0) hne
  obtain ⟨p, hp, hpv, htp⟩ := exists_top s hv
  obtain ⟨q, hq, hqp, htq⟩ := exists_top s (hs p hp)
  have hpx (x) (hx : x ∈ s) : p 0 ≤ x 0 := hpv.trans_le (hmin x hx)
  have hxq (x) (hx : x ∈ s) : x 0 ≤ q 0 := by
    rw [hqp, Pi.neg_apply]
    exact le_neg.mpr (hpx (-x) (hs x hx))
  refine ⟨p, q, upper_chain s p q hp htp hq htq hpx hxq, ?_, ?_⟩
  · rw [hqp, Pi.neg_apply, add_neg_cancel]
  · have h := htq (-p) (hs p hp) hqp.symm
    rw [Pi.neg_apply] at h
    linarith

private theorem vertical_term {p q : Vec 2} (hx : p 0 + q 0 = 0) (hy : 0 ≤ p 1 + q 1)
    {u : Vec 2} (hu : 0 ≤ u 1) :
    |dotProduct u ((1 / 2 : ℝ) • (p + q))| =
      (dotProduct u p + dotProduct u q) / 2 := by
  have h : 0 ≤ dotProduct u (p + q) := by
    rw [dot_two, Pi.add_apply, Pi.add_apply, hx, mul_zero, zero_add]
    exact mul_nonneg hu hy
  rw [dotProduct_smul, smul_eq_mul, abs_of_nonneg (mul_nonneg (by norm_num) h),
    dotProduct_add]
  ring

/-- For symmetric data, every directional upper bound can be tested
against a single finite sum of absolute projections. -/
theorem support_bounds (s : Finset (Vec 2)) (hne : s.Nonempty)
    (hs : ∀ x ∈ s, -x ∈ s) :
    ∃ m, ∃ a : Fin m → Vec 2, ∀ (u : Vec 2) (b : ℝ),
      (∀ x ∈ s, dotProduct u x ≤ b) ↔ ∑ i, |dotProduct u (a i)| ≤ b := by
  obtain ⟨p, q, ⟨m, a, ha⟩, hx, hy⟩ := symmetric_chain s hne hs
  let v : Fin (m + 1) → Vec 2 := Fin.cons ((1 / 2 : ℝ) • (p + q)) a
  have hupper (u : Vec 2) (hu : 0 ≤ u 1) (b : ℝ) :
      (∀ x ∈ s, dotProduct u x ≤ b) ↔ ∑ i, |dotProduct u (v i)| ≤ b := by
    rw [Fin.sum_univ_succ]
    simp only [v, Fin.cons_zero, Fin.cons_succ, vertical_term hx hy hu]
    exact ha u hu b
  refine ⟨m + 1, v, fun u b => ?_⟩
  rcases le_total 0 (u 1) with hu | hu
  · exact hupper u hu b
  have hneg : (∀ x ∈ s, dotProduct u x ≤ b) ↔ (∀ x ∈ s, dotProduct (-u) x ≤ b) := by
    constructor <;> intro h x hxs <;>
      simpa only [neg_dotProduct, dotProduct_neg, neg_neg] using h (-x) (hs x hxs)
  rw [hneg, hupper (-u) (neg_nonneg.mpr hu) b]
  simp only [neg_dotProduct, abs_neg]

/-- Adjoining the negatives makes the finite presentation symmetric
without changing its convex hull. -/
private theorem symmetric_vertices {K : Set (Vec 2)}
    (hs : ∀ x, x ∈ K ↔ -x ∈ K) (hne : K.Nonempty)
    (hp : ∃ s : Finset (Vec 2), K = convexHull ℝ (s : Set (Vec 2))) :
    ∃ t : Finset (Vec 2), K = convexHull ℝ (t : Set (Vec 2)) ∧
      t.Nonempty ∧ ∀ x ∈ t, -x ∈ t := by
  classical
  obtain ⟨s, rfl⟩ := hp
  let t := s ∪ s.image Neg.neg
  have ht (x : Vec 2) : x ∈ t ↔ x ∈ s ∨ -x ∈ s := by
    simp [t, neg_eq_iff_eq_neg]
  have hst : (s : Set (Vec 2)) ⊆ t := fun x hx => (ht x).mpr (.inl hx)
  refine ⟨t, Subset.antisymm (convexHull_mono hst) ?_, ?_, ?_⟩
  · apply convexHull_min _ (convex_convexHull ℝ _)
    intro x hx
    rcases (ht x).mp hx with h | h
    · exact subset_convexHull ℝ _ h
    · exact (hs x).mpr (subset_convexHull ℝ _ h)
  · obtain ⟨v, hv⟩ := convexHull_nonempty_iff.mp hne
    exact ⟨v, hst hv⟩
  · intro x hx
    rw [ht, neg_neg]
    exact ((ht x).mp hx).symm

end Polygon

/-- The example following Corollary 3.2. Every nonempty origin-symmetric
planar convex polygon is a zonotope, including a segment or a singleton. -/
theorem polygon_zone (K : Set (Vec 2)) (hs : ∀ x, x ∈ K ↔ -x ∈ K) (hne : K.Nonempty)
    (hp : ∃ s : Finset (Vec 2), K = convexHull ℝ (s : Set (Vec 2))) :
    ∃ m, ∃ a : Fin m → Vec 2, K = zone a := by
  obtain ⟨s, rfl, hn, hsym⟩ := Polygon.symmetric_vertices hs hne hp
  obtain ⟨m, a, ha⟩ := Polygon.support_bounds s hn hsym
  refine ⟨m, a, Subset.antisymm (convexHull_min ?_ (Zono.convex a)) ?_⟩
  · intro x hx
    exact Petty.mem_zone.mpr fun u => ((ha u _).mpr le_rfl) x hx
  · intro x hx
    by_contra h
    obtain ⟨g, b, hlt, hgt⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ _) (s.finite_toSet.isCompact_convexHull ℝ).isClosed h
    obtain ⟨u, hu⟩ := (dotProductEquiv ℝ (Fin 2)).surjective g.toLinearMap
    have he (y : Vec 2) : dotProduct u y = g y := DFunLike.congr_fun hu y
    have hb : ∀ y ∈ s, dotProduct u y ≤ b := by
      intro y hy
      rw [he]
      exact (hlt y (subset_convexHull ℝ _ hy)).le
    have hle := (Petty.mem_zone.mp hx u).trans ((ha u b).mp hb)
    rw [he] at hle
    exact hgt.not_ge hle

end Zonotope
