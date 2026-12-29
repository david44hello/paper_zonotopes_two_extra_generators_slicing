-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal Pointwise
namespace Zonotope

variable {n N : ℕ} {D E : Set (Vec n)}

theorem reciprocal_nonneg (D : Set (Vec n)) : 0 ≤ reciprocal D := by
  unfold reciprocal
  split
  · exact inv_nonneg.mpr (Real.iInf_nonneg fun _ => measureReal_nonneg)
  · exact le_rfl

theorem reciprocal_eq_zero_of_empty_interior (hD : ¬ (interior D).Nonempty) :
    reciprocal D = 0 := by
  simp [reciprocal, hD]

open Metric

/-- Testing the polar on coordinate segments in a ball about its center. -/
theorem polarAt_isBounded {z : Vec n} (hz : z ∈ interior D) :
    Bornology.IsBounded (polarAt D z) := by
  obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  refine (isBounded_closedBall (x := (0 : Vec n)) (r := 1 / r)).subset ?_
  intro u hu
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have test (s : ℝ) (hs : |s| ≤ r) : u i * s ≤ 1 := by
    have hm : Pi.single i s + z ∈ closedBall z r := by
      rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_right, Pi.norm_single, Real.norm_eq_abs]
    simpa only [add_sub_cancel_right, dotProduct_single] using hu _ (hb hm)
  rw [Real.norm_eq_abs, le_div_iff₀ hr, ← abs_of_pos hr, ← abs_mul, abs_le]
  constructor
  · have h := test (-r) (by simp [abs_of_pos hr])
    rw [mul_neg] at h
    linarith
  · exact test r (abs_of_pos hr).le

namespace ReciprocalAux

/-- The strict polar of the differences simultaneously controls all choices of center. -/
def StrictPolar (S D : Set (Vec n)) : Prop :=
  ∀ u ∈ S, ∀ x ∈ D, ∀ z ∈ D, dotProduct u (x - z) < 1

lemma tube {S : Set (Vec n)} (hS : IsCompact S) (hD : IsCompact D)
    (h : StrictPolar S D) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ S ⊆ U ∧ D ×ˢ D ⊆ V ∧
      ∀ u ∈ U, ∀ p ∈ V, dotProduct u (p.1 - p.2) < 1 := by
  let W : Set (Vec n × Vec n × Vec n) := {p | dotProduct p.1 (p.2.1 - p.2.2) < 1}
  have ho : IsOpen W :=
    isOpen_lt (continuous_fst.dotProduct
      ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)))
      continuous_const
  have hs : S ×ˢ (D ×ˢ D) ⊆ W := fun p hp => h _ hp.1 _ hp.2.1 _ hp.2.2
  obtain ⟨U, V, hU, hV, hsu, hdv, hw⟩ := generalized_tube_lemma hS (hD.prod hD) ho hs
  exact ⟨U, V, hU, hV, hsu, hdv, fun u hu p hp => hw (show (u, p) ∈ U ×ˢ V from ⟨hu, hp⟩)⟩

lemma compact_strictPolar (hD : IsCompact D) :
    ∃ S, IsCompact S ∧ 0 < volume.real S ∧ StrictPolar S D := by
  have h : StrictPolar {(0 : Vec n)} D := by
    rintro u (rfl : u = 0) x _ z _
    simp
  obtain ⟨U, _, hU, _, h0, hV, hw⟩ := tube isCompact_singleton hD h
  obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.mem_iff.mp
    (hU.mem_nhds (h0 (mem_singleton (0 : Vec n))))
  refine ⟨closedBall 0 r, isCompact_closedBall _ _, ?_, fun u hu x hx z hz =>
    hw u (hb hu) (x, z) (hV ⟨hx, hz⟩)⟩
  exact ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume
    ⟨0, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hr)⟩).ne'
    (isCompact_closedBall _ _).measure_lt_top.ne

lemma StrictPolar.le_inf {S : Set (Vec n)} (hs : StrictPolar S D)
    (hi : (interior D).Nonempty) :
    volume.real S ≤ ⨅ z : interior D, volume.real (polarAt D z.val) := by
  let := hi.to_subtype
  refine le_ciInf fun z => measureReal_mono ?_ (polarAt_isBounded z.property).measure_lt_top.ne
  exact fun u hu x hx => (hs u hu x hx _ (interior_subset z.property)).le

lemma inf_pos (hc : IsCompact D) (hi : (interior D).Nonempty) :
    0 < ⨅ z : interior D, volume.real (polarAt D z.val) := by
  obtain ⟨S, _, hp, hs⟩ := compact_strictPolar hc
  exact hp.trans_le (hs.le_inf hi)

end ReciprocalAux

theorem reciprocal_pos_iff (hc : IsCompact D) :
    0 < reciprocal D ↔ (interior D).Nonempty := by
  by_cases hi : (interior D).Nonempty
  · rw [reciprocal, ite_eq_left hi]
    exact iff_of_true (inv_pos.mpr (ReciprocalAux.inf_pos hc hi)) hi
  · simp [reciprocal, hi]

theorem reciprocal_pos_iff_affineSpan_eq_top (hc : IsCompact D) (hv : Convex ℝ D) :
    0 < reciprocal D ↔ affineSpan ℝ D = ⊤ :=
  (reciprocal_pos_iff hc).trans hv.interior_nonempty_iff_affineSpan_eq_top

theorem reciprocal_pos_iff_finrank (hc : IsCompact D) (hv : Convex ℝ D) (hne : D.Nonempty) :
    0 < reciprocal D ↔ Module.finrank ℝ (vectorSpan ℝ D) = n := by
  rw [reciprocal_pos_iff_affineSpan_eq_top hc hv,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (Vec n) (Vec n) hne,
    Submodule.eq_top_iff_finrank_eq]
  simp [Vec]

namespace ReciprocalAux

lemma inf_le (z : interior D) :
    (⨅ w : interior D, volume.real (polarAt D w.val)) ≤ volume.real (polarAt D z.val) := by
  apply ciInf_le _ z
  exact ⟨0, by rintro _ ⟨w, rfl⟩; exact measureReal_nonneg⟩

end ReciprocalAux

/-- Enlarging the primal set both enlarges the set of admissible centers and
shrinks the polar at each old center. -/
theorem reciprocal_mono (hE : IsCompact E) (h : D ⊆ E) : reciprocal D ≤ reciprocal E := by
  by_cases hi : (interior D).Nonempty
  · have hj := hi.mono (interior_mono h)
    have hle : (⨅ w : interior E, volume.real (polarAt E w.val)) ≤
        ⨅ z : interior D, volume.real (polarAt D z.val) := by
      let := hi.to_subtype
      refine le_ciInf fun z => (ReciprocalAux.inf_le (D := E)
        ⟨z.val, interior_mono h z.property⟩).trans ?_
      exact measureReal_mono (fun _ hu x hx => hu x (h hx))
        (polarAt_isBounded z.property).measure_lt_top.ne
    have hp := ReciprocalAux.inf_pos hE hj
    rw [reciprocal, reciprocal, ite_eq_left hi, ite_eq_left hj]
    exact (inv_le_inv₀ (hp.trans_le hle) hp).mpr hle
  · rw [reciprocal_eq_zero_of_empty_interior hi]
    exact reciprocal_nonneg E

open AffineMap

namespace ReciprocalAux

lemma polar_homothety (a z : Vec n) {r : ℝ} (hr : 0 < r) :
    polarAt (homothety a r '' D) (homothety a r z) = r⁻¹ • polarAt D z := by
  have sub (x : Vec n) : homothety a r x - homothety a r z = r • (x - z) := by
    simp only [homothety_apply, vsub_eq_sub, vadd_eq_add, add_sub_add_right_eq_sub,
      ← smul_sub, sub_sub_sub_cancel_right]
  ext u
  rw [mem_inv_smul_set_iff₀ hr.ne']
  change (∀ x ∈ _, u ⬝ᵥ (x - homothety a r z) ≤ 1) ↔ ∀ x ∈ D, (r • u) ⬝ᵥ (x - z) ≤ 1
  simp only [forall_mem_image, sub, dotProduct_smul, smul_dotProduct]

lemma volume_polar_homothety (D : Set (Vec n)) (a z : Vec n) {r : ℝ} (hr : 0 < r) :
    volume.real (polarAt (homothety a r '' D) (homothety a r z)) =
      (r ^ n)⁻¹ * volume.real (polarAt D z) := by
  rw [polar_homothety a z hr, Measure.real, Measure.addHaar_smul_of_nonneg _ (by positivity),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp [Vec, inv_pow, Measure.real]

end ReciprocalAux

theorem reciprocal_homothety (D : Set (Vec n)) (a : Vec n) {r : ℝ} (hr : 0 < r) :
    reciprocal (homothety a r '' D) = r ^ n * reciprocal D := by
  let F := homothety a r
  have hint : interior (F '' D) = F '' interior D := by
    refine Subset.antisymm ?_ ((homothety_isOpenMap a r hr.ne').image_interior_subset D)
    intro y hy
    obtain ⟨x, _, rfl⟩ := interior_subset hy
    have hpre : F ⁻¹' (F '' D) = D := preimage_image_eq _ (homothety_injective a hr.ne')
    have hx : x ∈ interior (F ⁻¹' (F '' D)) :=
      preimage_interior_subset_interior_preimage (homothety_continuous a r) hy
    rw [hpre] at hx
    exact ⟨x, hx, rfl⟩
  have he : (interior (F '' D)).Nonempty ↔ (interior D).Nonempty := by
    rw [hint, image_nonempty]
  by_cases hi : (interior D).Nonempty
  · have hj := he.mpr hi
    let := hi.to_subtype
    let := hj.to_subtype
    have hp := pow_pos hr n
    have hinf : (⨅ w : interior (F '' D), volume.real (polarAt (F '' D) w.val)) =
        (r ^ n)⁻¹ * (⨅ z : interior D, volume.real (polarAt D z.val)) := by
      apply le_antisymm
      · rw [le_inv_mul_iff₀ hp]
        refine le_ciInf fun z => (le_inv_mul_iff₀ hp).mp ?_
        rw [← ReciprocalAux.volume_polar_homothety D a z.val hr]
        exact ReciprocalAux.inf_le (D := F '' D)
          ⟨F z.val, hint.symm ▸ mem_image_of_mem F z.property⟩
      · refine le_ciInf fun w => ?_
        obtain ⟨z, hz, hw⟩ := hint.subset w.property
        rw [← hw, show F = homothety a r from rfl, ReciprocalAux.volume_polar_homothety D a z hr]
        exact mul_le_mul_of_nonneg_left (ReciprocalAux.inf_le (D := D) ⟨z, hz⟩) (by positivity)
    change reciprocal (F '' D) = _
    rw [reciprocal, reciprocal, ite_eq_left hj, ite_eq_left hi, hinf, mul_inv, inv_inv]
  · rw [reciprocal_eq_zero_of_empty_interior (mt he.mp hi),
      reciprocal_eq_zero_of_empty_interior hi, mul_zero]

namespace ReciprocalAux

lemma exists_normal (hv : Convex ℝ D) (hne : D.Nonempty) (hi : ¬ (interior D).Nonempty) :
    ∃ v : Vec n, v ≠ 0 ∧ ∀ x ∈ D, ∀ z ∈ D, dotProduct v (x - z) = 0 := by
  rw [hv.interior_nonempty_iff_affineSpan_eq_top,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (Vec n) (Vec n) hne] at hi
  obtain ⟨f, hf, hker⟩ := (vectorSpan ℝ D).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hi)
  obtain ⟨v, rfl⟩ := (dotProductEquiv ℝ (Fin n)).surjective f
  refine ⟨v, ?_, fun x hx z hz => hker (vsub_mem_vectorSpan ℝ hx hz)⟩
  exact fun h => hf (by rw [h, map_zero])

/-- In a flat limit, stretching a small ball in a normal direction does not
change its pairings with differences in the body. The determinant gives
arbitrarily large volume while keeping a strict margin in all polar inequalities. -/
lemma large_strictPolar (hc : IsCompact D) (hv : Convex ℝ D) (hne : D.Nonempty)
    (hi : ¬ (interior D).Nonempty) {M : ℝ} (hM : 0 < M) :
    ∃ K, IsCompact K ∧ M < volume.real K ∧ StrictPolar K D := by
  obtain ⟨S, hS, hp, hs⟩ := compact_strictPolar hc
  obtain ⟨v, hne', hv⟩ := exists_normal hv hne hi
  let w := ((M / volume.real S) / (v ⬝ᵥ v)) • v
  let A : Mat n := 1 + Matrix.vecMulVec v w
  have hdet : A.det = 1 + M / volume.real S := by
    have hvv : v ⬝ᵥ v ≠ 0 := mt dotProduct_self_eq_zero.mp hne'
    rw [show A = 1 + Matrix.vecMulVec v w from rfl, Matrix.vecMulVec_eq Unit,
      Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp only [w, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hvv]
  refine ⟨A.mulVecLin '' S, hS.image A.mulVecLin.continuous_of_finiteDimensional, ?_, ?_⟩
  · rw [Measure.real, Measure.addHaar_image_linearMap, Matrix.det_mulVecLin, hdet,
      abs_of_pos (by positivity), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    change M < (1 + M / volume.real S) * volume.real S
    rw [add_mul, one_mul, div_mul_cancel₀ _ hp.ne']
    exact lt_add_of_pos_left _ hp
  · rintro _ ⟨u, hu, rfl⟩ x hx z hz
    have hmul : (Matrix.vecMulVec v w).mulVec u = (w ⬝ᵥ u) • v := by
      rw [Matrix.vecMulVec_mulVec]
      ext i
      exact mul_comm (v i) (w ⬝ᵥ u)
    rw [Matrix.mulVecLin_apply, show A = 1 + Matrix.vecMulVec v w from rfl,
      Matrix.add_mulVec, Matrix.one_mulVec, hmul, add_dotProduct, smul_dotProduct,
      hv x hx z hz, smul_zero, add_zero]
    exact hs u hu x hx z hz

/-- Closeness in one direction, with the witness in the second set. -/
def Near (D E : Set (Vec n)) (δ : ℝ) : Prop :=
  ∀ x ∈ D, ∃ y ∈ E, dist x y < δ

lemma Near.mono {δ δ' : ℝ} (h : Near D E δ) (hle : δ ≤ δ') : Near D E δ' := by
  intro x hx
  obtain ⟨y, hy, hd⟩ := h x hx
  exact ⟨y, hy, hd.trans_le hle⟩

lemma Near.subset_cthickening {δ : ℝ} (h : Near D E δ) : D ⊆ cthickening δ E :=
  fun x hx => thickening_subset_cthickening δ E (mem_thickening_iff.mpr (h x hx))

lemma StrictPolar.stable {S : Set (Vec n)} (hs : StrictPolar S D)
    (hS : IsCompact S) (hc : IsCompact D) :
    ∃ δ > 0, ∀ E, Near E D δ → StrictPolar S E := by
  obtain ⟨_, _, _, ho, hu, hv, hw⟩ := tube hS hc hs
  obtain ⟨δ, hd, hδ⟩ := (hc.prod hc).exists_cthickening_subset_open ho hv
  refine ⟨δ, hd, fun E h u hup x hx z hz => hw u (hu hup) (x, z) (hδ ?_)⟩
  obtain ⟨x', hx', hdx⟩ := h x hx
  obtain ⟨z', hz', hdz⟩ := h z hz
  exact thickening_subset_cthickening _ _ (mem_thickening_iff.mpr
    ⟨(x', z'), ⟨hx', hz'⟩, max_lt hdx hdz⟩)

end ReciprocalAux

open ReciprocalAux

/-- Uniform slab estimate at a lower-dimensional limit. Only the inclusion of
the approximant in a small neighborhood of the limit is needed. -/
theorem reciprocal_lt_of_near_flat (hc : IsCompact D) (hv : Convex ℝ D) (hne : D.Nonempty)
    (hi : ¬ (interior D).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ E : Set (Vec n), (∀ x ∈ E, ∃ y ∈ D, dist x y < δ) → reciprocal E < ε := by
  obtain ⟨S, hS, hp, hs⟩ := large_strictPolar hc hv hne hi (inv_pos.mpr hε)
  obtain ⟨δ, hd, hw⟩ := hs.stable hS hc
  refine ⟨δ, hd, fun E h => ?_⟩
  by_cases hj : (interior E).Nonempty
  · rw [reciprocal, ite_eq_left hj]
    exact inv_lt_of_inv_lt₀ hε (hp.trans_le ((hw E h).le_inf hj))
  · rwa [reciprocal_eq_zero_of_empty_interior hj]

/-- If the points of a compact set are approximated by points of a closed
convex set, every point with a sufficiently large interior ball belongs to it.
We maximize a separating linear functional and shift the interior point by
the error at that maximizer. -/
theorem mem_of_ball_subset_of_near (hc : IsCompact D) (hE : IsClosed E)
    (hv : Convex ℝ E) {δ : ℝ} (hd : 0 < δ) {a : Vec n} (hb : ball a δ ⊆ D)
    (h : ∀ x ∈ D, ∃ y ∈ E, dist x y < δ) : a ∈ E := by
  by_contra ha
  obtain ⟨f, t, hf, ht⟩ := geometric_hahn_banach_closed_point hv hE ha
  obtain ⟨x, hx, hmax⟩ :=
    hc.exists_isMaxOn ⟨a, hb (mem_ball_self hd)⟩ f.continuous.continuousOn
  obtain ⟨y, hy, hxy⟩ := h x hx
  have hb' : x - y + a ∈ ball a δ := by
    rwa [mem_ball, dist_eq_norm, add_sub_cancel_right, ← dist_eq_norm]
  have hle : f (x - y + a) ≤ f x := hmax (hb hb')
  rw [map_add, map_sub] at hle
  linarith [hf y hy]

/-- A ball loses at most the approximation error in its radius. -/
theorem ball_subset_of_near (hc : IsCompact D) (hE : IsClosed E) (hv : Convex ℝ E)
    {r δ : ℝ} (hd : 0 < δ) {a : Vec n} (hb : ball a r ⊆ D)
    (h : ∀ x ∈ D, ∃ y ∈ E, dist x y < δ) : ball a (r - δ) ⊆ E := by
  intro y hy
  refine mem_of_ball_subset_of_near hc hE hv hd ?_ h
  intro z hz
  exact hb (mem_ball.mpr ((dist_triangle z y a).trans_lt
    (by linarith only [mem_ball.mp hy, mem_ball.mp hz])))

/-- Any compact subset of the interior persists in nearby closed convex sets. -/
theorem subset_of_near_of_subset_interior (hc : IsCompact D) {S : Set (Vec n)}
    (hS : IsCompact S) (hs : S ⊆ interior D) :
    ∃ δ > 0, ∀ E : Set (Vec n), IsClosed E → Convex ℝ E →
      (∀ x ∈ D, ∃ y ∈ E, dist x y < δ) → S ⊆ E := by
  obtain ⟨δ, hd, hδ⟩ := hS.exists_cthickening_subset_open isOpen_interior hs
  refine ⟨δ, hd, fun E he hv h a ha => mem_of_ball_subset_of_near hc he hv hd ?_ h⟩
  exact (ball_subset_thickening ha δ).trans
    ((thickening_subset_cthickening δ S).trans (hδ.trans interior_subset))

/-- Dilation squeeze with a common center and reciprocal scale factors. -/
theorem homothety_squeeze_of_near (hc : IsCompact D) (hv : Convex ℝ D)
    {a : Vec n} (ha : a ∈ interior D) {t : ℝ} (ht : 1 < t) :
    ∃ δ > 0, ∀ E : Set (Vec n), IsClosed E → Convex ℝ E →
      (∀ x ∈ D, ∃ y ∈ E, dist x y < δ) → (∀ y ∈ E, ∃ x ∈ D, dist y x < δ) →
      homothety a t⁻¹ '' D ⊆ E ∧ E ⊆ homothety a t '' D := by
  have hinner : homothety a t⁻¹ '' D ⊆ interior D := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hv.closure_subset_image_homothety_interior_of_one_lt ha t ht
      (subset_closure hx)
    rw [← homothety_mul_apply, inv_mul_cancel₀ (one_pos.trans ht).ne', homothety_one]
    exact hy
  have houter := hv.subset_interior_image_homothety_of_one_lt ha t ht
  obtain ⟨r, hr, hin⟩ := subset_of_near_of_subset_interior hc
    (hc.image (homothety_continuous _ _)) hinner
  obtain ⟨s, hs, hout⟩ := hc.exists_cthickening_subset_open isOpen_interior houter
  refine ⟨min r s, lt_min hr hs, fun E he hve h₁ h₂ => ?_⟩
  exact ⟨hin E he hve (Near.mono h₁ (min_le_left _ _)),
    (Near.mono h₂ (min_le_right _ _)).subset_cthickening.trans (hout.trans interior_subset)⟩

namespace ReciprocalAux

lemma choose_ratio (n : ℕ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 1 < t ∧ R - ε < (t⁻¹) ^ n * R ∧ t ^ n * R < R + ε := by
  have h₁ : ContinuousAt (fun t : ℝ => (t⁻¹) ^ n * R) 1 := by
    fun_prop (disch := norm_num)
  have h₂ : ContinuousAt (fun t : ℝ => t ^ n * R) 1 := by fun_prop
  have hl : ∀ᶠ t : ℝ in 𝓝[>] 1, R - ε < (t⁻¹) ^ n * R :=
    h₁.continuousWithinAt.eventually (eventually_gt_nhds (by simpa using sub_lt_self R hε))
  have hu : ∀ᶠ t : ℝ in 𝓝[>] 1, t ^ n * R < R + ε :=
    h₂.continuousWithinAt.eventually (eventually_lt_nhds (by simpa using lt_add_of_pos_right R hε))
  exact ((show ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t from self_mem_nhdsWithin).and (hl.and hu)).exists

end ReciprocalAux

/-- Two-sided metric formulation of continuity, including lower-dimensional limits. -/
theorem reciprocal_continuity (hc : IsCompact D) (hv : Convex ℝ D) (hne : D.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ E : Set (Vec n), IsCompact E → Convex ℝ E →
      (∀ x ∈ D, ∃ y ∈ E, dist x y < δ) → (∀ y ∈ E, ∃ x ∈ D, dist y x < δ) →
      dist (reciprocal E) (reciprocal D) < ε := by
  by_cases hi : (interior D).Nonempty
  · obtain ⟨a, ha⟩ := hi
    obtain ⟨t, ht, hl, hu⟩ := choose_ratio n (reciprocal D) hε
    obtain ⟨δ, hd, hδ⟩ := homothety_squeeze_of_near hc hv ha ht
    refine ⟨δ, hd, fun E he hve h₁ h₂ => ?_⟩
    obtain ⟨hin, hout⟩ := hδ E he.isClosed hve h₁ h₂
    have hlow := reciprocal_mono he hin
    have hupp := reciprocal_mono (hc.image (homothety_continuous a t)) hout
    rw [reciprocal_homothety _ _ (inv_pos.mpr (one_pos.trans ht))] at hlow
    rw [reciprocal_homothety _ _ (one_pos.trans ht)] at hupp
    rw [Real.dist_eq, abs_lt]
    constructor
    · linarith only [hl.trans_le hlow]
    · linarith only [hupp.trans_lt hu]
  · obtain ⟨δ, hd, hδ⟩ := reciprocal_lt_of_near_flat hc hv hne hi hε
    refine ⟨δ, hd, fun E _ _ _ h => ?_⟩
    rw [reciprocal_eq_zero_of_empty_interior hi, Real.dist_eq, sub_zero,
      abs_of_nonneg (reciprocal_nonneg E)]
    exact hδ E h

theorem reciprocal_continuity_hausdorff (hc : IsCompact D) (hv : Convex ℝ D)
    (hne : D.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ E : Set (Vec n), IsCompact E → Convex ℝ E → E.Nonempty →
      hausdorffDist E D < δ → dist (reciprocal E) (reciprocal D) < ε := by
  obtain ⟨δ, hd, hδ⟩ := reciprocal_continuity hc hv hne hε
  refine ⟨δ, hd, fun E he hve hne' h => ?_⟩
  have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded hne' hne he.isBounded hc.isBounded
  refine hδ E he hve ?_ (fun _ hy => exists_dist_lt_of_hausdorffDist_lt hy h hf)
  intro x hx
  obtain ⟨y, hy, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt' hx h hf
  exact ⟨y, hy, (dist_comm _ _).trans_lt hxy⟩

/-- Filter version for approximants given by pointwise distance witnesses. -/
theorem tendsto_reciprocal_of_near {ι : Type*} {l : Filter ι} {K : ι → Set (Vec n)}
    (hc : IsCompact D) (hv : Convex ℝ D) (hne : D.Nonempty)
    (hk : ∀ᶠ i in l, IsCompact (K i) ∧ Convex ℝ (K i))
    (h : ∀ δ > 0, ∀ᶠ i in l, (∀ x ∈ D, ∃ y ∈ K i, dist x y < δ) ∧
      (∀ y ∈ K i, ∃ x ∈ D, dist y x < δ)) :
    Tendsto (fun i => reciprocal (K i)) l (𝓝 (reciprocal D)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hd, hδ⟩ := reciprocal_continuity hc hv hne hε
  filter_upwards [hk, h δ hd] with i hi hi'
  exact hδ _ hi.1 hi.2 hi'.1 hi'.2

theorem tendsto_reciprocal_of_hausdorffDist {ι : Type*} {l : Filter ι} {K : ι → Set (Vec n)}
    (hc : IsCompact D) (hv : Convex ℝ D) (hne : D.Nonempty)
    (hk : ∀ᶠ i in l, IsCompact (K i) ∧ Convex ℝ (K i) ∧ (K i).Nonempty)
    (h : Tendsto (fun i => hausdorffDist (K i) D) l (𝓝 0)) :
    Tendsto (fun i => reciprocal (K i)) l (𝓝 (reciprocal D)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hd, hδ⟩ := reciprocal_continuity_hausdorff hc hv hne hε
  filter_upwards [hk, h.eventually (eventually_lt_nhds hd)] with i hi hi'
  exact hδ _ hi.1 hi.2.1 hi.2.2 hi'

/-- The Hausdorff metric on Mathlib's compact nonempty convex sets. -/
theorem continuous_reciprocal :
    Continuous (fun K : ConvexBody (Vec n) => reciprocal (K : Set (Vec n))) := by
  rw [Metric.continuous_iff]
  intro K ε hε
  obtain ⟨δ, hd, hδ⟩ := reciprocal_continuity_hausdorff K.isCompact K.convex K.nonempty hε
  exact ⟨δ, hd, fun L h => hδ L L.isCompact L.convex L.nonempty h⟩

open TopologicalSpace

/-- A jointly continuous family of maps with compact parameter set and convex
images gives a continuous reciprocal, even if some images lose dimension. -/
theorem continuous_reciprocal_image {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {C : Set β} {F : α → β → Vec n} (hc : IsCompact C) (hf : Continuous F.uncurry)
    (hv : ∀ x, Convex ℝ (F x '' C)) :
    Continuous (fun x => reciprocal (F x '' C)) := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp only [image_empty]
    exact continuous_const
  let K : NonemptyCompacts β := ⟨⟨C, hc⟩, hne⟩
  let G : α → NonemptyCompacts (Vec n) := fun x => K.map (F x) (by fun_prop)
  have hg : Continuous G := Continuous.nonemptyCompacts_map' (f := fun _ : α => K)
    continuous_const hf
  let H : α → ConvexBody (Vec n) :=
    fun x => ⟨G x, hv x, (G x).isCompact, (G x).nonempty⟩
  have hh : Continuous H :=
    Metric.continuous_iff'.mpr fun x ε hε => Metric.continuous_iff'.mp hg x ε hε
  exact continuous_reciprocal.comp hh

theorem continuous_reciprocal_imageBody_of_compact_convex {C : Set (Vec N)}
    (hc : IsCompact C) (hv : Convex ℝ C) :
    Continuous (fun X : Fin N → Vec n => reciprocal (imageBody X C)) := by
  let F := fun (X : Fin N → Vec n) (c : Vec N) => ∑ i, c i • X i
  refine continuous_reciprocal_image (F := F) hc ?_ ?_
  · unfold Function.uncurry F
    fun_prop
  · intro X
    apply hv.is_linear_image
    constructor
    · intro x y
      simp [F, add_smul, Finset.sum_add_distrib]
    · intro r x
      simp [F, Finset.smul_sum, mul_smul]

/-- Continuity in all columns of the sample, including rank-deficient samples. -/
theorem continuous_reciprocal_imageBody {C : Set (Vec N)} (hC : TestSet n C) :
    Continuous (fun X : Fin N → Vec n => reciprocal (imageBody X C)) :=
  continuous_reciprocal_imageBody_of_compact_convex hC.1 hC.2.1

end Zonotope
