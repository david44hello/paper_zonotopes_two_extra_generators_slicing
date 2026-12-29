-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.CapDefs

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

namespace Cap

namespace Ratio

variable {n : ℕ} {K : Set (Vec n)} {z d : Vec n}

lemma continuous_linePoint (z d : Vec n) : Continuous (linePoint z d) :=
  continuous_const.add (continuous_id.smul continuous_const)

/-- At an interior point of the chord we can still advance in the chosen direction. -/
lemma exists_larger {t : ℝ} (ht : linePoint z d t ∈ interior K) :
    ∃ s > t, linePoint z d s ∈ K := by
  have h : linePoint z d ⁻¹' K ∈ 𝓝[>] t :=
    mem_nhdsWithin_of_mem_nhds <|
      (continuous_linePoint z d).continuousAt (mem_interior_iff_mem_nhds.mp ht)
  obtain ⟨s, hs, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  exact ⟨s, hs, hsub ⟨hs, le_rfl⟩⟩

/-- Compactness gives a last point on the ray. Convexity puts the preceding open
segment in the interior, as required by the growth hypothesis. -/
lemma exists_end (hk : Regular K) (hz : z ∈ interior K) (hd : d ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ (∀ t ∈ Ioo 0 r, linePoint z d t ∈ interior K) ∧
      linePoint z d r ∈ K ∧ linePoint z d r ∉ interior K := by
  have he : Topology.IsClosedEmbedding (linePoint z d) :=
    (Homeomorph.addLeft z).isClosedEmbedding.comp (isClosedEmbedding_smul_left hd)
  have hz' : linePoint z d 0 ∈ interior K := by simpa [linePoint] using hz
  obtain ⟨s, hs, hsK⟩ := exists_larger hz'
  obtain ⟨r, hrK, hmax⟩ := (he.isCompact_preimage hk.1).exists_isGreatest ⟨s, hsK⟩
  have hr : 0 < r := hs.trans_le (hmax hsK)
  refine ⟨r, hr, ?_, hrK, ?_⟩
  · intro t ht
    have h := hk.2.combo_interior_self_mem_interior hz (show linePoint z d r ∈ K from hrK)
      (sub_pos.mpr ((div_lt_one hr).mpr ht.2)) (div_nonneg ht.1.le hr.le)
      (sub_add_cancel 1 (t / r))
    rwa [linePoint, smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul,
      smul_smul, div_mul_cancel₀ _ hr.ne'] at h
  · intro hi
    obtain ⟨u, hu, huK⟩ := exists_larger hi
    exact hu.not_ge (hmax huK)

/-- Moving the center along the ray shrinks the opposite half of the polar.
Positivity at the original center ensures the real-valued measure is monotone here. -/
lemma opposite_le (h : 0 < half K z (-d)) {t : ℝ} (ht : 0 ≤ t) :
    half K (linePoint z d t) (-d) ≤ half K z (-d) := by
  refine measureReal_mono ?_ (ENNReal.toReal_ne_zero.mp h.ne').2
  rintro u ⟨hu, hsign⟩
  refine ⟨?_, hsign⟩
  intro x hx
  have hux := hu x hx
  change 0 ≤ dotProduct u (-d) at hsign
  rw [dotProduct_neg, neg_nonneg] at hsign
  rw [linePoint, ← sub_sub, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hux
  exact (sub_le_iff_le_add.mp hux).trans
    (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht hsign))

/-- A bounded, nonnegative summand has vanishing share in a divergent sum. -/
lemma share_limits {f g : ℝ → ℝ} {r C : ℝ} (hf : Tendsto f (𝓝[<] r) atTop)
    (hg : ∀ t, 0 ≤ g t) (hb : ∀ᶠ t in 𝓝[<] r, g t ≤ C) :
    Tendsto (fun t => g t / (g t + f t)) (𝓝[<] r) (𝓝 0) ∧
    Tendsto (fun t => f t / (f t + g t)) (𝓝[<] r) (𝓝 1) := by
  have hsum : Tendsto (fun t => f t + g t) (𝓝[<] r) atTop :=
    tendsto_atTop_mono (fun t => le_add_of_nonneg_right (hg t)) hf
  have hzero := tendsto_bdd_div_atTop_nhds_zero (Eventually.of_forall hg) hb hsum
  constructor
  · simpa only [add_comm] using hzero
  · have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hzero
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hsum.eventually (eventually_gt_atTop 0)] with t ht
    rw [one_sub_div ht.ne', add_sub_cancel_right]

/-- The ray ends where the forward half diverges and the opposite half stays bounded. -/
lemma exists_end_limits (facts : HalfFacts n) (growth : GrowthAtEnd n)
    (hk : Regular K) (hz : z ∈ interior K) (hd : d ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ (∀ t ∈ Ioo 0 r, linePoint z d t ∈ interior K) ∧
      Tendsto (fun t => fraction K (linePoint z d t) (-d)) (𝓝[<] r) (𝓝 0) ∧
      Tendsto (fun t => fraction K (linePoint z d t) d) (𝓝[<] r) (𝓝 1) := by
  obtain ⟨r, hr, hi, hrK, hr'⟩ := exists_end hk hz hd
  have htop := growth hk hz hd hr hi hrK hr'
  have hb : ∀ᶠ t in 𝓝[<] r, half K (linePoint z d t) (-d) ≤ half K z (-d) := by
    filter_upwards [Ioo_mem_nhdsLT hr] with t ht
    exact opposite_le (facts hk hz (neg_ne_zero.mpr hd)).1 ht.1.le
  refine ⟨r, hr, hi, ?_⟩
  simp only [fraction, neg_neg]
  exact share_limits htop (fun _ => measureReal_nonneg) hb

lemma fraction_interior (facts : HalfFacts n) (hk : Regular K)
    (hz : z ∈ interior K) (hd : d ≠ 0) :
    ContinuousAt (fun y => fraction K y d) z ∧ 0 < fraction K z d ∧ fraction K z d < 1 := by
  obtain ⟨hp, _, hc⟩ := facts hk hz hd
  obtain ⟨hp', _, hc'⟩ := facts hk hz (neg_ne_zero.mpr hd)
  have hsum := add_pos hp hp'
  exact ⟨hc.div (hc.add hc') hsum.ne', div_pos hp hsum,
    (div_lt_one hsum).mpr (lt_add_of_pos_right _ hp')⟩

end Ratio

/-- Along the chord through an interior point, the forward half-volume fraction
extends continuously with values zero and one at the two endpoints. -/
theorem bracket_of_growth {n : ℕ} (facts : HalfFacts n) (growth : GrowthAtEnd n)
    {K : Set (Vec n)} {z d : Vec n} (hk : Regular K) (hz : z ∈ interior K)
    (hd : d ≠ 0) : Bracket K z d := by
  obtain ⟨r, hr, hpos, _, hright⟩ := Ratio.exists_end_limits facts growth hk hz hd
  obtain ⟨a, ha, hneg, hzero, _⟩ :=
    Ratio.exists_end_limits facts growth hk hz (neg_ne_zero.mpr hd)
  have hl : -a < 0 := neg_lt_zero.mpr ha
  have hlr := hl.trans hr
  have hi : ∀ t ∈ Ioo (-a) r, linePoint z d t ∈ interior K := by
    intro t ht
    rcases lt_trichotomy t 0 with h | rfl | h
    · simpa only [linePoint, neg_smul_neg] using
        hneg (-t) ⟨neg_pos.mpr h, neg_lt.mp ht.1⟩
    · simpa [linePoint] using hz
    · exact hpos t ⟨h, ht.2⟩
  let f := fun t => fraction K (linePoint z d t) d
  have hleft : Tendsto f (𝓝[>] (-a)) (𝓝 0) := by
    simpa only [Function.comp_def, linePoint, neg_smul_neg, neg_neg, f] using
      hzero.comp tendsto_neg_nhdsGT_neg
  have hc : ContinuousOn f (Ioo (-a) r) := by
    intro t ht
    have h := (Ratio.fraction_interior facts hk (hi t ht) hd).1
    exact (h.comp' (Ratio.continuous_linePoint z d).continuousAt).continuousWithinAt
  refine ⟨-a, r, extendFrom (Ioo (-a) r) f, hl, hr,
    continuousOn_Icc_extendFrom_Ioo hc hleft hright,
    eq_lim_at_left_extendFrom_Ioo hlr hleft, eq_lim_at_right_extendFrom_Ioo hlr hright, ?_⟩
  intro t ht
  have heq := extendFrom_extends hc t ht
  refine ⟨hi t ht, heq, ?_⟩
  rw [heq]
  exact (Ratio.fraction_interior facts hk (hi t ht) hd).2

end Cap

end Zonotope
