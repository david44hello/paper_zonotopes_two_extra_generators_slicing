-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.HalfBasic
public import Zonotope.HalfEnd

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

namespace Santalo

variable {n : ℕ} {K : Set (Vec n)} {p : Vec n}

/-- In the zero direction the closed half-space is the whole space. -/
lemma continuousAt_volume (hp : p ∈ interior K) :
    ContinuousAt (fun q => volume.real (polarAt K q)) p := by
  simpa [Cap.half] using Cap.Basic.continuousAt_half (0 : Vec n) hp

/-- As the center tends to a boundary point through the interior, the polar
volume diverges. The strict half-polar at the endpoint gives a lower bound
simultaneously for all nearby interior centers. -/
lemma tendsto_volume_at_boundary (hk : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (hp : p ∈ K) (hb : p ∉ interior K) :
    Tendsto (fun q => volume.real (polarAt K q)) (𝓝[interior K] p) atTop := by
  obtain ⟨z, hz⟩ := hi
  have he : Cap.linePoint z (p - z) 1 = p := by simp [Cap.linePoint]
  obtain ⟨u, hu, hsupp⟩ := Cap.End.supporting_direction hc hz zero_lt_one
    (show Cap.linePoint z (p - z) 1 ∉ interior K by rwa [he])
  rw [he] at hsupp
  refine tendsto_atTop.2 fun M => ?_
  obtain ⟨S, hS, hvol, hs⟩ := Cap.End.large_strictHalf hk hp hu hsupp
    (show 0 < max M 1 from lt_max_of_lt_right zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (hs.eventually_subset hS hk)] with q hq hsub
  exact (le_max_left M 1).trans (hvol.le.trans (measureReal_mono
    (hsub.trans inter_subset_left) (polarAt_isBounded hq).measure_lt_top.ne))

/-- Every sublevel of the polar volume over interior centers is compact. -/
lemma isCompact_sublevel (hk : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (M : ℝ) :
    IsCompact {q ∈ interior K | volume.real (polarAt K q) ≤ M} := by
  refine hk.of_isClosed_subset (isClosed_iff_frequently.mpr ?_) (fun _ h => interior_subset h.1)
  intro p hf
  have hp : p ∈ K := isClosed_iff_frequently.mp hk.isClosed p
    (hf.mono fun _ h => interior_subset h.1)
  have hpi : p ∈ interior K := by
    by_contra hb
    have hlarge := (tendsto_volume_at_boundary hk hc hi hp hb).eventually (eventually_gt_atTop M)
    obtain ⟨q, hq, hgt⟩ := (hf.and_eventually (eventually_nhdsWithin_iff.mp hlarge)).exists
    exact (hgt hq.1).not_ge hq.2
  exact ⟨hpi, le_of_tendsto_of_frequently (continuousAt_volume hpi).tendsto
    (hf.mono fun _ h => h.2)⟩

end Santalo

/-- The minimum defining the Santaló polar volume in Section 5 is attained.
Minimize on the compact sublevel determined by any one interior center. -/
theorem exists_min_polar {n : ℕ} {K : Set (Vec n)} (hk : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) :
    ∃ z : interior K, (∀ w : interior K, volume.real (polarAt K z.val) ≤
      volume.real (polarAt K w.val)) ∧ reciprocal K = (volume.real (polarAt K z.val))⁻¹ := by
  obtain ⟨a, ha⟩ := hi
  have hs := Santalo.isCompact_sublevel hk hc ⟨a, ha⟩ (volume.real (polarAt K a))
  obtain ⟨p, hp, hmin⟩ := hs.exists_isMinOn ⟨a, ha, le_rfl⟩
    (f := fun q => volume.real (polarAt K q))
    (fun _ hq => (Santalo.continuousAt_volume hq.1).continuousWithinAt)
  let z : interior K := ⟨p, hp.1⟩
  have hle (w : interior K) : volume.real (polarAt K z.val) ≤ volume.real (polarAt K w.val) := by
    rcases le_total (volume.real (polarAt K w.val)) (volume.real (polarAt K a)) with hw | hw
    · exact isMinOn_iff.mp hmin w.val ⟨w.property, hw⟩
    · exact hp.2.trans hw
  refine ⟨z, hle, ?_⟩
  let : Nonempty (interior K) := ⟨z⟩
  rw [reciprocal, ite_eq_left (show (interior K).Nonempty from ⟨a, ha⟩),
    le_antisymm (ReciprocalAux.inf_le z) (le_ciInf hle)]

end Zonotope
