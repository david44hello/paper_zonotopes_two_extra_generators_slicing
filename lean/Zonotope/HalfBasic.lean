-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.CapDefs
public import Zonotope.Reciprocal

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal Pointwise
namespace Zonotope

namespace Cap
namespace Basic

variable {n : ℕ} {K : Set (Vec n)} {z y d : Vec n}

/-- A small positive multiple of the direction lies strictly inside the cap. -/
lemma half_pos (hK : IsCompact K) (hz : z ∈ interior K) (hd : d ≠ 0) :
    0 < half K z d := by
  have hs : ReciprocalAux.StrictPolar {(0 : Vec n)} K := by
    rintro u (rfl : u = 0) x _ w _
    simp
  obtain ⟨U, _, hU, _, h0, hV, hw⟩ := ReciprocalAux.tube isCompact_singleton hK hs
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t • d ∈ U := by
    have hc : ContinuousAt (fun t : ℝ => t • d) 0 := by fun_prop
    exact hc.continuousWithinAt.eventually
      (hU.mem_nhds (by simpa only [zero_smul] using h0 (mem_singleton (0 : Vec n))))
  obtain ⟨t, ht, htu⟩ :=
    ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and hsmall).exists
  have hdd : 0 < dotProduct d d :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (d i))
      (Ne.symm (mt dotProduct_self_eq_zero.mp hd))
  have ho : IsOpen (U ∩ {u : Vec n | 0 < dotProduct u d}) :=
    hU.inter (isOpen_lt continuous_const (continuous_id.dotProduct continuous_const))
  refine ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume ?_).ne'
    ((polarAt_isBounded hz).subset inter_subset_left).measure_lt_top.ne
  refine ⟨t • d, mem_interior_iff_mem_nhds.mpr (mem_of_superset (ho.mem_nhds ⟨htu, ?_⟩) ?_)⟩
  · change 0 < dotProduct (t • d) d
    rw [smul_dotProduct, smul_eq_mul]
    exact mul_pos ht hdd
  · exact fun u hu => ⟨fun x hx => (hw u hu.1 (x, z) (hV ⟨hx, interior_subset hz⟩)).le,
      (show 0 < dotProduct u d from hu.2).le⟩

/-- The two caps can overlap only on the kernel of a nonzero linear form. -/
lemma ae_dot_ne_zero (hd : d ≠ 0) : ∀ᵐ u ∂volume, dotProduct u d ≠ 0 := by
  let f := dotProductEquiv ℝ (Fin n) d
  have hf : LinearMap.ker f ≠ ⊤ := by
    refine mt LinearMap.ker_eq_top.mp ?_
    exact (map_ne_zero_iff _ (dotProductEquiv ℝ (Fin n)).injective).mpr hd
  rw [ae_iff]
  refine measure_mono_null ?_ (Measure.addHaar_submodule volume _ hf)
  intro u hu
  change dotProduct d u = 0
  rw [dotProduct_comm]
  exact not_ne_iff.mp hu

lemma volume_eq_halves (hz : z ∈ interior K) (hd : d ≠ 0) :
    volume.real (polarAt K z) = half K z d + half K z (-d) := by
  have hm : MeasurableSet {u : Vec n | 0 ≤ dotProduct u d} :=
    (isClosed_le continuous_const (continuous_id.dotProduct continuous_const)).measurableSet
  unfold half
  rw [← measureReal_inter_add_sdiff hm (polarAt_isBounded hz).measure_lt_top.ne]
  congr 1
  apply measureReal_congr
  filter_upwards [ae_dot_ne_zero hd] with u hu
  change (u ∈ polarAt K z ∧ ¬ 0 ≤ dotProduct u d) ↔
    (u ∈ polarAt K z ∧ 0 ≤ dotProduct u (-d))
  rw [dotProduct_neg, neg_nonneg, not_le]
  exact and_congr_right' ⟨le_of_lt, fun h => lt_of_le_of_ne h hu⟩

/-- Test at a point beyond the old center. The resulting bound on the change
of the pairing lets us contract the entire old cap into the new one. -/
lemma half_scale_le (d : Vec n) (hy : y ∈ interior K) {t : ℝ} (ht : 1 < t)
    (hw : z + (t - 1)⁻¹ • (z - y) ∈ K) :
    (t⁻¹) ^ n * half K z d ≤ half K y d := by
  have ht0 := one_pos.trans ht
  have hsub : t⁻¹ • (polarAt K z ∩ {u | 0 ≤ dotProduct u d}) ⊆
      polarAt K y ∩ {u | 0 ≤ dotProduct u d} := by
    rintro _ ⟨u, ⟨hu, hud⟩, rfl⟩
    constructor
    · intro x hx
      have h := hu _ hw
      rw [add_sub_cancel_left, dotProduct_smul, smul_eq_mul,
        inv_mul_le_iff₀ (sub_pos.mpr ht), mul_one] at h
      rw [smul_dotProduct, smul_eq_mul, inv_mul_le_iff₀ ht0, mul_one,
        ← sub_add_sub_cancel x z y, dotProduct_add]
      linarith only [hu x hx, h]
    · change 0 ≤ dotProduct (t⁻¹ • u) d
      rw [smul_dotProduct, smul_eq_mul]
      exact mul_nonneg (inv_pos.mpr ht0).le hud
  have hvol := measureReal_mono (μ := volume) hsub
    ((polarAt_isBounded hy).subset inter_subset_left).measure_lt_top.ne
  rw [Measure.real, Measure.addHaar_smul_of_nonneg _ (inv_pos.mpr ht0).le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hvol
  simpa only [half, Measure.real, Vec, Module.finrank_pi, Fintype.card_fin] using hvol

/-- For each fixed ratio above one, both test points stay in the body
when the moving center is sufficiently near the given interior center. -/
lemma continuousAt_half (d : Vec n) (hz : z ∈ interior K) :
    ContinuousAt (fun y => half K y d) z := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨t, ht, hl, hu⟩ := ReciprocalAux.choose_ratio n (half K z d) hε
  have h₁ : ∀ᶠ y in 𝓝 z, z + (t - 1)⁻¹ • (z - y) ∈ K := by
    have hc : ContinuousAt (fun y => z + (t - 1)⁻¹ • (z - y)) z := by fun_prop
    exact hc.eventually (by simpa using mem_interior_iff_mem_nhds.mp hz)
  have h₂ : ∀ᶠ y in 𝓝 z, y + (t - 1)⁻¹ • (y - z) ∈ K := by
    have hc : ContinuousAt (fun y => y + (t - 1)⁻¹ • (y - z)) z := by fun_prop
    exact hc.eventually (by simpa using mem_interior_iff_mem_nhds.mp hz)
  filter_upwards [isOpen_interior.mem_nhds hz, h₁, h₂] with y hy hy₁ hy₂
  have hlow := half_scale_le d hy ht hy₁
  have hupp := half_scale_le d hz ht hy₂
  rw [inv_pow, inv_mul_le_iff₀ (pow_pos (one_pos.trans ht) n)] at hupp
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith only [hl.trans_le hlow]
  · linarith only [hupp.trans_lt hu]

end Basic

theorem half_facts (n : ℕ) : HalfFacts n := by
  intro K z d hK hz hd
  exact ⟨Basic.half_pos hK.1 hz hd, Basic.volume_eq_halves hz hd, Basic.continuousAt_half d hz⟩

end Cap
end Zonotope
