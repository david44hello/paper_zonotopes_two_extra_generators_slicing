-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.Basic

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope
namespace Petty

variable {n m : ℕ} {K : Set (Vec n)}

/-- Choose the first covering ball containing a point. Outside K the
index is immaterial. The centers all belong to K. -/
theorem rounding (hK : Body K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (a : Fin m → Vec n) (q : Vec n → Fin m), Measurable q ∧
      (∀ i, a i ∈ K) ∧ ∀ x ∈ K, dist (a (q x)) x < δ := by
  classical
  obtain ⟨t, htK, ht, hcov⟩ := hK.compact.finite_cover_balls hδ
  let _ := ht.fintype
  let e := Fintype.equivFin t
  let a := fun i => (e.symm i).val
  obtain ⟨z, hz, _⟩ := Set.mem_iUnion₂.mp (hcov (interior_subset hK.full))
  let j := fun k : ℕ => if h : k < Fintype.card t then (⟨k, h⟩ : Fin _) else e ⟨z, hz⟩
  let p := fun (x : Vec n) (k : ℕ) => x ∉ K ∨ x ∈ Metric.ball (a (j k)) δ
  have hp (x : Vec n) : ∃ k, p x k := by
    by_cases hx : x ∈ K
    · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcov hx)
      let i := e ⟨y, hy⟩
      have hj : j i.val = i := dite_eq_left i.isLt
      refine ⟨i.val, Or.inr ?_⟩
      simpa only [hj, a, i, Equiv.symm_apply_apply] using hxy
    · exact ⟨0, Or.inl hx⟩
  have hm (k : ℕ) : MeasurableSet {x | p x k} :=
    hK.compact.measurableSet.compl.union Metric.isOpen_ball.measurableSet
  refine ⟨_, a, fun x => j (Nat.find (hp x)), (measurable_of_countable j).comp
    (measurable_find hp hm), fun i => htK (e.symm i).property, fun x hx => ?_⟩
  rw [dist_comm]
  exact Metric.mem_ball.mp ((Nat.find_spec (hp x)).resolve_left (not_not.mpr hx))

/-- Uniform continuity controls the error of integration for any two
coupled random variables in the same compact set. -/
private theorem integral_modulus {S : Type} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] {C : Set S} (hC : IsCompact C) {F : S → ℝ} (hF : Continuous F)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ f g : Ω → S, Measurable f → Measurable g →
      (∀ᵐ x ∂μ, f x ∈ C ∧ g x ∈ C ∧ dist (f x) (g x) < δ) →
      dist (∫ x, F (f x) ∂μ) (∫ x, F (g x) ∂μ) ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp
    (hC.uniformContinuousOn_of_continuous hF.continuousOn) ε hε
  refine ⟨δ, hδ, fun f g hf hg hfg => ?_⟩
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hF.continuousOn
  have hint (u : Ω → S) (hu : Measurable u) (huC : ∀ᵐ x ∂μ, u x ∈ C) :
      Integrable (fun x => F (u x)) μ :=
    (integrable_const M).mono' (hF.measurable.comp hu).aestronglyMeasurable
      (huC.mono fun x hx => hM _ hx)
  rw [dist_eq_norm, ← integral_sub (hint f hf (hfg.mono fun _ h => h.1))
    (hint g hg (hfg.mono fun _ h => h.2.1))]
  have hbound : ∀ᵐ x ∂μ, ‖F (f x) - F (g x)‖ ≤ ε := by
    filter_upwards [hfg] with x hx
    rw [← dist_eq_norm]
    exact (h _ hx.1 _ hx.2.1 hx.2.2).le
  simpa using norm_integral_le_of_norm_le_const hbound

/-- The absolute first moment of the projection in direction u. -/
def moment {α : Type} [MeasurableSpace α] (μ : Measure α) (a : α → Vec n) (u : Vec n) :
    ℝ := ∫ i, |dotProduct u (a i)| ∂μ

theorem moment_smul {α : Type} [MeasurableSpace α] (μ : Measure α) (a : α → Vec n)
    (c : ℝ) (u : Vec n) : moment μ a (c • u) = |c| * moment μ a u := by
  simp only [moment, smul_dotProduct, smul_eq_mul, abs_mul, integral_const_mul]

theorem moment_zero {α : Type} [MeasurableSpace α] (μ : Measure α) (a : α → Vec n) :
    moment μ a 0 = 0 := by simp [moment]


/-- Varying both the direction and the sample by less than δ
changes the moment by at most ε. -/
private theorem moment_modulus (hK : Body K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u ∈ Metric.sphere (0 : Vec n) 1, ∀ v ∈ Metric.sphere (0 : Vec n) 1,
      dist u v < δ → ∀ Q : Vec n → Vec n, Measurable Q →
      (∀ x ∈ K, Q x ∈ K ∧ dist (Q x) x < δ) →
      dist (moment (uniform K) Q u) (moment (uniform K) id v) ≤ ε := by
  let _ := hK.prob
  have hc := (isCompact_sphere (0 : Vec n) 1).prod hK.compact
  have hf : Continuous (fun p : Vec n × Vec n => |dotProduct p.1 p.2|) :=
    (continuous_fst.dotProduct continuous_snd).abs
  obtain ⟨δ, hδ, h⟩ := integral_modulus hc hf (uniform K) hε
  refine ⟨δ, hδ, fun u hu v hv huv Q hQ hQK =>
    h (fun x => (u, Q x)) (fun x => (v, x)) (measurable_const.prodMk hQ)
      (measurable_const.prodMk measurable_id) ?_⟩
  filter_upwards [hK.ae] with x hx
  exact ⟨⟨hu, (hQK x hx).1⟩, ⟨hv, hx⟩, Prod.dist_eq.trans_lt (max_lt huv (hQK x hx).2)⟩

private theorem moment_pos (hK : Body K) (u : Vec n) (hu : u ≠ 0) :
    0 < moment (uniform K) id u := by
  have ht : Tendsto (fun t : ℝ => t • u) (𝓝[≠] 0) (𝓝 (0 : Vec n)) := by
    have hc : Continuous (fun t : ℝ => t • u) := continuous_id.smul continuous_const
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hi : ∀ᶠ x in 𝓝 (0 : Vec n), x ∈ interior K := isOpen_interior.mem_nhds hK.full
  obtain ⟨t, htK, ht0⟩ := ((ht.eventually hi).and self_mem_nhdsWithin).exists
  have hne : |dotProduct u (t • u)| ≠ 0 := by
    rw [dotProduct_smul, smul_eq_mul]
    exact abs_ne_zero.mpr (mul_ne_zero ht0 (mt dotProduct_self_eq_zero.mp hu))
  have hc : Continuous (fun x : Vec n => |dotProduct u x|) :=
    (continuous_const.dotProduct continuous_id).abs
  unfold moment
  rw [uniform_avg, avg]
  apply div_pos _ hK.pos
  apply (integral_pos_iff_support_of_nonneg (fun x => abs_nonneg (dotProduct u x))
    (hc.continuousOn.integrableOn_compact hK.compact)).mpr
  rw [Measure.restrict_apply hc.isOpen_support.measurableSet]
  exact Measure.measure_pos_of_mem_nhds _ (inter_mem (hc.isOpen_support.mem_nhds hne)
    (mem_interior_iff_mem_nhds.mp htK))

/-- A common positive lower bound allows absolute approximation errors
to be converted to multiplicative errors, even when the sphere is empty. -/
theorem moment_lower (hK : Body K) :
    ∃ r > 0, ∀ u ∈ Metric.sphere (0 : Vec n) 1, r ≤ moment (uniform K) id u := by
  apply (isCompact_sphere (0 : Vec n) 1).exists_forall_le'
  · apply Metric.continuousOn_iff.mpr
    intro v hv ε hε
    obtain ⟨δ, hδ, h⟩ := moment_modulus hK (half_pos hε)
    refine ⟨δ, hδ, fun u hu huv => lt_of_le_of_lt
      (h u hu v hv huv id measurable_id fun x hx => ⟨hx, ?_⟩) (half_lt_self hε)⟩
    simpa
  · intro u hu
    apply moment_pos hK
    rintro rfl
    simp at hu

/-- The pushforward by q is close to the original law, uniformly in the
projection direction. -/
theorem support_approx (hK : Body K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {m : ℕ} (a : Fin m → Vec n) (q : Vec n → Fin m), Measurable q →
      (∀ i, a i ∈ K) → (∀ x ∈ K, dist (a (q x)) x < δ) →
      ∀ u ∈ Metric.sphere (0 : Vec n) 1,
        dist (moment ((uniform K).map q) a u) (moment (uniform K) id u) ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := moment_modulus hK hε
  refine ⟨δ, hδ, ?_⟩
  intro m a q hq ha hd u hu
  unfold moment
  rw [integral_map hq.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
  exact h u hu u hu (by simpa) (a ∘ q) ((measurable_of_finite _).comp hq)
    (fun x hx => ⟨ha _, hd x hx⟩)


/-- For independent samples the discrete law is the product of the
pushforwards. The error is uniform over tuples in the compact product. -/
theorem determinant_approx (hK : Body K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {m : ℕ} (a : Fin m → Vec n) (q : Vec n → Fin m), Measurable q →
      (∀ i, a i ∈ K) → (∀ x ∈ K, dist (a (q x)) x < δ) →
      dist (∫ I : Fin n → Fin m, |detCols (a ∘ I)|
              ∂Measure.pi (fun _ => (uniform K).map q))
        (∫ X : Fin n → Vec n, |detCols X| ∂Samples K n) ≤ ε := by
  let _ := hK.prob
  let μ := fun _ : Fin n => uniform K
  have hc : IsCompact {X : Fin n → Vec n | ∀ i, X i ∈ K} :=
    isCompact_pi_infinite fun _ => hK.compact
  have hf : Continuous (fun X : Fin n → Vec n => |detCols X|) :=
    (continuous_matrix (f := fun X : Fin n → Vec n => Zono.matrix X)
      fun i j => (continuous_apply i).comp (continuous_apply j)).matrix_det.abs
  obtain ⟨δ, hδ, h⟩ := integral_modulus hc hf (Measure.pi μ) hε
  refine ⟨δ, hδ, ?_⟩
  intro m a q hq ha hd
  let Q := fun X : Fin n → Vec n => fun i => q (X i)
  have hQ : Measurable Q := by unfold Q; fun_prop
  have heq : (Measure.pi μ).map Q = Measure.pi (fun _ : Fin n => (uniform K).map q) :=
    Measure.pi_map_pi (μ := μ) (f := fun _ => q) fun _ => hq.aemeasurable
  rw [← heq, integral_map hQ.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
  refine h (fun X => a ∘ Q X) id
    ((measurable_of_finite (fun I : Fin n → Fin m => a ∘ I)).comp hQ) measurable_id ?_
  have hae : ∀ᵐ X ∂Measure.pi μ, ∀ i, X i ∈ K :=
    (eventually_pi (f := fun i => ae (μ i)) (p := fun _ x => x ∈ K)
      (fun _ => hK.ae)).filter_mono Measure.ae_pi_le_pi
  filter_upwards [hae] with X hX
  exact ⟨fun _ => ha _, hX, (dist_pi_lt_iff hδ).mpr fun i => hd _ (hX i)⟩

end Petty
end Zonotope
