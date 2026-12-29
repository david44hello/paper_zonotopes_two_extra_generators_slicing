-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Results

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology
namespace Zonotope

theorem localMaxOn_iff_of_improvement {X : Type*} [MetricSpace X]
    {s : Set X} {f : X → ℝ} {p : X → Prop} {c : ℝ} {a : X} (ha : a ∈ s)
    (bound : ∀ x ∈ s, f x ≤ c ∧ (f x = c ↔ p x))
    (improve : ¬ p a → ∀ ε : ℝ, 0 < ε → ∃ b ∈ s, dist b a < ε ∧ f a < f b) :
    IsLocalMaxOn f s a ↔ p a := by
  constructor
  · intro h
    change {x | f x ≤ f a} ∈ 𝓝[s] a at h
    by_contra hnp
    rw [Metric.mem_nhdsWithin_iff] at h
    rcases h with ⟨ε, hε, h_sub⟩
    rcases improve hnp ε hε with ⟨b, hb_s, hb_dist, hb_lt⟩
    have hb_ball : b ∈ Metric.ball a ε := by
      rw [Metric.mem_ball]
      exact hb_dist
    have hb_in : b ∈ {x | f x ≤ f a} := h_sub ⟨hb_ball, hb_s⟩
    exact (not_le_of_gt hb_lt) hb_in
  · intro hpa
    change {x | f x ≤ f a} ∈ 𝓝[s] a
    have hfa : f a = c := (bound a ha).2.mpr hpa
    rw [Metric.mem_nhdsWithin_iff]
    use 1, zero_lt_one
    intro x ⟨_, hxs⟩
    exact (bound x hxs).1.trans hfa.symm.le

/-- Local maximizers of the normalized covariance determinant among spanning
lists of the same length in the range of Theorem 1.1. -/
theorem localMax_iff_parallel {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n + 2)
    (a : Fin m → Vec n) (ha : Spanning a) :
    IsLocalMaxOn (fun b => iso (zone b)) {b | Spanning b} a ↔ Parallel (zone a) := by
  apply localMaxOn_iff_of_improvement (c := 1) (p := fun b => Parallel (zone b)) ha
  · exact fun b hb => (theorem_1_1 hn hm b hb).1
  · exact (theorem_1_1 hn hm a ha).2.1

end Zonotope
