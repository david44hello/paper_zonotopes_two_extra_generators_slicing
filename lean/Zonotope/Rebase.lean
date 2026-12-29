-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Shadow
public import Zonotope.Reciprocal

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

variable {n N : ℕ}

/-- Two different parallel trajectories can meet at at most one time.
Avoiding all such times for a countable set gives a single-valued speed. -/
theorem rebase_lines (S : Set (Vec n × ℝ)) (hc : S.Countable) (d : Vec n) (hne : d ≠ 0) :
    ∃ t : ℝ, Set.InjOn (fun p : Vec n × ℝ => p.1 + (t*p.2) • d) S := by
  let bad (p q : Vec n × ℝ) := {t : ℝ | p ≠ q ∧
    p.1 + (t*p.2) • d = q.1 + (t*q.2) • d}
  have each (p q : Vec n × ℝ) : (bad p q).Countable := by
    apply Set.Subsingleton.countable
    intro t ht s hs
    rcases ht with ⟨hne',he⟩
    rcases hs with ⟨_,he'⟩
    have hdiff : ((t-s)*(p.2-q.2)) • d = 0 := by
      have hh := congrArg₂ (· - ·) he he'
      simp only [add_sub_add_left_eq_sub, ← sub_smul] at hh
      rw [show (t-s)*(p.2-q.2) = (t*p.2 - s*p.2) - (t*q.2 - s*q.2) by ring,
        sub_smul,hh,sub_self]
    rcases mul_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hne) with h|h
    · exact sub_eq_zero.mp h
    · have heq := sub_eq_zero.mp h
      rw [heq] at he
      exact (hne' (Prod.ext (add_right_cancel he) heq)).elim
  have allbad : (⋃ p ∈ S, ⋃ q ∈ S, bad p q).Countable :=
    hc.biUnion fun p _ => hc.biUnion fun q _ => each p q
  have ex : ∃ t : ℝ, t ∉ ⋃ p ∈ S, ⋃ q ∈ S, bad p q := by
    by_contra! h
    exact Set.not_countable_univ (allbad.mono fun x _ => h x)
  obtain ⟨t,ht⟩ := ex
  refine ⟨t,fun p hp q hq he => ?_⟩
  by_contra hn
  exact ht (mem_biUnion hp (mem_biUnion hq ⟨hn,he⟩))

theorem polar_shadow (hMR : Published.MeyerReisner) (hn : 1 ≤ n)
    {C : Set (Vec N)} (hC : IsCompact C) (hc : Convex ℝ C) (hne : C.Nonempty)
    (X : Vec N →ₗ[ℝ] Vec n) (b : Vec N →ₗ[ℝ] ℝ) (d : Vec n) :
    ConvexOn ℝ univ (fun t : ℝ => reciprocal ((fun c => X c + (t * b c) • d) '' C)) :=
  convexOn_reciprocal_rankOne hMR hn rebase_lines continuous_reciprocal hC hc hne X b d

end Zonotope
