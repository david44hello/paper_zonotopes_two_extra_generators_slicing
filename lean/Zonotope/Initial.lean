-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Basic
public import Zonotope.ReductionDefs

@[expose] public section
noncomputable section

open Set
namespace Zonotope

variable {n m : ℕ}

/-- A zonotope with nonempty interior has a spanning generator list. -/
theorem Zono.spanning_of_interior {a : Fin m → Vec n}
    (h : (interior (zone a)).Nonempty) : Spanning a := by
  have hsub : zone a ⊆ (Submodule.span ℝ (range a) : Set (Vec n)) := by
    rintro _ ⟨c, _, rfl⟩
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  exact Submodule.eq_top_of_nonempty_interior' _ (h.mono (interior_mono hsub))

namespace Initial

/-- Choose a basis sublist and index it by the coordinates of the ambient space. -/
private theorem frame_of_spanning {a : Fin m → Vec n} (ha : Spanning a) :
    ∃ (b : Frame n) (i : Fin n ↪ Fin m), ∀ k, a (i k) = b k := by
  obtain ⟨ι, f, hf, hspan, hind⟩ := exists_linearIndependent' ℝ a
  let B := Module.Basis.mk hind (hspan.trans ha).ge
  let e := B.indexEquiv (Pi.basisFun ℝ (Fin n))
  refine ⟨B.reindex e, ⟨f ∘ e.symm, hf.comp e.symm.injective⟩, fun k => ?_⟩
  rw [Module.Basis.reindex_apply]
  exact (Module.Basis.mk_apply hind (hspan.trans ha).ge _).symm

private def columns (b : Fin n → Vec n) (u v : Vec n) : Fin n ⊕ Fin 2 → Vec n :=
  Sum.elim b ![u, v]

/-- Pad the list with zeros, then permute the chosen basis into the first summand.
The embedding records the original order, including any original zero columns. -/
private theorem padded_frame (hm : m ≤ n + 2) {a : Fin m → Vec n} (ha : Spanning a) :
    ∃ (b : Frame n) (u v : Vec n) (e : Fin m ↪ Fin n ⊕ Fin 2),
      columns b u v ∘ e = a ∧ ∀ j ∉ range e, columns b u v j = 0 := by
  obtain ⟨b, i, hi⟩ := frame_of_spanning ha
  obtain ⟨p⟩ : Nonempty (Fin m ↪ Fin n ⊕ Fin 2) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hm)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (p ∘ i) Sum.inl
    (p.injective.comp i.injective) Sum.inl_injective
  let e := p.trans σ.toEmbedding
  let A := Function.extend e a (fun _ => 0)
  have hA (j) : A (e j) = a j := e.injective.extend_apply _ _ j
  have he (k) : e (i k) = Sum.inl k := hσ k
  refine ⟨b, A (.inr 0), A (.inr 1), e, ?_⟩
  have heq : columns b (A (.inr 0)) (A (.inr 1)) = A := by
    funext j
    cases j with
    | inl k =>
      change b k = A (.inl k)
      rw [← he, hA, hi]
    | inr k => fin_cases k <;> rfl
  rw [heq]
  exact ⟨funext hA, fun j hj => Function.extend_apply' _ _ j hj⟩

/-- A sum over the original positions can ignore precisely the zero padding. -/
private theorem sum_columns (b : Fin n → Vec n) (u v : Vec n) (e : Fin m ↪ Fin n ⊕ Fin 2)
    (hz : ∀ j ∉ range e, columns b u v j = 0) (c : Fin n ⊕ Fin 2 → ℝ) :
    (∑ j, c (e j) • columns b u v (e j)) =
      (∑ i, c (.inl i) • b i) + c (.inr 0) • u + c (.inr 1) • v := by
  calc
    _ = ∑ j, c j • columns b u v j :=
      Fintype.sum_of_injective e e.injective _ _
        (fun j hj => by rw [hz j hj, smul_zero]) (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_sum_type, Fin.sum_univ_two, ← add_assoc]
      rfl

/-- Restricting the padded list to the original positions preserves its zonotope,
even if the first summand is no longer a basis. -/
private theorem zone_columns (b : Fin n → Vec n) (u v : Vec n) (e : Fin m ↪ Fin n ⊕ Fin 2)
    (hz : ∀ j ∉ range e, columns b u v j = 0) :
    zone (columns b u v ∘ e) = pair (zone b) u v := by
  ext x
  constructor
  · rintro ⟨c, hc, rfl⟩
    let C := Function.extend e c (fun _ => 0)
    have he (j) : C (e j) = c j := e.injective.extend_apply _ _ j
    have hC (j) : C j ∈ Icc (-1 : ℝ) 1 := by
      by_cases hj : j ∈ range e
      · obtain ⟨k, rfl⟩ := hj
        rw [he]
        exact Zono.mem_box.mp hc k
      · rw [show C j = 0 from Function.extend_apply' _ _ j hj]
        norm_num
    refine ⟨_, ⟨C ∘ Sum.inl, Zono.mem_box.mpr (fun i => hC (.inl i)), rfl⟩,
      _, hC (.inr 0), _, hC (.inr 1), ?_⟩
    simpa only [Function.comp_apply, he] using sum_columns b u v e hz C
  · rintro ⟨_, ⟨c, hc, rfl⟩, r, hr, s, hs, rfl⟩
    let C : Fin n ⊕ Fin 2 → ℝ := Sum.elim c ![r, s]
    have hC (j) : C j ∈ Icc (-1 : ℝ) 1 := by
      cases j with
      | inl k => exact Zono.mem_box.mp hc k
      | inr k =>
        fin_cases k
        · exact hr
        · exact hs
    exact ⟨C ∘ e, Zono.mem_box.mpr (fun i => hC (e i)), sum_columns b u v e hz C⟩

/-- Read a first motion in the original order. Only the two extra positions can
be absent, and `First` keeps an absent position zero throughout the slide. -/
private theorem lift_columns {b : Frame n} {u v : Vec n} (e : Fin m ↪ Fin n ⊕ Fin 2)
    (hz : ∀ j ∉ range e, columns b u v j = 0) (hf : First b u v) :
    Lift (columns b u v ∘ e) := by
  have heq : zone (columns b u v ∘ e) = core b u v := zone_columns b u v e hz
  unfold Lift
  rw [heq]
  rcases hf with hp | ⟨d, β, l, r, B, U, V, hs, hB, hU, hV, hB₀, hU₀, hV₀, hmove⟩
  · exact Or.inl hp
  refine Or.inr ⟨d, β, l, r, fun t => columns (B t) (U t) (V t) ∘ e, hs, ?_, ?_, ?_⟩
  · refine continuousAt_pi.mpr fun j => ?_
    change ContinuousAt (fun t => columns (B t) (U t) (V t) (e j)) 0
    cases e j with
    | inl k => exact continuousAt_pi.mp hB k
    | inr k =>
      fin_cases k
      · exact hU
      · exact hV
  · simp only [hB₀, hU₀, hV₀]
  · intro t ht
    obtain ⟨hu, hv, hzone⟩ := hmove t ht
    have hzero (j) (hj : j ∉ range e) : columns (B t) (U t) (V t) j = 0 := by
      cases j with
      | inl k => exact (b.ne_zero k (hz _ hj)).elim
      | inr k =>
        fin_cases k
        · exact hu (hz _ hj)
        · exact hv (hz _ hj)
    have htZ := (zone_columns (B t) (U t) (V t) e hzero).trans hzone
    refine ⟨Zono.spanning_of_interior ?_, htZ⟩
    rw [htZ]
    exact ⟨_, (hs.body t ht).full⟩

end Initial

open Initial in
/-- Reduction for frames with two extras gives the same depth and a first
motion on any spanning list of at most `n + 2` generators. -/
theorem initial_reduction {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n+2)
    (a : Fin m → Vec n) (ha : Spanning a)
    (h : ∀ (b : Frame n) (u v : Vec n), Cost b u v (2*(n-1))) :
    Reduces (2*(n-1)) (zone a) ∧ Lift a := by
  -- In dimension p + 1 the frame hypothesis gives the full budget of 2p slides.
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨b, u, v, e, he, hz⟩ := padded_frame hm ha
  obtain ⟨hr, hf⟩ : Cost b u v (2*p) := h b u v
  rw [← he]
  refine ⟨?_, lift_columns e hz hf⟩
  rw [zone_columns b u v e hz]
  exact hr

end Zonotope
