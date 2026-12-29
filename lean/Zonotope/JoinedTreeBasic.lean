-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.Block
public import Zonotope.Reduction

@[expose] public section
noncomputable section

open Set
open scoped Pointwise
namespace Zonotope

namespace JoinedTree

variable {n m d p : ℕ} {K L : Set (Vec n)}

theorem tree_mono {P : Set (Vec n) → Prop} {D E : ℕ}
    (h : Tree P D K) (hle : D ≤ E) : Tree P E K := by
  induction h generalizing E with
  | leaf hb hx => exact Tree.leaf hb hx
  | node s _ _ hl hr =>
    cases E with
    | zero => omega
    | succ E => exact Tree.node s (hl (by omega)) (hr (by omega))

/-- Continue at every leaf, with a common allowance for both branches. -/
theorem graft {P : Set (Vec n) → Prop} {D E : ℕ}
    (h : Tree P D K) (f : ∀ X, Body X → P X → Reduces E X) :
    Reduces (D + E) K := by
  induction h with
  | leaf hb hx => exact tree_mono (f _ hb hx) (Nat.le_add_left _ _)
  | node s _ _ hl hr =>
    rw [Nat.succ_add]
    exact Tree.node s hl hr

theorem zone_nil (a : Fin 0 → Vec n) : zone a = 0 := by
  ext x
  constructor
  · rintro ⟨c, _, rfl⟩
    simp
  · intro hx
    exact ⟨0, Zono.mem_box.mpr (fun i => Fin.elim0 i), by simp [Set.mem_zero.mp hx]⟩

theorem zone_cons (a : Fin m → Vec n) (v : Vec n) :
    zone (Fin.cons v a : Fin (m+1) → Vec n) = zone a + seg v := by
  rw [Zono.eq_add_segment_tail]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem zone_add (a : Fin m → Vec n) (b : Fin d → Vec n) :
    ∃ c : Fin (m+d) → Vec n, zone a + zone b = zone c := by
  induction d with
  | zero => exact ⟨a, by rw [zone_nil, add_zero]⟩
  | succ d ih =>
    obtain ⟨c, hc⟩ := ih (fun i => b i.succ)
    refine ⟨Fin.cons (b 0) c, ?_⟩
    rw [Zono.eq_add_segment_tail b, ← add_assoc, hc, zone_cons]

theorem zero_zone (a : Fin m → Vec n) : (0 : Vec n) ∈ zone a :=
  ⟨0, Zono.mem_box.mpr (fun _ => by simp), by simp⟩

theorem ambient_zone (a : Fin m → Vec n) : ambient (zone a) = ambient (range a) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨c, _, rfl⟩
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  · apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, Zono.mem_box.mpr (fun j => ?_), ?_⟩
    · by_cases h : j = i <;> simp [h]
    · simp [Pi.single_apply, ite_smul]

theorem zero_seg (x : Vec n) : (0 : Vec n) ∈ seg x := by
  rw [seg, centered_segment_eq_image]
  exact ⟨0, by simp, by simp⟩

theorem ambient_seg (x : Vec n) : ambient (seg x) = line x := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rw [seg, centered_segment_eq_image]
    rintro _ ⟨t, _, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨t, rfl⟩
  · apply Submodule.span_mono
    exact singleton_subset_iff.mpr (right_mem_segment ℝ _ _)

theorem ambient_add (hK : (0 : Vec n) ∈ K) (hL : (0 : Vec n) ∈ L) :
    ambient (K + L) = ambient K ⊔ ambient L := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact Submodule.mem_sup.mpr
      ⟨x, Submodule.subset_span hx, y, Submodule.subset_span hy, rfl⟩
  · apply sup_le
    · exact Submodule.span_mono fun x hx => ⟨x, hx, 0, hL, add_zero _⟩
    · exact Submodule.span_mono fun y hy => ⟨0, hK, y, hy, zero_add _⟩

theorem ambient_body (h : Body K) : ambient K = ⊤ :=
  Submodule.eq_top_of_nonempty_interior' _
    ⟨0, interior_mono (show K ⊆ ↑(ambient K) from Submodule.subset_span) h.full⟩

theorem range_bound {α : Type} (f : Fin m → α) : (range f).ncard ≤ m := by
  simpa using Set.ncard_image_le (s := Set.univ) (f := f)

theorem rank_zone (a : Fin m → Vec n) : Module.finrank ℝ (ambient (zone a)) ≤ m := by
  rw [ambient_zone]
  exact (finrank_span_le_ncard _ (finite_range a)).trans (range_bound a)

def IsZone (K : Set (Vec n)) : Prop := ∃ m, ∃ a : Fin m → Vec n, K = zone a

theorem isZone_zero (n : ℕ) : IsZone (0 : Set (Vec n)) :=
  ⟨0, Fin.elim0, (zone_nil _).symm⟩

theorem isZone_seg (x : Vec n) : IsZone (seg x) := by
  refine ⟨1, Fin.cons x (Fin.elim0 : Fin 0 → Vec n), ?_⟩
  rw [zone_cons, zone_nil, zero_add]

theorem IsZone.add (hK : IsZone K) (hL : IsZone L) : IsZone (K + L) := by
  obtain ⟨m, a, rfl⟩ := hK
  obtain ⟨r, b, rfl⟩ := hL
  exact ⟨_, zone_add a b⟩

theorem IsZone.base (hK : IsZone K) : BasePoly K := by
  obtain ⟨_, a, rfl⟩ := hK
  exact ⟨HPoly.zone a, Zono.compact a, Zono.convex a, zero_zone a⟩

/-- If the original base and the new dimensions account for all but d
dimensions, d detached intervals can enlarge the base without enlarging
its intersection with the attached space. Fullness supplies the reverse
dimension estimate, including at the endpoints of earlier slides. -/
theorem attach_intervals {Q : Set (Vec n)} {U : Submodule ℝ (Vec n)}
    {e : Vec n} {a : Fin m → Vec n} {b : Fin d → Vec n}
    (hQ : IsZone Q) (he : e ≠ 0) (heQ : line e ≤ ambient Q)
    (hU : Module.finrank ℝ U = p + 1)
    (hc : line e ⊔ ambient (range a) = U)
    (hd : Module.finrank ℝ (ambient Q) + d + p = n)
    (h : Body (Q + zone b + zone a)) :
    Attached (Q + zone b) e p U a := by
  have hP : BasePoly (Q + zone b) := (hQ.add ⟨_, b, rfl⟩).base
  have hall := ambient_body h
  rw [ambient_add hP.zero (zero_zone a), ambient_zone] at hall
  have htop : U ⊔ ambient (Q + zone b) = ⊤ := by
    apply top_unique
    rw [← hall, ← hc]
    exact sup_le le_sup_right (le_sup_right.trans le_sup_left)
  refine ⟨hP, he, hU, ?_, htop, hc⟩
  have hb := ambient_add hQ.base.zero (zero_zone b)
  have hl : line e ≤ U ⊓ ambient (Q + zone b) := by
    rw [← hc, hb]
    exact le_inf le_sup_left (heQ.trans le_sup_left)
  apply (Submodule.eq_of_le_of_finrank_le hl _).symm
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq U (ambient (Q + zone b))
  rw [htop, finrank_top, hU, hb] at hdim
  have hn : Module.finrank ℝ (Vec n) = n := by simp [Vec]
  have hbound := Submodule.finrank_add_le_finrank_add_finrank
    (ambient Q) (ambient (zone b))
  rw [hb, show Module.finrank ℝ (line e) = 1 from finrank_span_singleton he]
  have := rank_zone b
  omega

/-- The root base and its returned segment merge into one interval.
The resulting n-column zonotope is a parallelotope by fullness. -/
theorem root_terminal {e : Vec n} {b : Fin d → Vec n}
    (hd : 1 + d + p = n) (h : Body K) (hr : Returns (seg e + zone b) e p K) :
    Parallel K := by
  obtain ⟨t, _, c, rfl⟩ := hr
  obtain ⟨a, ha⟩ := zone_add b c
  have hz : seg (0 : Vec n) = 0 := by
    rw [seg, neg_zero, segment_same]
    rfl
  have hg : seg e + zone b + seg (t • e) + zone c =
      zone (Fin.cons ((1 + |t|) • e) a : Fin (d + p + 1) → Vec n) := by
    rw [zone_cons, ← ha]
    calc
      _ = pair (zone b + zone c) e (t • e) := by
        rw [pair_eq_add_segments, ← seg, ← seg]
        ac_rfl
      _ = _ := by
        rw [Reduction.merge, pair_eq_add_segments, ← seg, ← seg, hz, add_zero]
  rw [hg] at h ⊢
  have box {r : ℕ} (hr : r = n) (a : Fin r → Vec n) (hb : Body (zone a)) :
      Parallel (zone a) := by
    subst r
    exact Reduction.parallel_zone a hb
  exact box (by omega) _ h

end JoinedTree
end Zonotope
