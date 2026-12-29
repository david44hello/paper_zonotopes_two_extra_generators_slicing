-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.Block

@[expose] public section
noncomputable section

open Set
open scoped Pointwise
namespace Zonotope

namespace Distinguished

variable {n m : ℕ} {P K : Set (Vec n)}

/-- A depth allowance can be increased uniformly, including below a slide. -/
theorem pad {R : Set (Vec n) → Prop} {D : ℕ} (ht : Tree R D K) (d : ℕ) :
    Tree R (d + D) K := by
  induction ht with
  | leaf hb hr => exact Tree.leaf hb hr
  | node sl _ _ l r => exact Tree.node sl l r

/-- Graft a tree onto each terminal body, adding the two depth bounds. -/
theorem graft {R S : Set (Vec n) → Prop} {D d : ℕ} (ht : Tree R D K)
    (step : ∀ L, Body L → R L → Tree S d L) : Tree S (D+d) K := by
  induction ht with
  | leaf hb hr => exact pad (step _ hb hr) _
  | node sl _ _ l r =>
    rw [Nat.succ_add]
    exact Tree.node sl l r

theorem outside_le (x : Vec n) (a : Fin m → Vec n) : outside x a ≤ m := by
  have hs : linesOf a \ {line x} ⊆ (fun i => line (a i)) '' univ := by
    rintro _ ⟨⟨i, _, rfl⟩, _⟩
    exact ⟨i, mem_univ _, rfl⟩
  exact (ncard_le_ncard hs).trans
    ((ncard_image_le (finite_univ : (univ : Set (Fin m)).Finite)).trans (by simp))

theorem zone_cons (x : Vec n) (a : Fin m → Vec n) :
    zone (Fin.cons x a) = zone a + seg x := by
  rw [Zono.eq_add_segment_tail]
  simp [seg]

theorem span_cons (x : Vec n) (a : Fin m → Vec n) :
    ambient (range (Fin.cons x a : Fin (m+1) → Vec n)) = line x ⊔ ambient (range a) := by
  simp only [Fin.range_cons, ambient, line, Submodule.span_insert]

theorem seg_neg (x : Vec n) : seg (-x) = seg x := by
  simp only [seg, neg_neg, segment_symm ℝ x (-x)]

theorem seg_abs (c : ℝ) (x : Vec n) : seg (|c| • x) = seg (c • x) := by
  rcases le_total 0 c with h | h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h, neg_smul, seg_neg]

theorem seg_smul (c : ℝ) (x : Vec n) : seg (c • x) = c • seg x := by
  let L : Vec n →ₗ[ℝ] Vec n := c • LinearMap.id
  change _ = L.toAffineMap '' segment ℝ (-x) x
  rw [image_segment]
  simp [L, seg]

theorem seg_add (x : Vec n) {γ : ℝ} (hγ : 0 ≤ γ) :
    seg x + seg (γ • x) = seg ((1 + γ) • x) := by
  have cv : Convex ℝ (seg x) := convex_segment _ _
  rw [seg_smul, seg_smul, cv.add_smul zero_le_one hγ, one_smul]

theorem seg_zero (P : Set (Vec n)) : P + seg 0 = P := by
  simp [seg]

theorem zero_seg (x : Vec n) : (0 : Vec n) ∈ seg x := by
  rw [seg, centered_segment_eq_image]
  exact ⟨0, by simp, zero_smul _ _⟩

theorem seg_base (hp : BasePoly P) (x : Vec n) : BasePoly (P + seg x) := by
  refine ⟨hp.slabs.add_segment x, hp.compact.add ?_, hp.convex.add (convex_segment _ _),
    ⟨0, hp.zero, 0, zero_seg x, add_zero _⟩⟩
  rw [seg, centered_segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

theorem zone_base (hp : BasePoly P) (b : Fin m → Vec n) : BasePoly (P + zone b) := by
  induction m with
  | zero =>
    have hz : zone b = {0} := by
      ext x
      constructor
      · rintro ⟨c, _, rfl⟩
        simp
      rintro rfl
      exact ⟨0, Zono.mem_box.mpr (fun i => Fin.elim0 i), by simp⟩
    simpa [hz] using hp
  | succ m ih =>
    rw [Zono.eq_add_segment_tail, ← add_assoc]
    exact seg_base (ih _) _

theorem span_add {V : Set (Vec n)} (hp : (0 : Vec n) ∈ P) (hv : (0 : Vec n) ∈ V) :
    ambient (P + V) = ambient P ⊔ ambient V := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le
    (Submodule.span_mono (Set.subset_add_left _ hv))
    (Submodule.span_mono (Set.subset_add_right _ hp)))
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact Submodule.mem_sup.mpr ⟨_, Submodule.subset_span hx, _, Submodule.subset_span hy, rfl⟩

theorem span_seg (x : Vec n) : ambient (seg x) = line x := by
  refine le_antisymm (Submodule.span_le.mpr ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span (right_mem_segment ..)))
  rw [seg, centered_segment_eq_image]
  rintro _ ⟨t, _, rfl⟩
  exact Submodule.mem_span_singleton.mpr ⟨t, rfl⟩

theorem span_add_seg (hp : (0 : Vec n) ∈ P) (x : Vec n) :
    ambient (P + seg x) = ambient P ⊔ line x := by
  rw [span_add hp (zero_seg x), span_seg]

theorem zero_zone (b : Fin m → Vec n) : (0 : Vec n) ∈ zone b :=
  ⟨0, Zono.mem_box.mpr (by simp), by simp⟩

theorem span_zone (b : Fin m → Vec n) : ambient (zone b) = ambient (range b) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨c, _, rfl⟩
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span ⟨fun j => if i = j then 1 else 0,
    Zono.mem_box.mpr (fun j => by split <;> simp), by simp [ite_smul]⟩

theorem span_body (hb : Body K) : ambient K = ⊤ := by
  exact Submodule.eq_top_of_nonempty_interior' _ ⟨0, interior_mono
    (Submodule.subset_span : K ⊆ (ambient K : Set (Vec n))) hb.full⟩

theorem line_le {x : Vec n} {V : Submodule ℝ (Vec n)} (hx : x ∈ V) : line x ≤ V :=
  (Submodule.span_singleton_le_iff_mem _ _).mpr hx

theorem mem_line (x : Vec n) : x ∈ line x :=
  Submodule.mem_span_singleton.mpr ⟨1, one_smul _ _⟩

/-- Moving the generator by a vector in the old span leaves the enlargement unchanged. -/
theorem sup_shift {V : Submodule ℝ (Vec n)} {x : Vec n} (hx : x ∈ V) (z : Vec n) :
    V ⊔ line (x + z) = V ⊔ line z := by
  refine le_antisymm (sup_le le_sup_left (line_le ?_)) (sup_le le_sup_left (line_le ?_))
  · exact Submodule.mem_sup.mpr ⟨x, hx, z, mem_line _, rfl⟩
  exact Submodule.mem_sup.mpr ⟨-x, V.neg_mem hx, x + z, mem_line _, neg_add_cancel_left ..⟩

end Distinguished

end Zonotope
