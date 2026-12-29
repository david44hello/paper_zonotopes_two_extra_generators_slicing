-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.PlaneCoords
public import Zonotope.Terminal

@[expose] public section
noncomputable section

open Set
open scoped Pointwise
namespace Zonotope

namespace Plane

variable {n : ℕ} {P K : Set (Vec n)} {e g x : Vec n}
  {S : Finset ℝ} {w : ℝ → ℝ} {t : ℝ}

/-- A sum with at most one segment for each slope. The segment on e can vanish. -/
def pile (P : Set (Vec n)) (e g : Vec n) (t : ℝ) (w : ℝ → ℝ) (S : Finset ℝ) :=
  P + seg (t • e) + ∑ s ∈ S, seg (w s • ray e g s)

def Packed (P : Set (Vec n)) (e g : Vec n) (S : Finset ℝ) (K : Set (Vec n)) : Prop :=
  ∃ (t : ℝ) (w : ℝ → ℝ), (∀ s ∈ S, 0 < w s) ∧ K = pile P e g t w S

theorem seg_zero : seg (0 : Vec n) = 0 := by
  rw [seg, neg_zero, segment_same, Set.singleton_zero]

theorem seg_neg (x : Vec n) : seg (-x) = seg x := by
  rw [seg, neg_neg, segment_symm, seg]

theorem seg_abs (c : ℝ) (x : Vec n) : seg (|c| • x) = seg (c • x) := by
  rcases le_total 0 c with h | h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h, neg_smul, seg_neg]

theorem merge_segments (x : Vec n) (a c : ℝ) :
    ∃ b : ℝ, (0 < a → 0 < b) ∧ seg (a • x) + seg (c • x) = seg (b • x) := by
  by_cases ha : a = 0
  · exact ⟨c, by simp [ha], by rw [ha, zero_smul, seg_zero, zero_add]⟩
  refine ⟨(1 + |c / a|) * a, fun hp => by positivity, ?_⟩
  have h := Reduction.merge (0 : Set (Vec n)) (a • x) (c / a)
  rw [pair_eq_add_segments, pair_eq_add_segments, zero_add, zero_add,
    smul_smul, div_mul_cancel₀ _ ha, smul_smul] at h
  exact h.trans (show _ + seg (0 : Vec n) = _ by rw [seg_zero, add_zero])

theorem pile_erase {s : ℝ} (hs : s ∈ S) :
    pile P e g t w S = pile P e g t w (S.erase s) + seg (w s • ray e g s) := by
  unfold pile
  rw [← Finset.sum_erase_add S (fun r => seg (w r • ray e g r)) hs, ← add_assoc]

theorem pile_congr {z : ℝ → ℝ} (h : ∀ s ∈ S, w s = z s) :
    pile P e g t w S = pile P e g t z S := by
  unfold pile
  congr 1
  exact Finset.sum_congr rfl fun s hs => by rw [h s hs]

theorem Packed.add_line (h : Packed P e g S K) (c : ℝ) :
    Packed P e g S (K + seg (c • e)) := by
  obtain ⟨t, w, hw, rfl⟩ := h
  obtain ⟨b, _, he⟩ := merge_segments e t c
  refine ⟨b, w, hw, ?_⟩
  unfold pile
  rw [add_right_comm, add_assoc P, he]

theorem Packed.add_ray (h : Packed P e g S K) (s c : ℝ) (hc : c ≠ 0) :
    Packed P e g (insert s S) (K + seg (c • ray e g s)) := by
  obtain ⟨t, w, hw, rfl⟩ := h
  by_cases hs : s ∈ S
  · rw [Finset.insert_eq_of_mem hs]
    obtain ⟨b, hb, he⟩ := merge_segments (ray e g s) (w s) c
    refine ⟨t, Function.update w s b, ?_, ?_⟩
    · intro r hr
      by_cases h : r = s
      · simpa [h] using hb (hw s hs)
      simpa [h] using hw r hr
    rw [pile_erase hs, pile_erase (w := Function.update w s b) hs, add_assoc, he,
      Function.update_self]
    exact congrArg (· + seg (b • ray e g s))
      (pile_congr fun r hr => (Function.update_of_ne (Finset.mem_erase.mp hr).1 _ _).symm)
  refine ⟨t, Function.update w s |c|, ?_, ?_⟩
  · intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · simpa using abs_pos.mpr hc
    have h : r ≠ s := fun he => hs (he ▸ hr)
    simpa [h] using hw r hr
  rw [pile_erase (Finset.mem_insert_self s S), Finset.erase_insert hs,
    Function.update_self, seg_abs]
  exact congrArg (· + seg (c • ray e g s)) (pile_congr fun r hr =>
    (Function.update_of_ne (show r ≠ s from fun he => hs (he ▸ hr)) _ _).symm)

/-- Inserting a vector creates at most one slope, and any new slope
represents the line of that nonzero vector. -/
theorem Packed.insert_vector (h : Packed P e g S K) (hx : x ∈ line g ⊔ line e) :
    ∃ T : Finset ℝ, Packed P e g T (K + seg x) ∧ T.card ≤ S.card + 1 ∧
      ∀ s ∈ T, s ∈ S ∨ (x ≠ 0 ∧ line (ray e g s) = line x) := by
  rcases decompose hx with ⟨c, rfl⟩ | ⟨s, c, hc, rfl⟩
  · exact ⟨S, h.add_line c, Nat.le_succ _, fun _ hs => Or.inl hs⟩
  by_cases hz : ray e g s = 0
  · rw [hz, smul_zero, seg_zero, add_zero]
    exact ⟨S, h, Nat.le_succ _, fun _ hs => Or.inl hs⟩
  refine ⟨insert s S, h.add_ray s c hc, Finset.card_insert_le _ _, fun r hr => ?_⟩
  rcases Finset.mem_insert.mp hr with rfl | hr
  · exact Or.inr ⟨smul_ne_zero hc hz, (Submodule.span_singleton_smul_eq hc.isUnit _).symm⟩
  exact Or.inl hr

end Plane
end Zonotope
