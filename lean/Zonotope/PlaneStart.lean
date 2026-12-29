-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.PlanePack

@[expose] public section
noncomputable section

open Set
open scoped Pointwise
namespace Zonotope

namespace Plane

variable {n m : ℕ} {P K V : Set (Vec n)} {e g : Vec n} {f : Vec n →ₗ[ℝ] ℝ}
  {U : Submodule ℝ (Vec n)} {a : Fin m → Vec n} {S : Finset ℝ}

theorem zone_empty (a : Fin 0 → Vec n) : zone a = 0 := by
  rw [← Set.singleton_zero]
  ext x
  constructor
  · rintro ⟨c, _, rfl⟩
    simp
  rintro rfl
  exact ⟨0, Zono.mem_box.mpr (fun i => Fin.elim0 i), by simp⟩

theorem zone_one (x : Vec n) : zone (fun _ : Fin 1 => x) = seg x := by
  rw [Zono.eq_add_segment_tail, zone_empty, zero_add]

theorem Packed.terminal (h : Packed P e g S K) (hS : S.card ≤ 1) : Returns P e 1 K := by
  obtain ⟨t, w, _, rfl⟩ := h
  refine ⟨|t|, abs_nonneg _, ?_⟩
  unfold pile
  rw [seg_abs]
  rcases Nat.eq_zero_or_pos S.card with he | hp
  · refine ⟨fun _ => 0, ?_⟩
    rw [Finset.card_eq_zero.mp he, Finset.sum_empty, zone_one, seg_zero]
  obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hS hp)
  exact ⟨fun _ => w s • ray e g s, by rw [Finset.sum_singleton, zone_one]⟩

theorem pack_zone (P : Set (Vec n)) (h : ∀ i, a i ∈ line g ⊔ line e) :
    ∃ S, Packed P e g S (P + zone a) ∧ ∀ s ∈ S, line (ray e g s) ∈ linesOf a := by
  induction m with
  | zero =>
    refine ⟨∅, ⟨0, 0, by simp, ?_⟩, by simp⟩
    rw [zone_empty, pile, zero_smul, seg_zero, Finset.sum_empty, add_zero, add_zero]
  | succ m ih =>
    obtain ⟨S, hp, hS⟩ := ih (a := fun i : Fin m => a i.succ) (fun i => h i.succ)
    obtain ⟨T, ht, _, hT⟩ := hp.insert_vector (h 0)
    rw [Zono.eq_add_segment_tail, ← add_assoc]
    refine ⟨T, ht, fun s hs => ?_⟩
    rcases hT s hs with hs | ⟨hne, heq⟩
    · obtain ⟨i, hi, heq⟩ := hS s hs
      exact ⟨i.succ, hi, heq⟩
    exact ⟨0, hne, heq⟩

/-- The only directions introduced by packing come from nonzero input vectors.
Injectivity of the slope coordinate gives the required bound even with repeats. -/
theorem packed_count (h : Coords P e g f) (a : Fin m → Vec n)
    (ha : ∀ i, a i ∈ line g ⊔ line e) :
    ∃ S, Packed P e g S (P + zone a) ∧ S.card ≤ outside e a := by
  obtain ⟨S, hp, hs⟩ := pack_zone P ha
  refine ⟨S, hp, ?_⟩
  have hf : (linesOf a).Finite := by
    refine (Set.finite_range (fun i => line (a i))).subset ?_
    rintro L ⟨i, _, heq⟩
    exact ⟨i, heq.symm⟩
  rw [← Set.ncard_coe_finset, outside]
  exact Set.ncard_le_ncard_of_injOn (fun s => line (ray e g s))
    (fun s hmem => ⟨hs s hmem, h.out s⟩) h.inj.injOn hf.sdiff

theorem zero_seg (x : Vec n) : (0 : Vec n) ∈ seg x := by
  rw [seg, centered_segment_eq_image]
  exact ⟨0, by simp, zero_smul ℝ x⟩

theorem extend_base (h : BasePoly V) (x : Vec n) : BasePoly (V + seg x) := by
  have hc : IsCompact (seg x) := by
    rw [seg, centered_segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  exact ⟨h.slabs.add_segment x, h.compact.add hc, h.convex.add (convex_segment _ _),
    Set.subset_add_left V (zero_seg x) h.zero⟩

theorem pile_base (h : BasePoly P) (e g : Vec n) (t : ℝ) (w : ℝ → ℝ) (S : Finset ℝ) :
    BasePoly (pile P e g t w S) ∧ P ⊆ pile P e g t w S := by
  induction S using Finset.induction_on with
  | empty =>
    rw [pile, Finset.sum_empty, add_zero]
    exact ⟨extend_base h _, Set.subset_add_left P (zero_seg _)⟩
  | @insert s S hs ih =>
    rw [pile_erase (Finset.mem_insert_self s S), Finset.erase_insert hs]
    exact ⟨extend_base ih.1 _, ih.2.trans (Set.subset_add_left _ (zero_seg _))⟩

theorem initial_body (h : Attached P e 1 U a) (hp : Packed P e g S (P + zone a)) :
    Body (P + zone a) := by
  obtain ⟨t, w, _, heq⟩ := hp
  have hb : BasePoly (P + zone a) := heq.symm ▸ (pile_base h.base e g t w S).1
  have hP : P ⊆ P + zone a := heq.symm ▸ (pile_base h.base e g t w S).2
  have ha : range a ⊆ P + zone a := by
    refine Set.Subset.trans ?_ (Set.subset_add_right _ h.base.zero)
    rintro _ ⟨i, rfl⟩
    refine ⟨fun j => if i = j then 1 else 0, Zono.mem_box.mpr ?_, ?_⟩
    · intro j
      split <;> simp
    simp [ite_smul]
  have he : line e ≤ ambient P := h.meet ▸ inf_le_right
  have ht : ambient (P + zone a) = ⊤ := by
    apply top_unique
    rw [← h.total, ← h.cover]
    exact sup_le (sup_le (he.trans (Submodule.span_mono hP)) (Submodule.span_mono ha))
      (Submodule.span_mono hP)
  apply hb.slabs.body hb.compact hb.convex
  rw [hb.convex.interior_nonempty_iff_affineSpan_eq_top,
    affineSpan_eq_span_of_zero_mem (subset_affineSpan ℝ _ hb.zero),
    Submodule.toAffineSubspace_eq_top]
  exact ht

end Plane
end Zonotope
