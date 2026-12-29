-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.PlaneStart

@[expose] public section
noncomputable section

open Set
open scoped Pointwise
namespace Zonotope

namespace Plane

variable {n : ℕ} {P V : Set (Vec n)} {e g x : Vec n} {f : Vec n →ₗ[ℝ] ℝ}
  {S : Finset ℝ} {w : ℝ → ℝ}

/-- On the attachment plane each row kills e or a direction that was left in the sum. -/
def Aligned (e g : Vec n) (S : Finset ℝ) (F : Vec n →ₗ[ℝ] ℝ) : Prop :=
  F e = 0 ∨ ∃ s ∈ S, F (ray e g s) = 0

def Presented (V : Set (Vec n)) (e g : Vec n) (S : Finset ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (F : ι → Vec n →ₗ[ℝ] ℝ) (c : ι → ℝ),
    (∀ x, x ∈ V ↔ ∀ i, |F i x| ≤ c i) ∧ ∀ i, Aligned e g S (F i)

/-- In the elimination step old rows are widened, and every new row vanishes
on the segment just added. -/
theorem Presented.add (h : Presented V e g S)
    (hx : ∀ F : Vec n →ₗ[ℝ] ℝ, F x = 0 → Aligned e g S F) :
    Presented (V + seg x) e g S := by
  classical
  obtain ⟨ι, hι, F, c, hF, halign⟩ := h
  obtain ⟨G, b, hGx, hG⟩ := Chords.cylinder_slabs hF x
  let : Fintype (Chords.ProjectedIndex F x) := Fintype.ofFinite _
  refine ⟨Chords.ProjectedIndex F x ⊕ ι, inferInstance, Sum.elim G F,
    Sum.elim b (fun i => c i + 1 * |F i x|), ?_, ?_⟩
  · intro y
    rw [Sum.forall]
    change _ ↔ (∀ i, |G i y| ≤ b i) ∧ ∀ i, |F i y| ≤ c i + 1 * |F i x|
    rw [← hG, ← Chords.thickened_iff hF zero_le_one, seg, centered_segment_eq_image, Set.mem_add]
    constructor
    · rintro ⟨w, hw, _, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨r, abs_le.mpr hr, by simpa using hw⟩
    rintro ⟨r, hr, hw⟩
    exact ⟨_, hw, r • x, ⟨r, abs_le.mp hr, rfl⟩, sub_add_cancel _ _⟩
  · rintro (i | i)
    · exact hx (G i) (hGx i)
    exact halign i

theorem Coords.span_base (h : Coords P e g f) (t : ℝ) :
    ambient (P + seg (t • e)) = LinearMap.ker f := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rw [seg, centered_segment_eq_image]
    rintro _ ⟨x, hx, _, ⟨c, _, rfl⟩, rfl⟩
    have hx' : x ∈ LinearMap.ker f := h.ker ▸ (show x ∈ ambient P from Submodule.subset_span hx)
    simp [LinearMap.mem_ker, map_add, h.fe, LinearMap.mem_ker.mp hx']
  rw [← h.ker]
  exact Submodule.span_mono (Set.subset_add_left _ (zero_seg _))

/-- Project the slabs of the enlarged base along one remaining generator.
The only row that need not kill this generator is the base equation. -/
theorem Coords.present_base (h : Coords P e g f) (hs : S.Nonempty) (t : ℝ) :
    Presented (P + seg (t • e)) e g S := by
  obtain ⟨s, hs⟩ := hs
  have hker : P + seg (t • e) ⊆ LinearMap.ker f := by
    rw [← h.span_base t]
    exact Submodule.subset_span
  have hn : f (ray e g s) ≠ 0 := by rw [h.eval]; exact h.fg
  obtain ⟨ι, hι, F, c, hF, hactive⟩ :=
    (extend_base h.base (t • e)).slabs.hyperplane_slabs hker hn
  refine ⟨ι, hι, F, c, hF, fun i => ?_⟩
  by_cases hi : F i (ray e g s) = 0
  · exact Or.inr ⟨s, hs, hi⟩
  exact Or.inl (by rw [hactive i hi]; exact h.fe)

theorem Coords.present (h : Coords P e g f) (hs : S.Nonempty) (hw : ∀ s ∈ S, 0 < w s)
    (t : ℝ) : Presented (pile P e g t w S) e g S := by
  suffices ∀ T : Finset ℝ, T ⊆ S → Presented (pile P e g t w T) e g S from this S le_rfl
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    rw [pile, Finset.sum_empty, add_zero]
    exact h.present_base hs t
  | @insert s T hT ih =>
    intro hsT
    have hmem := hsT (Finset.mem_insert_self s T)
    rw [pile_erase (Finset.mem_insert_self s T), Finset.erase_insert hT]
    refine (ih (Finset.Subset.trans (Finset.subset_insert _ _) hsT)).add fun F hF => ?_
    rw [map_smul, smul_eq_mul] at hF
    exact Or.inr ⟨s, hmem, (mul_eq_zero.mp hF).resolve_left (hw s hmem).ne'⟩

end Plane
end Zonotope
