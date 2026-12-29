-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.PlaneSlabs

@[expose] public section
noncomputable section

open Set
open scoped Pointwise
namespace Zonotope

namespace Plane

variable {n : ℕ} {P : Set (Vec n)} {e g u v : Vec n}
  {f F : Vec n →ₗ[ℝ] ℝ} {S : Finset ℝ} {w : ℝ → ℝ}

/-- Choose the first two slopes, with opposite orientations. S lists the slopes left over. -/
def Oriented (e g : Vec n) (S : Finset ℝ) (u v : Vec n) : Prop :=
  ∃ i j a b : ℝ, i < j ∧ (∀ q ∈ S, j < q) ∧ 0 < a ∧ 0 < b ∧
    u = a • ray e g i ∧ v = -(b • ray e g j)

theorem Oriented.mem (h : Oriented e g S u v) :
    u ∈ line g ⊔ line e ∧ v ∈ line g ⊔ line e := by
  obtain ⟨i, j, a, b, _, _, _, _, rfl, rfl⟩ := h
  exact ⟨Submodule.smul_mem _ _ (ray_mem _ _ _),
    Submodule.neg_mem _ (Submodule.smul_mem _ _ (ray_mem _ _ _))⟩

theorem Oriented.independent (h : Oriented e g S u v) (hc : Coords P e g f) :
    LinearIndependent ℝ ![u, v] := by
  obtain ⟨i, j, a, b, hij, _, ha, hb, rfl, rfl⟩ := h
  have hn := smul_ne_zero ha.ne' (hc.ray_ne i)
  refine linearIndependent_fin2.mpr ⟨neg_ne_zero.mpr (smul_ne_zero hb.ne' (hc.ray_ne j)), ?_⟩
  intro c heq
  change c • -(b • ray e g j) = a • ray e g i at heq
  rw [← neg_smul, smul_smul] at heq
  have hn' : c * -b ≠ 0 := fun hz => hn (by rw [← heq, hz, zero_smul])
  apply hij.ne
  apply hc.inj
  change line (ray e g i) = line (ray e g j)
  unfold line
  rw [← Submodule.span_singleton_smul_eq ha.ne'.isUnit (ray e g i), ← heq,
    Submodule.span_singleton_smul_eq hn'.isUnit]

theorem Oriented.sign_of_base (h : Oriented e g S u v) (he : F e = 0) (hg : F g ≠ 0) :
    F u * F v < 0 := by
  obtain ⟨i, j, a, b, _, _, ha, hb, rfl, rfl⟩ := h
  have hh : 0 < a * b * (F g)^2 := by positivity
  simp only [ray, map_add, map_neg, map_smul, smul_eq_mul, he, mul_zero, add_zero]
  linarith only [hh]

theorem Oriented.active (h : Oriented e g S u v) (hd : F (u - v) ≠ 0) (he : F e = 0) :
    F g ≠ 0 := by
  obtain ⟨i, j, a, b, _, _, _, _, rfl, rfl⟩ := h
  intro hg
  exact hd (by simp [ray, he, hg])

theorem eval_root {q : ℝ} (hq : F (ray e g q) = 0) (i : ℝ) :
    F (ray e g i) = (i - q) * F e := by
  simp only [ray, map_add, map_smul, smul_eq_mul] at hq ⊢
  linarith only [hq]

theorem Oriented.sign (h : Oriented e g S u v) (hF : Aligned e g S F)
    (hd : F (u - v) ≠ 0) : F u * F v < 0 := by
  by_cases he : F e = 0
  · exact h.sign_of_base he (h.active hd he)
  obtain ⟨q, hq, hz⟩ := hF.resolve_left he
  obtain ⟨i, j, a, b, hij, hS, ha, hb, rfl, rfl⟩ := h
  have hjq := hS q hq
  have hiq := hij.trans hjq
  have hp : 0 < a * b * (q - i) * (q - j) * (F e)^2 := by
    have : 0 < q - i := sub_pos.mpr hiq
    have : 0 < q - j := sub_pos.mpr hjq
    positivity
  rw [map_smul, map_neg, map_smul, smul_eq_mul, smul_eq_mul, eval_root hz, eval_root hz]
  linarith only [hp]

/-- An active aligned row has no zero on an absent slope. -/
theorem Oriented.root_mem (h : Oriented e g S u v) (hF : Aligned e g S F)
    (hd : F (u - v) ≠ 0) {s : ℝ} (hs : F (ray e g s) = 0) : s ∈ S := by
  have he : F e ≠ 0 := by
    intro he
    exact h.active hd he (by simpa [ray, he] using hs)
  obtain ⟨q, hq, hz⟩ := hF.resolve_left he
  rw [eval_root hz] at hs
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_right he)).symm ▸ hq

theorem choose_pair (P : Set (Vec n)) (e g : Vec n) (t : ℝ)
    (hw : ∀ s ∈ S, 0 < w s) (hS : 1 < S.card) :
    ∃ T : Finset ℝ, ∃ u v, T.card + 2 = S.card ∧ (∀ q ∈ T, 0 < w q) ∧
      Oriented e g T u v ∧ pile P e g t w S = pair (pile P e g t w T) u v := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  let i := S.min' hne
  have hi : i ∈ S := S.min'_mem hne
  have hne' : (S.erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hi]
    omega
  let j := (S.erase i).min' hne'
  have hj : j ∈ S.erase i := (S.erase i).min'_mem hne'
  have hij : i < j := Finset.min'_lt_of_mem_erase_min' S hne hj
  refine ⟨(S.erase i).erase j, w i • ray e g i, -(w j • ray e g j), ?_, ?_,
    ⟨i, j, w i, w j, hij, ?_, hw i hi, hw j (Finset.mem_erase.mp hj).2, rfl, rfl⟩, ?_⟩
  · rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi]
    omega
  · exact fun q hq => hw q (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2
  · exact fun q hq => Finset.min'_lt_of_mem_erase_min' _ hne' hq
  rw [pile_erase hi, pile_erase hj, MixedSlide.pair_neg, MixedSlide.pair_swap,
    pair_eq_add_segments]

end Plane
end Zonotope
