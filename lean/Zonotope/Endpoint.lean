-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- The first zeroes on each side are precisely the ends of the simultaneous
admissible interval. A row killing the direction imposes no condition. -/
theorem endpoint_pair (f : ι → Vec n →ₗ[ℝ] ℝ) (u v : Vec n)
    (hne : ∃ i, f i (u-v) ≠ 0)
    (hs : ∀ i, f i (u-v) ≠ 0 → f i u * f i v < 0) :
    ∃ l r : ℝ, l < 0 ∧ 0 < r ∧
      (∀ t, t ∈ Icc l r ↔ ∀ i, f i (u-v) ≠ 0 →
        |f i ((1/2 : ℝ) • (u+v) + t • (u-v))| ≤ |f i (u-v)|/2) ∧
      (∀ t ∈ ({l, r} : Set ℝ), ∃ i, f i (u-v) ≠ 0 ∧
        (f i (u+t • (u-v)) = 0 ∨ f i (v+t • (u-v)) = 0)) := by
  classical
  let s := Finset.univ.filter (fun i => f i (u-v) ≠ 0)
  have mem (i : ι) : i ∈ s ↔ f i (u-v) ≠ 0 := by simp [s]
  obtain ⟨i,hi⟩ := hne
  have ne : s.Nonempty := ⟨i,(mem i).mpr hi⟩
  let a (i : ι) := f i u / f i (u-v)
  have mul (i : ι) (h : f i (u-v) ≠ 0) : a i * f i (u-v) = f i u := div_mul_cancel₀ _ h
  have sub (i : ι) (h : f i (u-v) ≠ 0) : (a i - 1) * f i (u-v) = f i v := by
    rw [sub_mul,mul i h,one_mul,map_sub]; ring
  have sign (i : ι) (h : f i (u-v) ≠ 0) : 0 < a i ∧ a i < 1 := by
    have e := hs i h
    rw [← mul i h, ← sub i h, show a i * f i (u-v) * ((a i - 1) * f i (u-v)) =
      (a i * (a i-1)) * f i (u-v)^2 by ring] at e
    have lt := neg_of_mul_neg_left e (sq_nonneg _)
    constructor <;> nlinarith
  have row_iff (i : ι) (h : f i (u-v) ≠ 0) (t : ℝ) :
      |f i ((1/2 : ℝ) • (u+v) + t • (u-v))| ≤ |f i (u-v)|/2 ↔
        -a i ≤ t ∧ t ≤ 1-a i := by
    have e : f i ((1/2 : ℝ) • (u+v) + t • (u-v)) = (a i+t-1/2)*f i (u-v) := by
      simp only [map_add,map_smul,smul_eq_mul]
      rw [sub_mul,add_mul,mul i h,map_sub]; ring
    rw [e,abs_mul,show |f i (u-v)|/2 = (1/2)*|f i (u-v)| by ring,
      mul_le_mul_iff_left₀ (abs_pos.mpr h),abs_le]
    constructor <;> intro h' <;> constructor <;> linarith
  obtain ⟨j,hj,hmax⟩ := s.exists_max_image (fun i => -a i) ne
  obtain ⟨k,hk,hmin⟩ := s.exists_min_image (fun i => 1-a i) ne
  have hj' := (mem j).mp hj
  have hk' := (mem k).mp hk
  refine ⟨-a j, 1-a k, neg_neg_of_pos (sign j hj').1, sub_pos.mpr (sign k hk').2, ?_, ?_⟩
  · intro t
    constructor
    · intro ht i hi
      exact (row_iff i hi t).mpr ⟨(hmax i ((mem i).mpr hi)).trans ht.1,
        ht.2.trans (hmin i ((mem i).mpr hi))⟩
    · intro h
      exact ⟨((row_iff j hj' t).mp (h j hj')).1, ((row_iff k hk' t).mp (h k hk')).2⟩
  · intro t ht
    simp only [mem_insert_iff,mem_singleton_iff] at ht
    rcases ht with rfl|rfl
    · exact ⟨j,hj',Or.inl (by rw [map_add,map_smul,smul_eq_mul,neg_mul,mul j hj',add_neg_cancel])⟩
    · exact ⟨k,hk',Or.inr (by rw [map_add,map_smul,smul_eq_mul,sub_mul,one_mul,mul k hk',map_sub]; ring)⟩

end Zonotope
