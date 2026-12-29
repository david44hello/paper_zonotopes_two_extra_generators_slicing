-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Maps
public import Zonotope.ReductionDefs

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

variable {n : ℕ} {K : Set (Vec n)} {D : ℕ} {d : Vec n} {β : Vec n → ℝ} {l r : ℝ}

/-- Reflect a single coordinate of the cube to change orientation. -/
theorem reverse_cube (hn : 1 ≤ n) :
    ∃ A : Vec n ≃ₗ[ℝ] Vec n, A '' cube n = cube n ∧ LinearMap.det A.toLinearMap = -1 := by
  let i : Fin n := ⟨0,hn⟩
  let f : Vec n := fun j => if j = i then -1 else 1
  let M : Mat n := Matrix.diagonal f
  have happ (x : Vec n) (j : Fin n) : M.mulVecLin x j = f j * x j := by
    simp [M, Matrix.mulVec_diagonal]
  have hi : Function.Involutive M.mulVecLin := by
    intro x
    ext j
    rw [happ, happ]
    by_cases h : j = i <;> simp [f,h]
  let A : Vec n ≃ₗ[ℝ] Vec n := { M.mulVecLin with
    invFun := M.mulVecLin, left_inv := hi, right_inv := hi }
  have hsub : MapsTo A (cube n) (cube n) := by
    intro x hx
    change (fun _ => -(1/2 : ℝ)) ≤ M.mulVecLin x ∧ M.mulVecLin x ≤ (fun _ => 1/2)
    constructor <;> intro j <;> rw [happ] <;> have hl : -(1/2) ≤ x j := hx.1 j <;>
      have hr : x j ≤ 1/2 := hx.2 j <;> dsimp [f] <;> split <;> linarith
  refine ⟨A, Subset.antisymm hsub.image_subset (fun x hx => ⟨A x,hsub hx,hi x⟩), ?_⟩
  change LinearMap.det M.mulVecLin = -1
  rw [← LinearMap.det_toMatrix', Matrix.toMatrix'_mulVecLin, Matrix.det_diagonal]
  simp [f]

theorem orient_cube (hn : 1 ≤ n) {K : Set (Vec n)} (hp : Parallel K) :
    ∃ A : Vec n ≃ₗ[ℝ] Vec n, A '' K = cube n ∧ 0 < LinearMap.det A.toLinearMap := by
  obtain ⟨B,rfl⟩ := hp
  have he : B.symm '' (B '' cube n) = cube n := by simp [Set.image_image]
  rcases lt_or_gt_of_ne B.symm.isUnit_det'.ne_zero with h|h
  · obtain ⟨R,hr,hd⟩ := reverse_cube hn
    refine ⟨B.symm.trans R, ?_, ?_⟩
    · change (R ∘ B.symm) '' _ = _
      rw [Set.image_comp, he, hr]
    · change 0 < LinearMap.det (R.toLinearMap.comp B.symm.toLinearMap)
      rw [LinearMap.det_comp,hd]
      simpa using h
  · exact ⟨B.symm,he,h⟩

/-- The weights are chosen before the tuple. -/
theorem weights (hl : l < 0) (hr : 0 < r) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a+b = 1 ∧ a*l + b*r = 0 := by
  have h : 0 < r-l := sub_pos.mpr (hl.trans hr)
  refine ⟨r/(r-l), -l/(r-l), div_pos hr h, div_pos (neg_pos.mpr hl) h, ?_, ?_⟩
  · rw [← add_div, ← sub_eq_add_neg, div_self h.ne']
  · field_simp
    ring

theorem HasMaps.mono {N M : ℕ} (h : HasMaps K N) (hle : N ≤ M) : HasMaps K M := by
  obtain ⟨ι,fi,w,T,hi,ht⟩ := h
  exact ⟨ι,fi,w,T,hi.trans hle,ht⟩

theorem shear_mix {N : ℕ} (s : Slide K d β l r)
    (left : HasMaps (shear d β l '' K) N) (right : HasMaps (shear d β r '' K) N) :
    HasMaps K (N*2) := by
  obtain ⟨a,b,ha,hb,hab,ht⟩ := weights s.left s.right
  obtain ⟨I,fi,p,T,hI,hT⟩ := left
  obtain ⟨J,fj,q,U,hJ,hU⟩ := right
  let S := s.speed.shearHomeomorph
  let w : I ⊕ J → ℝ := Sum.elim (fun i => a * p i) (fun j => b * q j)
  let R : I ⊕ J → Vec n ≃ₜ Vec n :=
    Sum.elim (fun i => (S l).trans (T i)) (fun j => (S r).trans (U j))
  refine ⟨I ⊕ J,inferInstance,w,R,?_,?_,?_,?_,?_⟩
  · rw [Fintype.card_sum]; omega
  · rintro (i|j)
    · exact mul_pos ha (hT.pos i)
    · exact mul_pos hb (hU.pos j)
  · rw [Fintype.sum_sum_type]
    simp only [w,Sum.elim_inl,Sum.elim_inr,← Finset.mul_sum,hT.mass,hU.mass,mul_one,hab]
  · rintro (i|j)
    · simpa only [R, S, Sum.elim_inl, s.speed.volume_real, mul_one] using
        (s.speed.transport l).trans (hT.transport i)
    · simpa only [R, S, Sum.elim_inr, s.speed.volume_real, mul_one] using
        (s.speed.transport r).trans (hU.transport j)
  · intro X hX
    have hmem (t : ℝ) (i : Fin n) : shear d β t (X i) ∈ shear d β t '' K :=
      mem_image_of_mem _ (hX i)
    obtain ⟨c,hc⟩ := det_shear d β X
    rw [Fintype.sum_sum_type]
    simp only [R,w,Sum.elim_inl,Sum.elim_inr,Homeomorph.trans_apply,S,
      Speed.shearHomeomorph_apply,mul_assoc,← Finset.mul_sum]
    rw [← hT.signed _ (hmem l), ← hU.signed _ (hmem r), s.speed.volume_real, s.speed.volume_real,
      hc, hc]
    have he : a * (detCols X + l*c) + b * (detCols X + r*c) = detCols X := by
      linear_combination detCols X * hab + c * ht
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, he]

theorem Tree.maps (hn : 1 ≤ n) (h : Reduces D K) : HasMaps K (2^D) := by
  induction h with
  | leaf hK hp =>
    obtain ⟨A,ho,ha⟩ := orient_cube hn hp
    exact (maps_linear hK ho ha).mono (one_le_pow₀ (by norm_num))
  | node s _ _ il ir =>
    rw [pow_succ]
    exact shear_mix s il ir

theorem reduction_conclusions (hn : 1 ≤ n) (h : Reduces D K) :
    Sharp K ∧ HasMaps K (2^D) := ⟨h.sharp,h.maps hn⟩

theorem main_of_tree {m : ℕ} (hn : 1 ≤ n) {a : Fin m → Vec n}
    (h : Reduces (2*(n-1)) (zone a)) (hl : Lift a) : MainClaim a := by
  refine ⟨h.sharp,hl.improves,?_⟩
  simpa only [pow_mul, show (2:ℕ)^2 = 4 by decide] using h.maps hn

end Zonotope
