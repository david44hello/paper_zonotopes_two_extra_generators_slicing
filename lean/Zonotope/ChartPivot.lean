-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Chart
public import Zonotope.Terminal

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

open scoped Pointwise

namespace Attachment

variable {n p : ℕ} {P : Set (Vec n)} {e : Vec n}
    {A : Vec (p+1) →ₗ[ℝ] Vec n}

theorem block_swap (P : Set (Vec n)) (A : Vec (p+1) →ₗ[ℝ] Vec n) (u v : Vec (p+1)) :
    block P A u v = block P A v u := MixedSlide.pair_swap _ _ _

theorem block_neg (P : Set (Vec n)) (A : Vec (p+1) →ₗ[ℝ] Vec n) (u v : Vec (p+1)) :
    block P A (-u) v = block P A u v := by
  unfold block
  rw [map_neg,Pivot.pair_neg]

theorem block_add (P : Set (Vec n)) (A : Vec (p+1) →ₗ[ℝ] Vec n) (u v : Vec (p+1)) :
    block P A u v = P + pair (zone (ordinary A)) (A u) (A v) := by
  simp only [block,pair_eq_add_segments,add_assoc]

section

variable {m : ℕ}

def ins (i : Fin m) (v : Vec m) : Vec m →ₗ[ℝ] Vec m :=
  LinearMap.id + (LinearMap.proj i).smulRight (v-axis i)

def out (i : Fin m) (v x : Vec m) : Vec m :=
  x - (x i / v i) • (v-axis i)

theorem ins_apply (i : Fin m) (v x : Vec m) : ins i v x = x + x i • (v-axis i) := rfl

theorem ins_axis (i j : Fin m) (v : Vec m) :
    ins i v (axis j) = if j = i then v else axis j := by
  by_cases hj : j = i
  · subst j
    simp [ins_apply,axis]
  · rw [ins_apply,show axis j i = 0 from Pi.single_eq_of_ne (Ne.symm hj) _, zero_smul,
      add_zero,ite_eq_right hj]

theorem out_self (i : Fin m) (v x : Vec m) (hv : v i ≠ 0) :
    out i v x i = x i / v i := by
  simp [out,axis]
  field_simp
  ring

theorem out_ne (i : Fin m) (v x : Vec m) {j : Fin m} (hj : j ≠ i) :
    out i v x j = x j - (x i / v i)*v j := by
  simp [out,axis,hj]

theorem ins_out (i : Fin m) (v x : Vec m) (hv : v i ≠ 0) :
    ins i v (out i v x) = x := by
  rw [ins_apply,out_self i v x hv,out,sub_add_cancel]

theorem out_prod {i : Fin m} {v : Vec m} (hv : v i ≠ 0)
    (u : Vec m) (hv' : ∀ j, v j ≠ 0) (h : u i / v i ≤ 0)
    (hm : ∀ j, u i / v i ≤ u j / v j) (j : Fin m) :
    out i v u j * out i v (axis i) j * v i ≤ 0 := by
  by_cases hj : j = i
  · subst j
    rw [out_self i v _ hv,out_self i v _ hv,mul_assoc,div_mul_cancel₀ _ hv,
      show axis i i = 1 from Pi.single_eq_same _ _,mul_one]
    exact h
  rw [out_ne _ _ _ hj,out_ne _ _ _ hj,
    show axis i i = 1 from Pi.single_eq_same _ _,show axis i j = 0 from Pi.single_eq_of_ne hj _]
  have e : (u j - u i / v i * v j) * (0 - 1 / v i * v j) * v i =
      -((u j/v j - u i/v i) * (v j)^2) := by
    have := hv' j
    field_simp
    ring
  rw [e]
  exact neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr (hm j)) (sq_nonneg _))

end

theorem switched (h : Chart P e A) (i : Fin p) (v : Vec (p+1)) (hv : v i.succ ≠ 0) :
    Chart P e (A.comp (ins i.succ v)) := by
  have hs : Function.Surjective (ins i.succ v) :=
    fun x => ⟨out i.succ v x,ins_out _ _ _ hv⟩
  have hr : LinearMap.range (A.comp (ins i.succ v)) = LinearMap.range A := by
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hs,Submodule.map_top]
  refine ⟨h.base,h.injective.comp (LinearMap.injective_iff_surjective.mpr hs),?_,
    by rw [hr,h.meet],by rw [hr,h.total]⟩
  simp [ins_axis,h.first,Ne.symm (Fin.succ_ne_zero i)]

theorem switch_eq (i : Fin p) (u v : Vec (p+1)) (hv : v i.succ ≠ 0) :
    block P A u v = block P (A.comp (ins i.succ v)) (out i.succ v u)
      (out i.succ v (axis i.succ)) := by
  have he : ordinary (A.comp (ins i.succ v)) = Function.update (ordinary A) i (A v) := by
    ext j
    by_cases hj : j = i
    · simp [hj,ordinary,ins_axis]
    · simp [ordinary,ins_axis,hj]
  rw [block_add,block_add,he,LinearMap.comp_apply,LinearMap.comp_apply,
    ins_out _ _ _ hv,ins_out _ _ _ hv]
  congr 1
  rw [MixedSlide.pair_swap,MixedSlide.pair_swap _ (A u),
    show A (axis i.succ) = ordinary A i from rfl]
  simpa only [Function.update_eq_self] using
    (MixedSlide.exchange_pair (ordinary A) i (A v) (ordinary A i) (A u)).symm

theorem weak_orientation (P : Set (Vec n)) (A : Vec (p+1) →ₗ[ℝ] Vec n)
    (u v : Vec (p+1)) {c : ℝ} (hc : c ≠ 0) (hs : ∀ j, u j * v j * c ≤ 0) :
    ∃ w, block P A u v = block P A w v ∧ ∀ j, w j * v j ≤ 0 := by
  rcases lt_or_gt_of_ne hc with h|h
  · refine ⟨-u,(block_neg P A u v).symm,fun j => ?_⟩
    rw [Pi.neg_apply,neg_mul,neg_nonpos]
    exact nonneg_of_mul_nonpos_left (hs j) h
  exact ⟨u,rfl,fun j => nonpos_of_mul_nonpos_left (hs j) h⟩

/-- Pivot at an ordinary coordinate. Reverse all ratios if the negative
minimum was on the distinguished coordinate and signs were mixed. -/
theorem choose_pivot (h : Chart P e A) (u v : Vec (p+1)) (hu : ∀ i, u i ≠ 0)
    (hv : ∀ i, v i ≠ 0) :
    ∃ (B : Vec (p+1) →ₗ[ℝ] Vec n) (x y : Vec (p+1)), Chart P e B ∧
      block P A u v = block P B x y ∧ ∀ i, x i * y i ≤ 0 := by
  have use_min (w : Vec (p+1)) (he : block P A u v = block P A w v)
      (i : Fin (p+1)) (hi : i ≠ 0) (hs : w i/v i < 0)
      (hm : ∀ j, w i/v i ≤ w j/v j) :
      ∃ (B : Vec (p+1) →ₗ[ℝ] Vec n) (x y : Vec (p+1)), Chart P e B ∧
        block P A u v = block P B x y ∧ ∀ i, x i * y i ≤ 0 := by
    obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
    let B := A.comp (ins k.succ v)
    obtain ⟨x,hx,hxx⟩ := weak_orientation P B _ _ (hv k.succ)
      (out_prod (hv k.succ) w hv hs.le hm)
    exact ⟨B,x,_,switched h k v (hv _),he.trans ((switch_eq k w v (hv _)).trans hx),hxx⟩
  obtain ⟨i,_,hmin⟩ := Finset.univ.exists_min_image (fun j => u j/v j) Finset.univ_nonempty
  obtain ⟨k,_,hmax⟩ := Finset.univ.exists_max_image (fun j => u j/v j) Finset.univ_nonempty
  rcases lt_or_gt_of_ne (div_ne_zero (hu i) (hv i)) with hl|hl
  · by_cases hi : i = 0
    · rcases lt_or_gt_of_ne (div_ne_zero (hu k) (hv k)) with hr|hr
      · refine ⟨A,u,v,h,rfl,fun j => ?_⟩
        exact (mul_neg_iff.mpr (div_neg_iff.mp ((hmax j (Finset.mem_univ _)).trans_lt hr))).le
      · have hki : k ≠ 0 := by intro hk; rw [hi] at hl; rw [hk] at hr; linarith
        apply use_min (-u) (block_neg P A u v).symm k hki
        · rw [Pi.neg_apply,neg_div]; exact neg_neg_of_pos hr
        · intro j
          simp only [Pi.neg_apply,neg_div,neg_le_neg_iff]
          exact hmax j (Finset.mem_univ _)
    exact use_min u rfl i hi hl fun j => hmin j (Finset.mem_univ _)
  refine ⟨A,-u,v,h,(block_neg P A u v).symm,fun j => ?_⟩
  rw [Pi.neg_apply,neg_mul,neg_nonpos]
  exact (mul_pos_iff.mpr (div_pos_iff.mp (hl.trans_le (hmin j (Finset.mem_univ _))))).le

end Attachment

end Zonotope
