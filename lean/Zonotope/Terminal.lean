-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.PairSlide
public import Zonotope.Pivot
public import Zonotope.MixedSlide
public import Zonotope.Initial

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

variable {n D : ℕ} {b : Frame n} {u v : Vec n}

namespace Reduction
open Function

theorem swap (h : Cost b v u D) : Cost b u v D := by
  have heq : core b v u = core b u v := MixedSlide.pair_swap _ _ _
  refine ⟨heq ▸ h.1, ?_⟩
  rcases h.2 with hp | ⟨d, β, l, r, A, V, U, hs, hA, hV, hU, hA₀, hV₀, hU₀, hm⟩
  · exact Or.inl (heq ▸ hp)
  rw [heq] at hs hm
  refine Or.inr ⟨d,β,l,r,A,U,V,hs,hA,hU,hV,hA₀,hU₀,hV₀,fun t ht => ?_⟩
  obtain ⟨hv,hu,he⟩ := hm t ht
  exact ⟨hu,hv,(MixedSlide.pair_swap _ _ _).trans he⟩

theorem merge (V : Set (Vec n)) (x : Vec n) (c : ℝ) :
    pair V x (c • x) = pair V ((1+|c|) • x) 0 := by
  rcases lt_trichotomy c 0 with h|rfl|h
  · rw [abs_of_neg h,← sub_eq_add_neg,MixedSlide.merge_pair V x h]
  · simp
  · rw [abs_of_pos h, ← MixedSlide.pair_neg V x (c • x), ← neg_smul,
      MixedSlide.merge_pair V x (neg_neg_of_pos h),sub_neg_eq_add]

theorem split_extras {c : ℝ} (h : Cost b ((1+|c|) • u) 0 D) :
    Cost b u (c • u) D := by
  have heq : core b ((1+|c|) • u) 0 = core b u (c • u) := (merge _ _ _).symm
  refine ⟨heq ▸ h.1, ?_⟩
  rcases h.2 with hp | ⟨d,β,l,r,A,X,V,hs,hA,hX,_,hA₀,hX₀,_,hm⟩
  · exact Or.inl (heq ▸ hp)
  rw [heq] at hs hm
  let U := fun t => (1+|c|)⁻¹ • X t
  have hn : 1+|c| ≠ 0 := by positivity
  have hu : ContinuousAt U 0 := hX.const_smul (1+|c|)⁻¹
  have hu₀ : U 0 = u := by simp only [U,hX₀,inv_smul_smul₀ hn]
  refine Or.inr ⟨d,β,l,r,A,U,(fun t => c • U t),hs,hA,hu,hu.const_smul c,
    hA₀,hu₀,congrArg (c • ·) hu₀,fun t ht => ?_⟩
  obtain ⟨hx,hv,he⟩ := hm t ht
  have hzero : u = 0 → U t = 0 := fun h0 => by simp [U,hx (by simp [h0])]
  refine ⟨hzero,?_,?_⟩
  · intro hh
    change c • U t = 0
    rcases smul_eq_zero.mp hh with hz|hz
    · rw [hz,zero_smul]
    · rw [hzero hz,smul_zero]
  · rw [merge, show (1+|c|) • U t = X t from smul_inv_smul₀ hn _,← hv rfl,he]

theorem zero_pair (V : Set (Vec n)) : pair V 0 0 = V := by
  ext x
  constructor
  · rintro ⟨w,hw,r,_,s,_,rfl⟩
    simpa using hw
  · exact fun hx => ⟨x,hx,0,by simp,0,by simp,by simp⟩

theorem parallel_zone (a : Fin n → Vec n) (h : Body (zone a)) : Parallel (zone a) := by
  have hs := (Zono.span_iff a).mp (Zono.spanning_of_interior ⟨_,h.full⟩)
  let A := LinearEquiv.ofBijective (Zono.matrix a).mulVecLin
    ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩
  let L := LinearEquiv.smulOfUnit (M := Vec n) (Units.mk0 (2:ℝ) two_ne_zero)
  have he : box n = L '' cube n := by
    ext x
    constructor
    · intro hx
      refine ⟨fun i => x i / 2, ⟨?_,?_⟩, ?_⟩
      · intro i
        change -(1/2) ≤ x i / 2
        linarith [(Zono.mem_box.mp hx i).1]
      · intro i
        change x i / 2 ≤ 1/2
        linarith [(Zono.mem_box.mp hx i).2]
      · ext i
        change 2 * (x i/2) = x i
        ring
    · rintro ⟨y,hy,rfl⟩
      refine Zono.mem_box.mpr fun i => ?_
      change 2 * y i ∈ Icc (-1:ℝ) 1
      have h₁ : -(1/2) ≤ y i := hy.1 i
      have h₂ : y i ≤ 1/2 := hy.2 i
      constructor <;> linarith
  refine ⟨L.trans A, ?_⟩
  rw [Zono.image_box,he,Set.image_image]
  rfl

theorem one_line (b : Frame n) (i : Fin n) (c e : ℝ) :
    Parallel (core b (c • b i) (e • b i)) := by
  have hx := b.core_body (c • b i) (e • b i)
  let x := (1 + |e|) • b i
  have hp : 1 + |e| ≠ 0 := by positivity
  have he : core b (c • b i) (e • b i) =
      zone (update b i ((1 + |c / (1 + |e|)|) • x)) := by
    rw [MixedSlide.core_eq b _ _ i, merge, MixedSlide.exchange_pair]
    change pair (zone (update b i x)) (c • b i) 0 = _
    have h : c • b i = (c / (1+|e|)) • x := by
      unfold x
      rw [smul_smul, div_mul_cancel₀ _ hp]
    rw [h, MixedSlide.pair_swap, MixedSlide.exchange_pair]
    rw [merge, MixedSlide.exchange_pair,zero_pair]
  rw [he] at hx ⊢
  exact parallel_zone _ hx

theorem small (hn : 1 ≤ n) (h : (active b u v).card ≤ 1) : Parallel (core b u v) := by
  obtain ⟨i,hi⟩ : ∃ i : Fin n, ∀ j ∈ active b u v, j = i := by
    by_cases hne : (active b u v).Nonempty
    · obtain ⟨i,hi⟩ := hne
      exact ⟨i,fun j hj => Finset.card_le_one.mp h j hj i hi⟩
    · exact ⟨⟨0,hn⟩,fun j hj => (hne ⟨j,hj⟩).elim⟩
  have repr (x : Vec n) (hx : ∀ j, b.coord j x ≠ 0 → j ∈ active b u v) :
      x = b.coord i x • b i := by
    calc
      _ = ∑ j, b.coord j x • b j := (b.sum_repr x).symm
      _ = _ := Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ hji => by
        rw [not_ne_iff.mp (fun hne => hji (hi j (hx j hne))), zero_smul]
  exact (repr u (fun j hu => (Pivot.mem_active b u v j).mpr (Or.inl hu))).symm ▸
    (repr v (fun j hv => (Pivot.mem_active b u v j).mpr (Or.inr hv))).symm ▸
    one_line b i (b.coord i u) (b.coord i v)

end Reduction

end Zonotope
