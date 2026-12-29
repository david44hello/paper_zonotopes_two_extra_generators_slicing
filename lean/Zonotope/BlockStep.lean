-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.ChartPivot

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

open scoped Pointwise

namespace Attachment
variable {n p D : ℕ} {P : Set (Vec n)} {e : Vec n}
    {A : Vec (p+1) →ₗ[ℝ] Vec n} {u v : Vec (p+1)}

theorem zero (ho : OrdinaryClaim n p) (hd : DistinguishedClaim n p)
    (h : Chart P e A) (hz : ∃ j, u j = 0 ∨ v j = 0) :
    Tree (Returns P e p) (2*(p-1)+1) (block P A u v) := by
  obtain ⟨i,hi⟩ := hz
  cases i using Fin.cases with
  | zero =>
    rcases hi with hu|hv
    · exact hd h u v hu
    · rw [block_swap]; exact hd h v u hv
  | succ i =>
    rcases hi with hu|hv
    · exact ho h u v ⟨i,hu⟩
    · rw [block_swap]; exact ho h v u ⟨i,hv⟩

theorem pad {K : Set (Vec n)} {Q : Set (Vec n) → Prop} (h : Tree Q D K) :
    Tree Q (D+1) K := by
  induction h with
  | leaf hK h => exact Tree.leaf hK h
  | node s _ _ il ir => exact Tree.node s il ir

theorem opposed (ho : OrdinaryClaim n p) (hd : DistinguishedClaim n p)
    (h : Chart P e A) (hs : ∀ i, u i * v i < 0) :
    Tree (Returns P e p) (2*(p-1)+1+1) (block P A u v) := by
  have hu : u ≠ 0 := by
    intro he
    have := hs 0
    simp [he] at this
  by_cases hpar : ∃ c : ℝ, c • u = v
  · obtain ⟨c,rfl⟩ := hpar
    have he : block P A u (c • u) = block P A ((1+|c|) • u) 0 := by
      rw [block,map_smul,Reduction.merge,block,map_smul,map_zero]
    rw [he]
    exact pad (zero ho hd h ⟨0,Or.inr rfl⟩)
  have hau : A u ≠ 0 := fun he => hu (h.injective (he.trans (map_zero A).symm))
  have hi : LinearIndependent ℝ ![A u,A v] := by
    refine LinearIndependent.pair_iff' hau |>.mpr fun c he => ?_
    exact hpar ⟨c,h.injective ((map_smul A c u).trans he)⟩
  obtain ⟨ι,fi,f,c,hf,hr⟩ := h.normal_form
  have sign (i : ι) (hneq : f i (A u-A v) ≠ 0) : f i (A u) * f i (A v) < 0 := by
    obtain ⟨j,a,hj⟩ := hr i
    rw [map_sub,hj,hj] at hneq
    have ha : a ≠ 0 := fun ha => hneq (by simp [ha])
    rw [hj,hj, mul_mul_mul_comm, ← sq]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ha) (hs j)
  let W := P + zone (ordinary A)
  have hint : (interior (W + (Submodule.span ℝ {A u-A v} : Set (Vec n)))).Nonempty :=
    ⟨0, interior_mono (Set.subset_add_left W (Submodule.zero_mem _)) h.full.full⟩
  obtain ⟨β,l,r,s,_,he,hend⟩ := pair_slide h.full.compact h.full.convex hf hi hint sign
  have child (t : ℝ) (ht : t ∈ Icc l r) (hte : t ∈ ({l,r} : Set ℝ)) :
      Tree (Returns P e p) (2*(p-1)+1) (shear (A u-A v) β t '' block P A u v) := by
    let x := u+t • (u-v)
    let y := v+t • (u-v)
    have hx : A x = A u+t • (A u-A v) := by simp [x]
    have hy : A y = A v+t • (A u-A v) := by simp [y]
    rw [block,he t ht,← hx,← hy]
    apply zero ho hd h (u := x) (v := y)
    obtain ⟨i,hn,hi⟩ := hend t hte
    obtain ⟨j,a,hj⟩ := hr i
    rw [map_sub,hj,hj] at hn
    have ha : a ≠ 0 := fun ha => hn (by simp [ha])
    rw [← hx,← hy,hj,hj] at hi
    exact ⟨j,hi.imp (fun q => (mul_eq_zero.mp q).resolve_left ha)
      (fun q => (mul_eq_zero.mp q).resolve_left ha)⟩
  have hlr := (s.left.trans s.right).le
  exact Tree.node s (child l (left_mem_Icc.mpr hlr) (by simp))
    (child r (right_mem_Icc.mpr hlr) (by simp))

theorem block_step (hp : 1 ≤ p) (ho : OrdinaryClaim n p)
    (hd : DistinguishedClaim n p) : BlockClaim n p := by
  intro P e A h u v
  rw [show 2*p = 2*(p-1)+1+1 by omega]
  by_cases hz : ∃ i, u i = 0 ∨ v i = 0
  · exact pad (zero ho hd h hz)
  push Not at hz
  obtain ⟨B,x,y,hb,he,hs⟩ := choose_pivot h u v (fun i => (hz i).1) (fun i => (hz i).2)
  rw [he]
  by_cases hz' : ∃ i, x i = 0 ∨ y i = 0
  · exact pad (zero ho hd hb hz')
  push Not at hz'
  exact opposed ho hd hb (fun i => (hs i).lt_of_ne (mul_ne_zero (hz' i).1 (hz' i).2))

end Attachment

end Zonotope
