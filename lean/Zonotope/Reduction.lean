-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Terminal
public import Zonotope.Cross
public import Zonotope.Targets

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

variable {n D k : ℕ} {b : Frame n} {u v : Vec n}

namespace Reduction

theorem pad (hc : Cost b u v D) : Cost b u v (D+1) := ⟨MixedSlide.pad hc.1,hc.2⟩

theorem mixed (hm : Mixed b u v)
    (h : ∀ (B : Frame n) (U V : Vec n),
      (active B U V).card < (active b u v).card → Cost B U V D) :
    Cost b u v (D+1) := by
  obtain ⟨i,hi⟩ := hm
  rcases hi with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · exact mixed_reduce b u v i hu hv h
  · apply swap
    apply mixed_reduce b v u i hv hu
    have he : active b v u = active b u v := by
      ext j
      rw [Pivot.mem_active,Pivot.mem_active,or_comm]
    rw [he]; exact h

theorem opposed (hi : LinearIndependent ℝ ![u,v]) (ho : Opposed b u v)
    (h : ∀ (U V : Vec n), (active b U V).card ≤ (active b u v).card →
      Mixed b U V → Cost b U V D) : Cost b u v (D+1) := by
  have hs (i : Fin n) (hne : b.coord i (u-v) ≠ 0) : b.coord i u * b.coord i v < 0 := by
    apply ho
    rw [Pivot.mem_active]
    by_contra! hn
    exact hne (by rw [map_sub,hn.1,hn.2,sub_zero])
  obtain ⟨β,l,r,s,_,he,hend⟩ := pair_slide b.body.compact b.body.convex
    b.zone_mem hi (b.cylinder (u-v)) hs
  let U (t : ℝ) := u+t • (u-v)
  let V (t : ℝ) := v+t • (u-v)
  have child (t : ℝ) (ht : t ∈ Icc l r) (he' : t ∈ ({l,r} : Set ℝ)) :
      Reduces D (shear (u-v) β t '' pair (zone b) u v) := by
    rw [he t ht]
    suffices hc : Cost b (U t) (V t) D from hc.1
    apply h
    · apply Finset.card_le_card
      intro j hj
      rw [Pivot.mem_active] at hj ⊢
      by_contra! hz
      simp [U,V,map_add,map_sub,hz.1,hz.2,-Module.Basis.coord_apply] at hj
    obtain ⟨i,hne,hit⟩ := hend t he'
    have hd : b.coord i (U t) ≠ b.coord i (V t) := by
      rw [← sub_ne_zero, ← map_sub,show U t - V t = u-v by simp [U,V]]
      exact hne
    change b.coord i (U t) = 0 ∨ b.coord i (V t) = 0 at hit
    exact ⟨i, by grind⟩
  have hlr := (s.left.trans s.right).le
  refine ⟨Tree.node s (child l (left_mem_Icc.mpr hlr) (by simp))
    (child r (right_mem_Icc.mpr hlr) (by simp)), Or.inr ?_⟩
  have hu : u ≠ 0 := hi.ne_zero 0
  have hv : v ≠ 0 := hi.ne_zero 1
  exact ⟨u-v,β,l,r,(fun _ => b),U,V,s,continuousAt_const,
    by unfold U; fun_prop,by unfold V; fun_prop,rfl,by simp [U],by simp [V],
    fun t ht => ⟨fun hz => (hu hz).elim,fun hz => (hv hz).elim,(he t ht).symm⟩⟩

/-- Count ordinary coordinates that are still used by either extra vector.
Each pair of slides removes at least one unless the list already gives a box. -/
theorem bounded (hn : 1 ≤ n) (k : ℕ) (b : Frame n) (u v : Vec n)
    (hk : (active b u v).card ≤ k+1) : Cost b u v (2*k) := by
  induction k generalizing b u v with
  | zero =>
    have hp := small hn hk
    exact ⟨Tree.leaf (b.core_body u v) hp,Or.inl hp⟩
  | succ k ih =>
    rw [Nat.mul_succ]
    have low (B : Frame n) (U V : Vec n) (hn' : (active B U V).card ≤ k+2)
        (hm : Mixed B U V) : Cost B U V (2*k+1) :=
      mixed hm fun B' U' V' hc => ih B' U' V' (by omega)
    by_cases small' : (active b u v).card ≤ k+1
    · exact pad (pad (ih _ _ _ small'))
    have large : 2 ≤ (active b u v).card := by omega
    by_cases hm : Mixed b u v
    · exact pad (low b u v hk hm)
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < (active b u v).card)
    have hnu := (Pivot.coords_ne hm hi).1
    have une : u ≠ 0 := fun hu => hnu (by rw [hu,map_zero])
    by_cases hli : LinearIndependent ℝ ![u,v]
    · obtain ⟨B,U,V,hcard,hcase,hI,back⟩ := pivot b u v large hm hli
      apply back
      rcases hcase with hmix|hopp
      · exact pad (low B U V (hcard.trans hk) hmix)
      · exact opposed hI hopp fun X Y hxy => low B X Y (hxy.trans (hcard.trans hk))
    rw [LinearIndependent.pair_iff' une] at hli
    push Not at hli
    obtain ⟨c,hc⟩ := hli
    subst v
    apply split_extras
    apply pad
    apply low
    · refine le_trans (Finset.card_le_card ?_) hk
      intro j hj
      rw [Pivot.mem_active] at hj ⊢
      exact Or.inl fun hz => by simp [hz,-Module.Basis.coord_apply] at hj
    · refine ⟨i,Or.inr ⟨?_,map_zero _⟩⟩
      rw [map_smul,smul_eq_mul]
      exact mul_ne_zero (by positivity) hnu

end Reduction

theorem list_reduction : Goals.reduction := by
  intro n m hn hm a ha
  apply initial_reduction hn hm a ha
  intro b u v
  apply Reduction.bounded hn
  have hc := Finset.card_le_univ (active b u v)
  rw [Fintype.card_fin] at hc
  omega

/-- Theorem 1.1. The cube bound, rigidity, strict improvements in the original
list of at most n+2 spanning generators and a common family of determinant maps. -/
theorem main_theorem : Goals.main := by
  intro n m hn hm a ha
  obtain ⟨ht,hl⟩ := list_reduction hn hm a ha
  exact main_of_tree hn ht hl

/-- Corollary 1.2. For any such family an isotropic uniform law admits the
stated rotated cube coupling, with the cross determinant and both cost bounds. -/
theorem transport_theorem : Goals.transport := by
  intro n m _ _ a ha hc ι fi w T ht
  exact ht.transport_bound (Zono.body ha) hc

end Zonotope
