-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.ReductionDefs
public import Zonotope.Basic

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

variable {n : ℕ}

/-- An active row in which exactly one of the extra coordinates vanishes. -/
def Mixed (b : Frame n) (u v : Vec n) : Prop :=
  ∃ i, (b.coord i u = 0 ∧ b.coord i v ≠ 0) ∨ (b.coord i u ≠ 0 ∧ b.coord i v = 0)

/-- The extras have strictly opposite signs on every active row. -/
def Opposed (b : Frame n) (u v : Vec n) : Prop :=
  ∀ i ∈ active b u v, b.coord i u * b.coord i v < 0

namespace Pivot

/-- A vector whose coordinate at `i` is nonzero may replace basis vector `i`. -/
theorem independent_update (b : Frame n) (i : Fin n) (v : Vec n) (hv : b.coord i v ≠ 0) :
    LinearIndependent ℝ (Function.update b i v) := by
  apply b.linearIndependent.update
  refine ⟨1, one_mem _, b.repr v, mem_nonZeroDivisors_iff_ne_zero.mpr hv, ?_⟩
  rw [one_smul, b.linearCombination_repr]

/-- Exchange basis vector `i` with `v`, keeping the original indexing. -/
def exchange (b : Frame n) (i : Fin n) (v : Vec n) (hv : b.coord i v ≠ 0) : Frame n :=
  basisOfLinearIndependentOfCardEqFinrank' _ (independent_update b i v hv)
    (Module.finrank_fintype_fun_eq_card ℝ).symm

theorem coe_exchange (b : Frame n) (i : Fin n) (v : Vec n) (hv : b.coord i v ≠ 0) :
    ⇑(exchange b i v hv) = Function.update b i v :=
  coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _

private theorem coord_basis (b : Frame n) (i j : Fin n) :
    b.coord j (b i) = if i = j then 1 else 0 :=
  b.repr_self_apply i j

/-- The new pivot coordinate is obtained by dividing the old one by `vᵢ`. -/
theorem exchange_coord_self (b : Frame n) (i : Fin n) (v : Vec n) (hv : b.coord i v ≠ 0)
    (x : Vec n) : (exchange b i v hv).coord i x = b.coord i x / b.coord i v := by
  let B := exchange b i v hv
  have e : b.coord i = b.coord i v • B.coord i := by
    apply B.ext
    intro k
    rw [LinearMap.smul_apply, smul_eq_mul, coord_basis]
    by_cases hk : k = i
    · simp [hk, B, coe_exchange]
    · rw [show B k = b k by simp [B, coe_exchange, Function.update_of_ne hk], coord_basis]
      simp [hk]
  rw [eq_div_iff hv, mul_comm]
  exact (DFunLike.congr_fun e x).symm

/-- Off the pivot row, subtract the new pivot coordinate times the inserted column. -/
theorem exchange_coord_of_ne (b : Frame n) (i : Fin n) (v : Vec n) (hv : b.coord i v ≠ 0)
    (x : Vec n) {j : Fin n} (hj : j ≠ i) :
    (exchange b i v hv).coord j x = b.coord j x - b.coord j v * (b.coord i x / b.coord i v) := by
  let B := exchange b i v hv
  have e : b.coord j = B.coord j + b.coord j v • B.coord i := by
    apply B.ext
    intro k
    rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, coord_basis B, coord_basis B]
    by_cases hk : k = i
    · simp [hk, hj.symm, B, coe_exchange]
    · rw [show B k = b k by simp [B, coe_exchange, Function.update_of_ne hk], coord_basis]
      simp [hk]
  rw [← exchange_coord_self b i v hv, eq_sub_iff_add_eq]
  exact (DFunLike.congr_fun e x).symm

private theorem pair_update_subset (a : Fin n → Vec n) (i : Fin n) (u v : Vec n) :
    pair (zone a) u v ⊆ pair (zone (Function.update a i v)) u (a i) := by
  rintro x ⟨_, ⟨c, hc, rfl⟩, r, hr, s, hs, rfl⟩
  have hc' : Function.update c i s ∈ box n := by
    apply Zono.mem_box.mpr
    intro j
    by_cases hj : j = i
    · simpa [hj] using hs
    · rw [Function.update_of_ne hj]
      exact Zono.mem_box.mp hc j
  refine ⟨_, ⟨Function.update c i s, hc', rfl⟩, r, hr, c i, Zono.mem_box.mp hc i, ?_⟩
  have eq : (∑ j ∈ Finset.univ.erase i, Function.update c i s j • Function.update a i v j) =
      ∑ j ∈ Finset.univ.erase i, c j • a j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1,
      Function.update_of_ne (Finset.mem_erase.mp hj).1]
  dsimp only
  rw [← Finset.sum_erase_add _ (fun j => c j • a j) (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => Function.update c i s j • Function.update a i v j)
      (Finset.mem_univ i), eq, Function.update_self, Function.update_self]
  abel

/-- Swapping the second extra with one generator preserves the set even along a
slide, where the varying list of generators need not be a basis. -/
theorem pair_update (a : Fin n → Vec n) (i : Fin n) (u v : Vec n) :
    pair (zone (Function.update a i v)) u (a i) = pair (zone a) u v := by
  refine Subset.antisymm ?_ (pair_update_subset a i u v)
  simpa only [Function.update_idem, Function.update_eq_self, Function.update_self] using
    pair_update_subset (Function.update a i v) i u (a i)

/-- Undo an exchange on every varying generator list of the first slide. -/
theorem cost_exchange (b : Frame n) (i : Fin n) (u v : Vec n) (hv : b.coord i v ≠ 0)
    {D : ℕ} (h : Cost (exchange b i v hv) u (b i) D) : Cost b u v D := by
  have he : core (exchange b i v hv) u (b i) = core b u v := by
    rw [core, coe_exchange, pair_update, core]
  rcases h with ⟨htree, hf⟩
  rw [he] at htree
  rw [First, he] at hf
  refine ⟨htree, ?_⟩
  rcases hf with hp | ⟨d, β, l, r, a, U, V, hs, ha, hU, hV, ha0, hU0, hV0, hlist⟩
  · exact Or.inl hp
  refine Or.inr ⟨d, β, l, r, fun t => Function.update (a t) i (V t), U, fun t => a t i,
    hs, ha.update i hV, hU, continuousAt_pi.mp ha i, ?_, hU0, ?_, ?_⟩
  · simp only [ha0, hV0, coe_exchange, Function.update_idem, Function.update_eq_self]
  · simp only [ha0, coe_exchange, Function.update_self]
  · intro t ht
    obtain ⟨hu, _, heq⟩ := hlist t ht
    refine ⟨hu, ?_, ?_⟩
    · intro hv0
      exact (hv (by rw [hv0, map_zero])).elim
    · rw [pair_update, heq]

private theorem pair_neg_subset (K : Set (Vec n)) (u v : Vec n) :
    pair K u v ⊆ pair K (-u) v := by
  rintro x ⟨w, hw, r, hr, s, hs, rfl⟩
  refine ⟨w, hw, -r, ⟨neg_le_neg hr.2, neg_le.mp hr.1⟩, s, hs, ?_⟩
  rw [neg_smul, smul_neg, neg_neg]

theorem pair_neg (K : Set (Vec n)) (u v : Vec n) :
    pair K (-u) v = pair K u v := by
  refine Subset.antisymm ?_ (pair_neg_subset K u v)
  simpa only [neg_neg] using pair_neg_subset K (-u) v

/-- Reversing the orientation of `u` preserves the lift's continuity at `t = 0`. -/
theorem cost_neg (b : Frame n) (u v : Vec n) {D : ℕ} (h : Cost b (-u) v D) :
    Cost b u v D := by
  have he : core b (-u) v = core b u v := pair_neg _ _ _
  rcases h with ⟨htree, hf⟩
  rw [he] at htree
  rw [First, he] at hf
  refine ⟨htree, ?_⟩
  rcases hf with hp | ⟨d, β, l, r, a, U, V, hs, ha, hU, hV, ha0, hU0, hV0, hlist⟩
  · exact Or.inl hp
  refine Or.inr ⟨d, β, l, r, a, fun t => -U t, V, hs, ha, hU.neg, hV, ha0, ?_, hV0, ?_⟩
  · simp only [hU0, neg_neg]
  · intro t ht
    obtain ⟨hu, hv, heq⟩ := hlist t ht
    refine ⟨fun hu0 => ?_, hv, ?_⟩
    · exact neg_eq_zero.mpr (hu (by rw [hu0, neg_zero]))
    · rw [pair_neg, heq]

theorem mem_active (b : Frame n) (u v : Vec n) (i : Fin n) :
    i ∈ active b u v ↔ b.coord i u ≠ 0 ∨ b.coord i v ≠ 0 := by
  simp [active]

theorem active_neg (b : Frame n) (u v : Vec n) :
    active b (-u) v = active b u v := by
  ext j
  simp only [mem_active, map_neg, neg_ne_zero]

/-- The exchanged list has exactly the same active rows, including in the case
of ties among the ratios. -/
theorem active_exchange (b : Frame n) (i : Fin n) (u v : Vec n) (hv : b.coord i v ≠ 0) :
    active (exchange b i v hv) u (b i) = active b u v := by
  ext j
  rw [mem_active, mem_active]
  by_cases hj : j = i
  · subst j
    rw [exchange_coord_self b i v hv (b i), coord_basis]
    simp [hv, -Module.Basis.coord_apply]
  · rw [exchange_coord_of_ne b i v hv u hj, exchange_coord_of_ne b i v hv (b i) hj,
      coord_basis b i j, coord_basis b i i]
    by_cases hz : b.coord j v = 0
    · simp [Ne.symm hj, hz]
    · simp [Ne.symm hj, hv, hz, -Module.Basis.coord_apply]

theorem coords_ne {b : Frame n} {u v : Vec n} (h : ¬ Mixed b u v)
    {i : Fin n} (hi : i ∈ active b u v) : b.coord i u ≠ 0 ∧ b.coord i v ≠ 0 := by
  rcases (mem_active b u v i).mp hi with hu | hv
  · exact ⟨hu, fun hz => h ⟨i, Or.inr ⟨hu, hz⟩⟩⟩
  · exact ⟨fun hz => h ⟨i, Or.inl ⟨hz, hv⟩⟩, hv⟩

/-- A different active row separates `u` from the outgoing basis vector. -/
theorem independent_extras (b : Frame n) (u v : Vec n)
    (hcard : 2 ≤ (active b u v).card) (h : ¬ Mixed b u v) (i : Fin n) :
    LinearIndependent ℝ ![u, b i] := by
  obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne hcard i
  rw [LinearIndependent.pair_symm_iff, LinearIndependent.pair_iff' (b.ne_zero i)]
  intro a ha
  apply (coords_ne h hj).1
  rw [← ha, map_smul, coord_basis, ite_eq_right hji.symm, smul_zero]

/-- A single sign choice suffices when all row products have a common weak
sign. A zero on an active row gives the mixed case. -/
private theorem orient (b : Frame n) (u v : Vec n) (hi : LinearIndependent ℝ ![u, v])
    (c : ℝ) (hc : c ≠ 0)
    (hp : ∀ j ∈ active b u v, b.coord j u * b.coord j v * c ≤ 0) :
    ∃ U : Vec n, active b U v = active b u v ∧ (Mixed b U v ∨ Opposed b U v) ∧
      LinearIndependent ℝ ![U, v] ∧ (∀ D, Cost b U v D → Cost b u v D) := by
  by_cases hm : Mixed b u v
  · exact ⟨u, rfl, Or.inl hm, hi, fun _ => id⟩
  have hlt (j : Fin n) (hj : j ∈ active b u v) : b.coord j u * b.coord j v * c < 0 := by
    obtain ⟨hu, hv⟩ := coords_ne hm hj
    exact lt_of_le_of_ne (hp j hj) (mul_ne_zero (mul_ne_zero hu hv) hc)
  rcases hc.lt_or_gt with hneg | hpos
  · refine ⟨-u, active_neg b u v, Or.inr ?_, LinearIndependent.pair_neg_left_iff.mpr hi,
      fun _ => cost_neg b u v⟩
    intro j hj
    rw [active_neg] at hj
    rw [map_neg, neg_mul]
    exact neg_neg_of_pos (pos_of_mul_neg_left (hlt j hj) hneg.le)
  · exact ⟨u, rfl, Or.inr (fun j hj => neg_of_mul_neg_left (hlt j hj) hpos.le),
      hi, fun _ => id⟩

/-- Exchanging at one of two tied rows makes the other row mixed. -/
theorem mixed_exchange_of_eq_ratio (b : Frame n) (i : Fin n) (u v : Vec n)
    (hv : b.coord i v ≠ 0) {j : Fin n} (hj : j ≠ i) (hvj : b.coord j v ≠ 0)
    (heq : b.coord i u / b.coord i v = b.coord j u / b.coord j v) :
    Mixed (exchange b i v hv) u (b i) := by
  refine ⟨j, Or.inl ⟨?_, ?_⟩⟩
  · rw [exchange_coord_of_ne b i v hv u hj, heq, mul_div_cancel₀ _ hvj, sub_self]
  · rw [exchange_coord_of_ne b i v hv (b i) hj, coord_basis b i j, coord_basis b i i,
      ite_eq_right hj.symm, ite_eq_left rfl, zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero hvj (div_ne_zero one_ne_zero hv))

/-- Away from the pivot, the sign after multiplying by the pivot entry depends
only on the difference of the ratios. In particular equal ratios give zero. -/
theorem exchange_product (b : Frame n) (i : Fin n) (u v : Vec n) (hv : b.coord i v ≠ 0)
    {j : Fin n} (hj : j ≠ i) (hvj : b.coord j v ≠ 0) :
    (exchange b i v hv).coord j u * (exchange b i v hv).coord j (b i) * b.coord i v =
      -((b.coord j u / b.coord j v - b.coord i u / b.coord i v) * (b.coord j v) ^ 2) := by
  rw [exchange_coord_of_ne b i v hv u hj, exchange_coord_of_ne b i v hv (b i) hj,
    coord_basis b i j, coord_basis b i i, ite_eq_right hj.symm, ite_eq_left rfl, zero_sub,
    mul_assoc, neg_mul, mul_assoc, div_mul_cancel₀ _ hv, mul_one, mul_neg, sq, ← mul_assoc,
    sub_mul (b.coord j u / b.coord j v), div_mul_cancel₀ _ hvj,
    mul_comm (b.coord i u / b.coord i v)]

private theorem exchange_nonpos (b : Frame n) (i : Fin n) (u v : Vec n)
    (hv : b.coord i v ≠ 0) (h : ¬ Mixed b u v)
    (hneg : b.coord i u / b.coord i v ≤ 0)
    (hmin : ∀ j ∈ active b u v, b.coord i u / b.coord i v ≤ b.coord j u / b.coord j v) :
    ∀ j ∈ active (exchange b i v hv) u (b i),
      (exchange b i v hv).coord j u * (exchange b i v hv).coord j (b i) * b.coord i v ≤ 0 := by
  intro j hj
  rw [active_exchange] at hj
  by_cases hji : j = i
  · subst j
    rw [exchange_coord_self, exchange_coord_self, coord_basis, ite_eq_left rfl, mul_assoc,
      div_mul_cancel₀ _ hv, mul_one]
    exact hneg
  · rw [exchange_product b i u v hv hji (coords_ne h hj).2]
    exact neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr (hmin j hj)) (sq_nonneg _))

end Pivot

open Pivot in
/-- With no distinguished row, one minimum suffices. If the minimum is positive,
reverse the first extra. Otherwise exchange at the minimum, then orient the
extras unless a tie has already produced a mixed row. -/
theorem pivot (b : Frame n) (u v : Vec n) (hcard : 2 ≤ (active b u v).card)
    (h : ¬ Mixed b u v) (hi : LinearIndependent ℝ ![u, v]) :
    ∃ (B : Frame n) (U V : Vec n),
      (active B U V).card ≤ (active b u v).card ∧ (Mixed B U V ∨ Opposed B U V) ∧
      LinearIndependent ℝ ![U, V] ∧ (∀ D, Cost B U V D → Cost b u v D) := by
  have hne : (active b u v).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i, hi', hmin⟩ := Finset.exists_min_image (active b u v)
    (fun j => b.coord j u / b.coord j v) hne
  rcases lt_or_ge 0 (b.coord i u / b.coord i v) with hpos | hneg
  · refine ⟨b, -u, v, by rw [active_neg], Or.inr ?_, LinearIndependent.pair_neg_left_iff.mpr hi,
      fun _ => cost_neg b u v⟩
    intro j hj
    rw [active_neg] at hj
    rw [map_neg, neg_mul]
    exact neg_neg_of_pos (mul_pos_iff.mpr (div_pos_iff.mp (hpos.trans_le (hmin j hj))))
  · have hv := (coords_ne h hi').2
    obtain ⟨U, hU, hs, hli, hc⟩ := orient (exchange b i v hv) u (b i)
      (independent_extras b u v hcard h i) (b.coord i v) hv
      (exchange_nonpos b i u v hv h hneg hmin)
    exact ⟨exchange b i v hv, U, b i, by rw [hU, active_exchange], hs, hli,
      fun D hD => cost_exchange b i u v hv (hc D hD)⟩

end Zonotope
