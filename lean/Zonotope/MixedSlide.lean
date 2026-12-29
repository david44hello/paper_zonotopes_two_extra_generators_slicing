-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.PolySlide
public import Zonotope.ReductionDefs

@[expose] public section
noncomputable section

open Set
open scoped Pointwise Topology
namespace Zonotope

variable {n D : ℕ}

namespace MixedSlide

open Function

/-- Separate the updated column from the unchanged columns. -/
theorem zone_update {m : ℕ} (a : Fin m → Vec n) (i : Fin m) (x : Vec n) :
    zone (update a i x) = zone (update a i 0) + segment ℝ (-x) x := by
  have split (c : Vec m) (y : Vec n) :
      ∑ j, c j • update a i y j =
        (∑ j ∈ Finset.univ.erase i, c j • a j) + c i • y := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.mem_erase.mp hj).1]
  rw [centered_segment_eq_image]
  ext z
  rw [Set.mem_add]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨_, ⟨c, hc, rfl⟩, _, ⟨c i, Zono.mem_box.mp hc i, rfl⟩, ?_⟩
    simp only [split, smul_zero, add_zero]
  rintro ⟨_, ⟨c, hc, rfl⟩, _, ⟨r, hr, rfl⟩, rfl⟩
  refine ⟨update c i r, Zono.mem_box.mpr ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · simpa [hj] using hr
    · rw [update_of_ne hj]
      exact Zono.mem_box.mp hc j
  simp only [split, update_self, smul_zero, add_zero]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.mem_erase.mp hj).1]

/-- Exchange a list entry with the first extra generator as sets. -/
theorem exchange_pair {m : ℕ} (a : Fin m → Vec n) (i : Fin m) (x u v : Vec n) :
    pair (zone (update a i x)) u v = pair (zone (update a i u)) x v := by
  rw [pair_eq_add_segments, pair_eq_add_segments, zone_update a i x, zone_update a i u,
    add_right_comm _ (segment ℝ (-x) x) (segment ℝ (-u) u)]

theorem core_eq (b : Frame n) (u v : Vec n) (i : Fin n) :
    core b u v = pair (zone (update b i u)) (b i) v := by
  rw [exchange_pair, update_eq_self]
  rfl

theorem pair_swap (V : Set (Vec n)) (x y : Vec n) :
    pair V x y = pair V y x := by
  rw [pair_eq_add_segments, pair_eq_add_segments, add_right_comm]

theorem zero_mem_zone (a : Fin n → Vec n) : (0 : Vec n) ∈ zone a := by
  refine ⟨0, Zono.mem_box.mpr fun _ => ?_, by simp⟩
  simp

theorem column_mem_zone (a : Fin n → Vec n) (j : Fin n) : a j ∈ zone a := by
  refine ⟨fun k => if j = k then 1 else 0, Zono.mem_box.mpr ?_, ?_⟩
  · intro k
    split <;> simp
  simp [ite_smul]

/-- Replacing column i does not change the expansion of any vector in its
coordinate hyperplane. The replacement need not give a basis. -/
theorem sum_update (b : Frame n) (i : Fin n) (y x : Vec n) (hx : b.coord i x = 0) :
    ∑ j, b.repr x j • update b i y j = x := by
  refine Eq.trans ?_ (b.sum_repr x)
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i
  · rw [Module.Basis.coord_apply] at hx
    simp [hj, hx]
  rw [update_of_ne hj]

theorem span_rest (b : Frame n) (i : Fin n) (u : Vec n) (hu : b.coord i u = 0) :
    Submodule.span ℝ (zone (update b i u)) = LinearMap.ker (b.coord i) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨c, _, rfl⟩
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    rw [LinearMap.mem_ker]
    by_cases hj : j = i
    · simpa [hj] using hu
    rw [update_of_ne hj, Module.Basis.coord_apply, Module.Basis.repr_self_apply, ite_eq_right hj]
  intro x hx
  rw [← sum_update b i u x (LinearMap.mem_ker.mp hx)]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (column_mem_zone _ j))

/-- A transverse vector replaces the omitted basis column. -/
theorem exchange_frame (b : Frame n) (i : Fin n) (x : Vec n) (hx : b.coord i x ≠ 0) :
    ∃ B : Frame n, ⇑B = update b i x := by
  have hli : LinearIndependent ℝ (update b i x) :=
    b.linearIndependent.update i x ⟨1, one_mem _, b.repr x,
      mem_nonZeroDivisors_iff_ne_zero.mpr hx, by rw [one_smul, b.linearCombination_repr]⟩
  have hdim : Fintype.card (Fin n) = Module.finrank ℝ (Vec n) :=
    (Module.finrank_fintype_fun_eq_card ℝ).symm
  exact ⟨basisOfLinearIndependentOfCardEqFinrank' _ hli hdim,
    coe_basisOfLinearIndependentOfCardEqFinrank' _ hli hdim⟩

theorem coord_exchange {b B : Frame n} {i : Fin n} {x y : Vec n}
    (hB : ⇑B = update b i x) (hy : b.coord i y = 0) (j : Fin n) :
    B.coord j y = b.coord j y := by
  have heq : B.equivFun.symm (b.repr y) = y := by
    rw [Module.Basis.equivFun_symm_apply, hB]
    exact sum_update b i x y hy
  exact (congrArg (B.coord j) heq).symm.trans (B.coord_equivFun_symm j (b.repr y))

theorem mem_active (b : Frame n) (u v : Vec n) (j : Fin n) :
    j ∈ active b u v ↔ b.coord j u ≠ 0 ∨ b.coord j v ≠ 0 := by
  simp [active]

/-- The two new extras are in the hyperplane. No coordinate outside the
old support can appear, and the active index i disappears. -/
theorem active_drop {b B : Frame n} {u v x y : Vec n} {i : Fin n}
    (hB : ⇑B = update b i x) (hu : b.coord i u = 0) (hv : b.coord i v ≠ 0)
    (hy : b.coord i y = 0) (hsub : ∀ j, b.coord j v = 0 → b.coord j y = 0) :
    (active B u y).card < (active b u v).card := by
  have heq : active B u y = active b u y := by
    ext j
    rw [mem_active, mem_active, coord_exchange hB hu, coord_exchange hB hy]
  rw [heq]
  apply Finset.card_lt_card
  have hs : active b u y ⊆ active b u v := by
    intro j hj
    rw [mem_active] at hj ⊢
    exact hj.imp_right (mt (hsub j))
  exact (Finset.ssubset_iff_of_subset hs).mpr
    ⟨i, (mem_active ..).mpr (.inr hv), by simp [mem_active, hu, hy]⟩

theorem reduce_exchange {b : Frame n} {u v x y : Vec n} {i : Fin n}
    (hu : b.coord i u = 0) (hv : b.coord i v ≠ 0)
    (h : ∀ (B : Frame n) (U V : Vec n),
      (active B U V).card < (active b u v).card → Cost B U V D)
    (hx : b.coord i x ≠ 0) (hy : b.coord i y = 0)
    (hsub : ∀ j, b.coord j v = 0 → b.coord j y = 0) :
    Reduces D (pair (zone (update b i u)) x y) := by
  obtain ⟨B, hB⟩ := exchange_frame b i x hx
  rw [exchange_pair, ← hB]
  exact (h B u y (active_drop hB hu hv hy hsub)).1

theorem coord_self (b : Frame n) (i : Fin n) : b.coord i (b i) = 1 := by
  simp [Module.Basis.coord_apply]

/-- The common displacement keeps the two transverse coordinates distinct,
so exactly the other column can be used in the new frame. -/
theorem reduce_endpoint {b : Frame n} {u v : Vec n} {i : Fin n}
    (hu : b.coord i u = 0) (hv : b.coord i v < 0)
    (h : ∀ (B : Frame n) (U V : Vec n),
      (active B U V).card < (active b u v).card → Cost B U V D)
    (t : ℝ) (ht : b.coord i (v + t • (v - b i)) = 0 ∨
      b.coord i (b i + t • (v - b i)) = 0) :
    Reduces D (pair (zone (update b i u)) (v + t • (v - b i)) (b i + t • (v - b i))) := by
  have hne : b.coord i (v + t • (v - b i)) ≠ b.coord i (b i + t • (v - b i)) := by
    rw [map_add, map_add, coord_self]
    exact ne_of_lt (add_lt_add_left (hv.trans zero_lt_one) _)
  have hs (j : Fin n) (hj : b.coord j v = 0) :
      b.coord j (v + t • (v - b i)) = 0 ∧ b.coord j (b i + t • (v - b i)) = 0 := by
    have hij : i ≠ j := by rintro rfl; exact hv.ne hj
    have hb : b.coord j (b i) = 0 := by
      rw [Module.Basis.coord_apply, Module.Basis.repr_self_apply, ite_eq_right hij]
    simp only [map_add, map_smul, map_sub, hj, hb]
    simp
  rcases ht with ht | ht
  · rw [pair_swap]
    exact reduce_exchange hu hv.ne h (fun he => hne (ht.trans he.symm)) ht
      (fun j hj => (hs j hj).1)
  exact reduce_exchange hu hv.ne h (fun he => hne (he.trans ht.symm)) ht
    (fun j hj => (hs j hj).2)

/-- Start the hyperplane slide with v oriented against the basis column.
The original column and v move by the same displacement, keeping u fixed. -/
theorem independent (b : Frame n) (u v : Vec n) (i : Fin n)
    (hu : b.coord i u = 0) (hv : b.coord i v < 0)
    (h : ∀ (B : Frame n) (U V : Vec n),
      (active B U V).card < (active b u v).card → Cost B U V D)
    (hli : LinearIndependent ℝ ![v, b i]) : Cost b u v (D+1) := by
  have hsign : b.coord i v * b.coord i (b i) < 0 := by
    rw [coord_self, mul_one]
    exact hv
  obtain ⟨β, l, r, hs, hm, hend⟩ := hyperplane_slide (HPoly.zone _) (Zono.compact _)
    (Zono.convex _) (zero_mem_zone _) (span_rest b i u hu) hsign hli
  have hc : pair (zone (update b i u)) v (b i) = core b u v := by
    rw [pair_swap, ← core_eq]
  rw [hc] at hs hm
  have hlr : l ≤ r := (hs.left.trans hs.right).le
  have edge (t : ℝ) (ht : t ∈ Icc l r) (he : t ∈ ({l, r} : Set ℝ)) :
      Reduces D (shear (v - b i) β t '' core b u v) := by
    rw [hm t ht]
    exact reduce_endpoint hu hv h t (hend t he)
  refine ⟨Tree.node hs (edge l ⟨le_rfl, hlr⟩ (by simp)) (edge r ⟨hlr, le_rfl⟩ (by simp)),
    Or.inr ⟨v - b i, β, l, r, (fun t => update b i (b i + t • (v - b i))),
      (fun _ => u), (fun t => v + t • (v - b i)), hs, ?_, continuousAt_const, ?_,
      ?_, rfl, ?_, ?_⟩⟩
  · exact continuousAt_const.update i (by fun_prop)
  · fun_prop
  · simp
  · simp
  intro t ht
  refine ⟨id, fun hz => (hv.ne (by rw [hz, map_zero])).elim, ?_⟩
  rw [hm t ht, exchange_pair, pair_swap]

/-- Oppositely oriented parallel generators combine into their difference. -/
theorem merge_pair (V : Set (Vec n)) (x : Vec n) {c : ℝ} (hc : c < 0) :
    pair V x (c • x) = pair V ((1 - c) • x) 0 := by
  have hp : 0 < 1 - c := sub_pos.mpr (hc.trans zero_lt_one)
  ext z
  constructor
  · rintro ⟨w, hw, r, ⟨hr₁, hr₂⟩, s, ⟨hs₁, hs₂⟩, rfl⟩
    refine ⟨w, hw, (r + s * c) / (1 - c), ⟨?_, ?_⟩, 0, by simp, ?_⟩
    · rw [le_div_iff₀ hp]
      linarith only [hr₁, mul_le_mul_of_nonpos_right hs₂ hc.le]
    · rw [div_le_iff₀ hp]
      linarith only [hr₂, mul_le_mul_of_nonpos_right hs₁ hc.le]
    rw [zero_smul, add_zero, smul_smul, smul_smul, div_mul_cancel₀ _ hp.ne',
      add_smul, add_assoc]
  rintro ⟨w, hw, t, ht, s, _, rfl⟩
  refine ⟨w, hw, t, ht, -t, ?_, ?_⟩
  · exact ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  rw [smul_zero, add_zero, smul_smul, smul_smul, mul_sub, mul_one, neg_mul,
    sub_eq_add_neg, add_smul, add_assoc]

/-- Split a moving column in the same signed proportions at all times. -/
theorem split_pair (a : Fin n → Vec n) (i : Fin n) (u : Vec n) {c : ℝ} (hc : c < 0) :
    pair (zone (update a i ((1 - c)⁻¹ • a i))) u (c • (1 - c)⁻¹ • a i) =
      pair (zone a) u 0 := by
  have hn : 1 - c ≠ 0 := (sub_pos.mpr (hc.trans zero_lt_one)).ne'
  rw [exchange_pair, merge_pair _ _ hc, smul_inv_smul₀ hn, exchange_pair, update_eq_self]

theorem pad {K : Set (Vec n)} (h : Reduces D K) : Reduces (D+1) K := by
  induction h with
  | leaf hK h => exact Tree.leaf hK h
  | node s _ _ ihl ihr => exact Tree.node s ihl ihr

/-- A reduction of the merged list gives a reduction of the original list.
Use the fixed zero extra in the merged first movement to recover both columns. -/
theorem lift_merge {b B : Frame n} {i : Fin n} {u : Vec n} {c : ℝ} (hc : c < 0)
    (hB : ⇑B = update b i ((1 - c) • b i)) (h : Cost B u 0 D) :
    Cost b u (c • b i) (D+1) := by
  have heq : core b u (c • b i) = core B u 0 := by
    rw [core_eq b _ _ i, merge_pair _ _ hc, exchange_pair, ← hB]
    rfl
  refine ⟨heq.symm ▸ pad h.1, ?_⟩
  rcases h.2 with hp | ⟨d, β, l, r, A, U, V, hs, hA, hU, _, hA₀, hU₀, _, hm⟩
  · exact Or.inl (heq.symm ▸ hp)
  rw [← heq] at hs hm
  let X : ℝ → Vec n := fun t => (1 - c)⁻¹ • A t i
  have hX : ContinuousAt X 0 :=
    (continuousAt_pi.mp hA i).const_smul (1 - c)⁻¹
  have hX₀ : X 0 = b i := by
    have hn : 1 - c ≠ 0 := (sub_pos.mpr (hc.trans zero_lt_one)).ne'
    unfold X
    rw [hA₀, hB, update_self, inv_smul_smul₀ hn]
  refine Or.inr ⟨d, β, l, r, (fun t => update (A t) i (X t)), U, (fun t => c • X t), hs,
    hA.update i hX, hU, hX.const_smul c, ?_, hU₀, ?_, ?_⟩
  · simp only [hX₀, hA₀, hB, update_idem, update_eq_self]
  · simp only [hX₀]
  intro t ht
  obtain ⟨hu, hz, he⟩ := hm t ht
  refine ⟨hu, fun hv => (smul_ne_zero hc.ne (b.ne_zero i) hv).elim, ?_⟩
  rw [hz rfl] at he
  exact (split_pair (A t) i (U t) hc).trans he

theorem parallel (b : Frame n) (u : Vec n) (i : Fin n) {c : ℝ}
    (hu : b.coord i u = 0) (hc : c < 0)
    (h : ∀ (B : Frame n) (U V : Vec n),
      (active B U V).card < (active b u (c • b i)).card → Cost B U V D) :
    Cost b u (c • b i) (D+1) := by
  have hx : b.coord i ((1 - c) • b i) ≠ 0 := by
    rw [map_smul, coord_self, smul_eq_mul, mul_one]
    exact (sub_pos.mpr (hc.trans zero_lt_one)).ne'
  have hv : b.coord i (c • b i) ≠ 0 := by
    rw [map_smul, coord_self, smul_eq_mul, mul_one]
    exact hc.ne
  obtain ⟨B, hB⟩ := exchange_frame b i _ hx
  exact lift_merge hc hB
    (h B u 0 (active_drop hB hu hv (map_zero _) (fun _ _ => map_zero _)))

/-- Treat both possibilities once the signs of the two columns are opposite. -/
theorem oriented (b : Frame n) (u v : Vec n) (i : Fin n)
    (hu : b.coord i u = 0) (hv : b.coord i v < 0)
    (h : ∀ (B : Frame n) (U V : Vec n),
      (active B U V).card < (active b u v).card → Cost B U V D) : Cost b u v (D+1) := by
  by_cases hp : ∃ c : ℝ, c • b i = v
  · obtain ⟨c, rfl⟩ := hp
    rw [map_smul, coord_self, smul_eq_mul, mul_one] at hv
    exact parallel b u i hu hv h
  exact independent b u v i hu hv h
    (linearIndependent_fin2.mpr ⟨b.ne_zero i, not_exists.mp hp⟩)

theorem pair_neg (V : Set (Vec n)) (u v : Vec n) : pair V u (-v) = pair V u v := by
  rw [pair_eq_add_segments, pair_eq_add_segments, neg_neg, segment_symm ℝ v (-v)]

theorem active_neg (b : Frame n) (u v : Vec n) : active b u (-v) = active b u v := by
  ext j
  rw [mem_active, mem_active, map_neg, neg_ne_zero]

/-- Undo the chosen orientation along the entire first movement. -/
theorem of_neg {b : Frame n} {u v : Vec n} (h : Cost b u (-v) D) : Cost b u v D := by
  have heq : core b u (-v) = core b u v := pair_neg _ _ _
  refine ⟨heq ▸ h.1, ?_⟩
  rcases h.2 with hp | ⟨d, β, l, r, A, U, V, hs, hA, hU, hV, hA₀, hU₀, hV₀, hm⟩
  · exact Or.inl (heq ▸ hp)
  rw [heq] at hs hm
  refine Or.inr ⟨d, β, l, r, A, U, (fun t => -V t), hs, hA, hU, hV.neg,
    hA₀, hU₀, by simp only [hV₀, neg_neg], ?_⟩
  intro t ht
  obtain ⟨hu, hv, he⟩ := hm t ht
  refine ⟨hu, fun hz => ?_, (pair_neg _ _ _).trans he⟩
  simp only [hv (by rw [hz, neg_zero]), neg_zero]

end MixedSlide

/-- Section 3, ordinary coordinate zero step. Opposite signs allow one
hyperplane slide. Parallel columns can instead be merged before induction. -/
theorem mixed_reduce {n D : ℕ} (b : Frame n) (u v : Vec n) (i : Fin n)
    (hu : b.coord i u = 0) (hv : b.coord i v ≠ 0)
    (h : ∀ (B : Frame n) (U V : Vec n),
      (active B U V).card < (active b u v).card → Cost B U V D) : Cost b u v (D+1) := by
  rcases lt_or_gt_of_ne hv with hv | hv
  · exact MixedSlide.oriented b u v i hu hv h
  apply MixedSlide.of_neg
  apply MixedSlide.oriented b u (-v) i hu
  · rw [map_neg]
    exact neg_neg_of_pos hv
  rw [MixedSlide.active_neg]
  exact h

end Zonotope
