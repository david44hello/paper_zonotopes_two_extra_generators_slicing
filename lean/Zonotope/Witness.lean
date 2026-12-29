-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology
namespace Zonotope

variable {n N : ℕ}

namespace Witness

/-- Restricting to a suitable choice of `n` coordinates maps `V` onto the entire
coordinate space. Take a matrix of independent columns in `V`, then a row basis. -/
theorem exists_surjective_coordinates (V : Submodule ℝ (Vec N))
    (h : n ≤ Module.finrank ℝ V) :
    ∃ e : Fin n ↪ Fin N, ∀ y : Vec n, ∃ x ∈ V, x ∘ e = y := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank h
  let A : Matrix (Fin N) (Fin n) ℝ := Matrix.of fun i j => (v j).val i
  have hcol : LinearIndependent ℝ A.col := hv.map' V.subtype V.ker_subtype
  obtain ⟨ι, a, ha, hspan, hrow⟩ := exists_linearIndependent' ℝ A.row
  let _ := Fintype.ofInjective a ha
  have hcard : Fintype.card ι = n := by
    rw [← finrank_span_eq_card hrow, hspan, A.finrank_span_range_row,
      ← A.finrank_span_range_col, finrank_span_eq_card hcol, Fintype.card_fin]
  let f := (Fintype.equivFinOfCardEq hcard).symm
  let e : Fin n ↪ Fin N := ⟨a ∘ f, ha.comp f.injective⟩
  have hind : LinearIndependent ℝ (A.submatrix e id).row := hrow.comp f f.injective
  refine ⟨e, fun y => ?_⟩
  obtain ⟨c, hc⟩ := hind.mulVec_surjective y
  have hle : LinearMap.range A.mulVecLin ≤ V := by
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (v i).property
  exact ⟨A.mulVecLin c, hle (LinearMap.mem_range_self _ c), hc⟩

/-- On a subspace projecting onto the selected coordinates, a matrix supported
on those columns has image exactly their linear span. -/
theorem map_linearCombination_eq_span (V : Submodule ℝ (Vec N)) (e : Fin n ↪ Fin N)
    (he : ∀ y : Vec n, ∃ x ∈ V, x ∘ e = y)
    (X : Fin N → Vec n) (hX : ∀ i ∉ range e, X i = 0) :
    V.map (Fintype.linearCombination ℝ X) = Submodule.span ℝ (range (X ∘ e)) := by
  have hsum (x : Vec N) :
      Fintype.linearCombination ℝ (X ∘ e) (x ∘ e) = Fintype.linearCombination ℝ X x := by
    rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply]
    exact Fintype.sum_of_injective e e.injective _ _
      (fun i hi => by rw [hX i hi, smul_zero]) (fun _ => rfl)
  rw [← Fintype.range_linearCombination]
  apply le_antisymm
  · rintro _ ⟨x, _, rfl⟩
    exact ⟨x ∘ e, hsum x⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, hx, rfl⟩ := he y
    exact ⟨x, hx, (hsum x).symm⟩

/-- For matrices supported on the selected coordinates, having full-dimensional
image of the convex test set is equivalent to the selected columns spanning. -/
theorem interior_imageBody_iff (hn : 1 ≤ n) {C : Set (Vec N)} (hC : Convex ℝ C)
    (e : Fin n ↪ Fin N) (he : ∀ y : Vec n, ∃ x ∈ vectorSpan ℝ C, x ∘ e = y)
    (X : Fin N → Vec n) (hX : ∀ i ∉ range e, X i = 0) :
    (interior (imageBody X C)).Nonempty ↔ Spanning (X ∘ e) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let L := Fintype.linearCombination ℝ X
  have hmap : vectorSpan ℝ (L '' C) = (vectorSpan ℝ C).map L :=
    (L.toAffineMap.map_vectorSpan (s := C)).symm
  change (interior (L '' C)).Nonempty ↔ _
  rw [(hC.linear_image L).interior_nonempty_iff_affineSpan_eq_top,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial ℝ (Vec n) (Vec n),
    hmap, map_linearCombination_eq_span _ e he X hX]
  rfl

variable {K : Set (Vec n)} {d : Vec n} {β : Vec n → ℝ}

/-- A point that moves cannot be on the line of motion. Include both vectors
in one basis so that deleting the direction gives a hyperplane through the point. -/
theorem basis_of_moves (hβ : Speed K d β) {x : Vec n} (hx : β x ≠ 0) :
    ∃ (b : Module.Basis (Fin n) ℝ (Vec n)) (i j : Fin n),
      b i = d ∧ b j = x ∧ j ≠ i := by
  have hnot (a : ℝ) : a • d ≠ x := by
    intro ha
    apply hx
    simpa only [zero_add, ha, hβ.zero.self_of_nhds] using hβ.inv 0 a
  have hpair : LinearIndepOn ℝ id {d, x} := linearIndepOn_id_pair hβ.ne hnot
  let B := Module.Basis.extend hpair
  let b := B.reindex (B.indexEquiv (Pi.basisFun ℝ (Fin n)))
  have hsub : {d, x} ⊆ range b := by
    rw [Module.Basis.range_reindex, Module.Basis.range_extend]
    exact Module.Basis.subset_extend hpair
  obtain ⟨i, hi⟩ := hsub (mem_insert d {x})
  obtain ⟨j, hj⟩ := hsub (mem_insert_of_mem d (mem_singleton x))
  refine ⟨b, i, j, hi, hj, ?_⟩
  rintro rfl
  exact hnot 1 (by rw [one_smul, ← hi, hj])

/-- Every vector has a nonzero scalar multiple inside the stationary
neighborhood of the origin and inside the body. -/
theorem small_stationary (hK : Body K) (hβ : Speed K d β) (x : Vec n) :
    ∃ r : ℝ, r ≠ 0 ∧ r • x ∈ interior K ∧ β (r • x) = 0 := by
  have ht : Tendsto (fun r : ℝ => r • x) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun r : ℝ => r • x) from by fun_prop).tendsto 0
  have hsmall : ∀ᶠ r : ℝ in 𝓝 0, r • x ∈ interior K ∧ β (r • x) = 0 :=
    ht.eventually ((isOpen_interior.eventually_mem hK.full).and hβ.zero)
  have hne : ∀ᶠ r : ℝ in 𝓝[≠] 0, r ≠ 0 := self_mem_nhdsWithin
  exact (hne.and (hsmall.filter_mono nhdsWithin_le_nhds)).exists

/-- Replace the direction vector in a basis by a moving point, retaining a
small stationary multiple of that point among the other basis vectors. The
missing direction can be recovered from the two columns at every nonzero time. -/
theorem exists_columns (hK : Body K) (hβ : Speed K d β) :
    ∃ Y : Fin n → Vec n, (∀ k, Y k ∈ interior K) ∧ ¬ Spanning Y ∧
      ∀ t : ℝ, t ≠ 0 → Spanning (shear d β t ∘ Y) := by
  obtain ⟨x, hxK, hx⟩ := hβ.moves
  obtain ⟨b, i, j, hi, hj, hji⟩ := basis_of_moves hβ hx
  choose r hr hmem hstat using fun k => small_stationary hK hβ (b k)
  let Y : Fin n → Vec n := fun k => if k = i then x else r k • b k
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro k
    by_cases hk : k = i
    · simpa [Y, hk] using hxK
    · simpa [Y, hk] using hmem k
  · let H := Submodule.span ℝ (b '' {k | k ≠ i})
    have hle : Submodule.span ℝ (range Y) ≤ H := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      change Y k ∈ H
      by_cases hk : k = i
      · rw [show Y k = x from ite_eq_left hk]
        exact Submodule.subset_span ⟨j, hji, hj⟩
      · rw [show Y k = r k • b k from ite_eq_right hk]
        exact H.smul_mem _ (Submodule.subset_span ⟨k, hk, rfl⟩)
    intro hspan
    have hmiss : b i ∉ H := b.linearIndependent.notMem_span_image (by simp)
    exact hmiss (hle (by rw [show Submodule.span ℝ (range Y) = ⊤ from hspan]; trivial))
  · intro t ht
    let W := Submodule.span ℝ (range (shear d β t ∘ Y))
    have hcol (k : Fin n) : shear d β t (Y k) ∈ W :=
      Submodule.subset_span ⟨k, rfl⟩
    have hfixed (k : Fin n) (hk : k ≠ i) : b k ∈ W := by
      apply (W.smul_mem_iff (hr k)).mp
      simpa [Y, hk, shear, hstat k] using hcol k
    have hxW : x ∈ W := hj ▸ hfixed j hji
    have hm : x + (t * β x) • d ∈ W := by simpa [Y, shear] using hcol i
    have hdW : d ∈ W :=
      (W.smul_mem_iff (mul_ne_zero ht hx)).mp ((W.add_mem_iff_right hxW).mp hm)
    change W = ⊤
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    by_cases hk : k = i
    · rwa [hk, hi]
    · exact hfixed k hk

end Witness

/-- The strictness witness in Theorem 5.1. The same sample works for all
nonzero times. The stated size bound also follows from the rank in `TestSet`. -/
theorem strictness_witness (hn : 1 ≤ n) (_hnN : n ≤ N)
    {K : Set (Vec n)} {d : Vec n} {β : Vec n → ℝ} {C : Set (Vec N)}
    (hK : Body K) (hβ : Speed K d β) (hC : TestSet n C) :
    ∃ X : Fin N → Vec n, (∀ i, X i ∈ interior K) ∧
      interior (imageBody X C) = ∅ ∧
      ∀ t : ℝ, t ≠ 0 → (interior (imageBody (shear d β t ∘ X) C)).Nonempty := by
  obtain ⟨e, he⟩ := Witness.exists_surjective_coordinates (vectorSpan ℝ C) hC.2.2
  obtain ⟨Y, hY, hbase, hmove⟩ := Witness.exists_columns hK hβ
  let X : Fin N → Vec n := Function.extend e Y (fun _ => 0)
  have hXe : X ∘ e = Y := funext (e.injective.extend_apply Y (fun _ => 0))
  have hX0 (i : Fin N) (hi : i ∉ range e) : X i = 0 :=
    Function.extend_apply' Y (fun _ => 0) i hi
  refine ⟨X, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ range e
    · obtain ⟨j, rfl⟩ := hi
      rw [show X (e j) = Y j from congrFun hXe j]
      exact hY j
    · rw [hX0 i hi]
      exact hK.full
  · apply Set.not_nonempty_iff_eq_empty.mp
    rw [Witness.interior_imageBody_iff hn hC.2.1 e he X hX0, hXe]
    exact hbase
  · intro t ht
    have hzero (i : Fin N) (hi : i ∉ range e) : (shear d β t ∘ X) i = 0 := by
      simp [shear, hX0 i hi, hβ.zero.self_of_nhds]
    rw [Witness.interior_imageBody_iff hn hC.2.1 e he _ hzero,
      Function.comp_assoc, hXe]
    exact hmove t ht

end Zonotope
