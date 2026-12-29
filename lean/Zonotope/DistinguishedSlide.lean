-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.DistinguishedBasic

@[expose] public section
noncomputable section

open Set
open scoped Pointwise
namespace Zonotope

namespace Distinguished

variable {n q : ℕ} {P K : Set (Vec n)} {e : Vec n}

/-- A normal that vanishes on W detects the coefficient of the transverse vector. -/
theorem mem_of_normal_zero {W : Submodule ℝ (Vec n)} {f : Vec n →ₗ[ℝ] ℝ} {z x : Vec n}
    (hle : W ≤ LinearMap.ker f) (hz : f z ≠ 0) (hx : x ∈ W ⊔ line z) (hf : f x = 0) :
    x ∈ W := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [map_add, LinearMap.mem_ker.mp (hle hu), zero_add, map_smul, smul_eq_mul] at hf
  rwa [(mul_eq_zero.mp hf).resolve_right hz, zero_smul, add_zero]

/-- A proper subspace that becomes the whole space on adding one vector
is the kernel of a form nonzero on that vector. -/
theorem normal {W : Submodule ℝ (Vec n)} {z : Vec n} (hw : W < ⊤)
    (ht : W ⊔ line z = ⊤) :
    ∃ f : Vec n →ₗ[ℝ] ℝ, W = LinearMap.ker f ∧ f z ≠ 0 := by
  have hz : z ∉ W := fun hz => hw.ne ((sup_eq_left.mpr (line_le hz)).symm.trans ht)
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_notMem hz
  refine ⟨f, le_antisymm hle ?_, hf⟩
  intro x hx
  have hm : x ∈ W ⊔ line z := by rw [ht]; exact Submodule.mem_top
  exact mem_of_normal_zero hle hf hm (LinearMap.mem_ker.mp hx)

/-- The old base and the q intervals from induction cannot span the ambient space.
The horizontal complement has dimension q+1. -/
theorem rest_proper {H : Submodule ℝ (Vec n)} (hc : IsCompl H (ambient P))
    (hd : Module.finrank ℝ H = q+1) (hp : BasePoly P) (b : Fin q → Vec n) :
    ambient (P + zone b) < ⊤ := by
  rw [span_add hp.zero (zero_zone b), span_zone]
  apply Submodule.lt_top_of_finrank_lt_finrank
  have hdim := Submodule.finrank_add_finrank_le_of_disjoint hc.disjoint
  rw [hd] at hdim
  have hb : Module.finrank ℝ (ambient (range b)) ≤ q := by
    simpa only [Set.finrank, Fintype.card_fin] using finrank_range_le_card (R := ℝ) b
  exact lt_of_le_of_lt
    (Submodule.finrank_add_le_finrank_add_finrank (ambient P) (ambient (range b))) (by omega)

/-- Fullness of the leaf supplies transversality, without any restriction on the
directions of the intervals delivered by the induction hypothesis. -/
theorem leaf_normal {V : Set (Vec n)} {z : Vec n} {a γ : ℝ}
    (hv : BasePoly V) (hp : ambient V < ⊤) (he : e ∈ ambient V)
    (hb : Body (V + seg (a • e + z) + seg (γ • z))) :
    ∃ f : Vec n →ₗ[ℝ] ℝ, ambient V = LinearMap.ker f ∧ f z ≠ 0 ∧ f e = 0 := by
  have ht := span_body hb
  have hz : line (γ • z) ≤ line z := line_le ((line z).smul_mem _ (mem_line z))
  rw [span_add_seg (seg_base hv _).zero, span_add_seg hv.zero,
    sup_shift ((ambient V).smul_mem a he), sup_eq_left.mpr (hz.trans le_sup_right)] at ht
  obtain ⟨f, hker, hf⟩ := normal hp ht
  exact ⟨f, hker, hf, LinearMap.mem_ker.mp (hker ▸ he)⟩

theorem returns_pair (P : Set (Vec n)) (b : Fin q → Vec n) {x y : Vec n}
    (h : x ∈ line e ∨ y ∈ line e) :
    Returns P e (q+1) (pair (P + zone b) x y) := by
  rw [pair_eq_add_segments]
  change Returns P e (q+1) (P + zone b + seg x + seg y)
  rcases h with hx | hy
  · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx
    refine ⟨|t|, abs_nonneg _, Fin.cons y b, ?_⟩
    rw [zone_cons, seg_abs]
    ac_rfl
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hy
  refine ⟨|t|, abs_nonneg _, Fin.cons x b, ?_⟩
  rw [zone_cons, seg_abs]
  ac_rfl

/-- In the plane through the original and new distinguished directions, place the
generator over the old base against the negatively oriented returned interval. -/
theorem opposed {f : Vec n →ₗ[ℝ] ℝ} {z : Vec n} {a γ : ℝ}
    (hne : e ≠ 0) (ha : a ≠ 0) (hγ : 0 < γ) (he : f e = 0) (hz : f z ≠ 0) :
    f (a • e + z) * f ((-γ) • z) < 0 ∧
      LinearIndependent ℝ ![a • e + z, (-γ) • z] := by
  have hx : f (a • e + z) = f z := by rw [map_add, map_smul, he, smul_zero, zero_add]
  constructor
  · rw [hx, map_smul, smul_eq_mul, mul_left_comm]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hγ) (mul_self_pos.mpr hz)
  have hn : z ≠ 0 := fun h => hz (by rw [h, map_zero])
  refine linearIndependent_fin2.mpr ⟨smul_ne_zero (neg_ne_zero.mpr hγ.ne') hn, ?_⟩
  intro c hc
  change c • (-γ) • z = a • e + z at hc
  rw [smul_smul] at hc
  have hm := congrArg f hc
  rw [map_smul, smul_eq_mul, hx] at hm
  have hone : c * -γ = 1 := mul_right_cancel₀ hz (hm.trans (one_mul _).symm)
  rw [hone, one_smul] at hc
  exact smul_ne_zero ha hne (add_right_cancel (hc.symm.trans (zero_add _).symm))

/-- At either endpoint the killed column is on the original line. The other
column can be prepended to the list of returned intervals. -/
theorem slide_pair (b : Fin q → Vec n) {f : Vec n →ₗ[ℝ] ℝ} {x y z : Vec n}
    (hv : BasePoly (P + zone b)) (hker : ambient (P + zone b) = LinearMap.ker f)
    (he : f e = 0) (hz : f z ≠ 0) (hx : x ∈ line e ⊔ line z) (hy : y ∈ line e ⊔ line z)
    (hsign : f x * f y < 0) (hli : LinearIndependent ℝ ![x,y]) :
    Tree (Returns P e (q+1)) 1 (pair (P + zone b) x y) := by
  obtain ⟨β, l, r, hs, hm, hend⟩ :=
    hyperplane_slide hv.slabs hv.compact hv.convex hv.zero hker hsign hli
  have edge (t : ℝ) (ht : t ∈ Icc l r) (ht' : t ∈ ({l,r} : Set ℝ)) :
      Tree (Returns P e (q+1)) 0 (shear (x-y) β t '' pair (P + zone b) x y) := by
    refine Tree.leaf (hs.body t ht) ?_
    rw [hm t ht]
    apply returns_pair
    have hd := (line e ⊔ line z).smul_mem t ((line e ⊔ line z).sub_mem hx hy)
    have hle : line e ≤ LinearMap.ker f := line_le (LinearMap.mem_ker.mpr he)
    exact (hend t ht').imp
      (mem_of_normal_zero hle hz ((line e ⊔ line z).add_mem hx hd))
      (mem_of_normal_zero hle hz ((line e ⊔ line z).add_mem hy hd))
  have hlr := (hs.left.trans hs.right).le
  exact Tree.node hs (edge l ⟨le_rfl, hlr⟩ (by simp)) (edge r ⟨hlr, le_rfl⟩ (by simp))

/-- Finish the nonhorizontal case of the induction at a leaf. A zero returned
segment needs no movement. A positive one takes just the hyperplane slide. -/
theorem finish_leaf {H : Submodule ℝ (Vec n)} {z : Vec n} {a : ℝ}
    (hc : IsCompl H (ambient P)) (hd : Module.finrank ℝ H = q+1) (hp : BasePoly P)
    (he : e ∈ ambient P) (hne : e ≠ 0) (ha : a ≠ 0)
    (hb : Body K) (hr : Returns (P + seg (a • e + z)) z q K) :
    Tree (Returns P e (q+1)) 1 K := by
  obtain ⟨γ, hγ, b, rfl⟩ := hr
  rcases hγ.eq_or_lt with h0 | hpos
  · refine Tree.leaf hb ⟨0, le_rfl, Fin.cons (a • e + z) b, ?_⟩
    rw [← h0, zero_smul, zero_smul, seg_zero, seg_zero, zone_cons]
    ac_rfl
  have hv := zone_base hp b
  have hmem : e ∈ ambient (P + zone b) := by
    rw [span_add hp.zero (zero_zone _)]
    exact Submodule.mem_sup_left he
  rw [show P + seg (a • e + z) + seg (γ • z) + zone b =
    P + zone b + seg (a • e + z) + seg (γ • z) by ac_rfl] at hb ⊢
  obtain ⟨f, hker, hfz, hfe⟩ := leaf_normal hv (rest_proper hc hd hp b) hmem hb
  obtain ⟨hsign, hli⟩ := opposed hne ha hpos hfe hfz
  have hx : a • e + z ∈ line e ⊔ line z :=
    Submodule.mem_sup.mpr ⟨_, (line e).smul_mem _ (mem_line e), _, mem_line z, rfl⟩
  have hy : (-γ) • z ∈ line e ⊔ line z :=
    Submodule.mem_sup_right ((line z).smul_mem _ (mem_line z))
  have ht := slide_pair b hv hker hfe hfz hx hy hsign hli
  rw [pair_eq_add_segments, neg_smul] at ht
  change Tree _ _ (_ + _ + seg (-(γ • z))) at ht
  rwa [seg_neg] at ht

end Distinguished

end Zonotope
