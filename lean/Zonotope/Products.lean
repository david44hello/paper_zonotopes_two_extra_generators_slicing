-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.Sharp

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology
namespace Zonotope

variable {n m k : ℕ} {K : Set (Vec n)} {L : Set (Vec m)}

/-- Split coordinates into two blocks, with inverse given by Fin.append. -/
private def splitCoords (n m : ℕ) : Vec (n + m) ≃ₗ[ℝ] Vec n × Vec m where
  toEquiv := (Fin.appendEquiv n m).symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem split_cube (n m : ℕ) :
    splitCoords n m '' cube (n + m) = cube n ×ˢ cube m := by
  rw [LinearEquiv.image_eq_preimage_symm]
  ext p
  change Fin.append p.1 p.2 ∈ cube (n + m) ↔ p.1 ∈ cube n ∧ p.2 ∈ cube m
  simp only [cube, mem_Icc, Pi.le_def, Fin.forall_fin_add, Fin.append_left, Fin.append_right]
  exact and_and_and_comm

private theorem parallel_product (A : (Vec n × Vec m) ≃ₗ[ℝ] Vec k)
    (hK : Parallel K) (hL : Parallel L) : Parallel (A '' (K ×ˢ L)) := by
  have hk : k = n + m := by simpa [Vec, Module.finrank_prod] using A.finrank_eq.symm
  subst k
  obtain ⟨B, rfl⟩ := hK
  obtain ⟨C, rfl⟩ := hL
  refine ⟨((splitCoords n m).trans (B.prodCongr C)).trans A, ?_⟩
  rw [prod_image_image_eq, ← split_cube, image_image, image_image]
  rfl

private theorem interior_product (A : (Vec n × Vec m) ≃ₗ[ℝ] Vec k)
    {x : Vec n} {y : Vec m} (hx : x ∈ interior K) (hy : y ∈ interior L) :
    A (x, y) ∈ interior (A '' (K ×ˢ L)) := by
  have he : interior (A '' (K ×ˢ L)) = A '' interior (K ×ˢ L) :=
    (A.toContinuousLinearEquiv.toHomeomorph.image_interior _).symm
  rw [he, interior_prod_eq]
  exact mem_image_of_mem _ ⟨hx, hy⟩

private theorem body_product (A : (Vec n × Vec m) ≃ₗ[ℝ] Vec k)
    (hK : Body K) (hL : Body L) : Body (A '' (K ×ˢ L)) := by
  refine ⟨(hK.compact.prod hL.compact).image A.toContinuousLinearEquiv.continuous,
    (hK.convex.prod hL.convex).linear_image A.toLinearMap, ?_, ?_⟩
  · intro z
    rw [A.image_eq_preimage_symm, mem_preimage, mem_preimage, map_neg]
    exact and_congr (hK.symm _) (hL.symm _)
  · rw [← map_zero A]
    exact interior_product A hK.full hL.full

/-- Read the moving factor in the original coordinates. -/
private def productFst (A : (Vec n × Vec m) ≃ₗ[ℝ] Vec k) : Vec k →ₗ[ℝ] Vec n :=
  (LinearMap.fst ℝ (Vec n) (Vec m)).comp A.symm.toLinearMap

private theorem productFst_apply (A : (Vec n × Vec m) ≃ₗ[ℝ] Vec k) (p : Vec n × Vec m) :
    productFst A (A p) = p.1 := by
  change (A.symm (A p)).1 = p.1
  rw [A.symm_apply_apply]

variable {d : Vec n} {β : Vec n → ℝ} {l r : ℝ}

private theorem speed_product (A : (Vec n × Vec m) ≃ₗ[ℝ] Vec k)
    (h : Speed K d β) (hL : Body L) :
    Speed (A '' (K ×ˢ L)) (A (d, 0)) (β ∘ productFst A) := by
  classical
  have hc := (productFst A).continuous_of_finiteDimensional
  refine ⟨?_, ?_, ?_, h.cont.comp hc, ?_, ?_, ?_⟩
  · intro he
    have hd := congrArg (productFst A) he
    rw [productFst_apply, map_zero] at hd
    exact h.ne hd
  · intro z
    simp only [Function.comp_apply, map_neg, h.odd]
  · intro z s
    simp only [Function.comp_apply, map_add, map_smul, productFst_apply, h.inv]
  · obtain ⟨a, ha⟩ := h.pieces
    refine ⟨a.image fun p => (p.1.comp (productFst A), p.2), fun z => ?_⟩
    obtain ⟨p, hp, hd, hz⟩ := ha (productFst A z)
    refine ⟨_, Finset.mem_image_of_mem _ hp, ?_, hz⟩
    simp only [LinearMap.comp_apply, productFst_apply, hd]
  · have ht : Tendsto (productFst A) (𝓝 0) (𝓝 0) := by
      simpa using hc.tendsto 0
    exact ht.eventually h.zero
  · obtain ⟨x, hx, hne⟩ := h.moves
    refine ⟨A (x, 0), interior_product A hx hL.full, ?_⟩
    rwa [Function.comp_apply, productFst_apply]

/-- Shearing in the first factor commutes with passage to the image of the product. -/
private theorem shear_product (A : (Vec n × Vec m) ≃ₗ[ℝ] Vec k) (t : ℝ) :
    shear (A (d, 0)) (β ∘ productFst A) t '' (A '' (K ×ˢ L)) =
      A '' ((shear d β t '' K) ×ˢ L) := by
  calc
    _ = A '' ((shear d β t '' K) ×ˢ (id '' L)) := by
      rw [prod_image_image_eq, image_image, image_image]
      apply image_congr
      rintro ⟨x, y⟩ _
      rw [shear, Function.comp_apply, productFst_apply, ← map_smul, ← map_add]
      exact congrArg A (Prod.ext rfl (by simp))
    _ = _ := by rw [image_id]

private theorem slide_product (A : (Vec n × Vec m) ≃ₗ[ℝ] Vec k)
    (s : Slide K d β l r) (hL : Body L) :
    Slide (A '' (K ×ˢ L)) (A (d, 0)) (β ∘ productFst A) l r := by
  refine ⟨body_product A s.base hL, s.left, s.right, speed_product A s.speed hL, ?_⟩
  intro t ht
  rw [shear_product]
  exact body_product A (s.body t ht) hL

/-- Run the first tree with the other factor fixed. At each leaf, the unused
depth of the first tree is still available in addition to the allowance E. -/
private theorem reduce_product_left {D E : ℕ} (A : (Vec n × Vec m) ≃ₗ[ℝ] Vec k)
    (hK : Reduces D K) (hL : Body L)
    (finish : ∀ {P : Set (Vec n)} (F : ℕ), Body P → Parallel P →
      Reduces (F + E) (A '' (P ×ˢ L))) :
    Reduces (D + E) (A '' (K ×ˢ L)) := by
  induction hK with
  | leaf hP hp => exact finish _ hP hp
  | node s _ _ il ir =>
    rw [Nat.add_right_comm]
    refine Tree.node (slide_product A s hL) ?_ ?_
    · rw [shear_product]
      exact il
    · rw [shear_product]
      exact ir

/-- Corollary 3.2. The two factors may be reduced successively in any linear
coordinates on their product, with the two depth bounds added. -/
theorem product_reduction {n m k D E : ℕ} (A : (Vec n × Vec m) ≃ₗ[ℝ] Vec k)
    {K : Set (Vec n)} {L : Set (Vec m)} (hK : Reduces D K) (hL : Reduces E L) :
    Reduces (D + E) (A '' (K ×ˢ L)) := by
  refine reduce_product_left A hK hL.body ?_
  intro P F hP hp
  rw [Nat.add_comm F E, ← image_swap_prod L P, ← image_comp]
  let B := (LinearEquiv.prodComm ℝ (Vec m) (Vec n)).trans A
  refine reduce_product_left (E := F) B hL hP ?_
  intro Q _ hQ hq
  exact Tree.leaf (body_product B hQ hP) (parallel_product B hq hp)

/-- A linear change of coordinates preserves the depth bound. The second
factor here is the zero-dimensional cube, which requires no slides. -/
theorem linear_reduction {n D : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) {K : Set (Vec n)}
    (hK : Reduces D K) : Reduces D (A '' K) := by
  have h0 : Reduces 0 (cube 0) :=
    Tree.leaf (cube_body 0) ⟨LinearEquiv.refl ℝ _, (image_id _).symm⟩
  let B : (Vec n × Vec 0) ≃ₗ[ℝ] Vec n := LinearEquiv.prodUnique.trans A
  have h := product_reduction B hK h0
  change Reduces D ((A ∘ Prod.fst) '' (K ×ˢ cube 0)) at h
  rw [image_comp, fst_image_prod K ⟨0, interior_subset (cube_body 0).full⟩] at h
  exact h

end Zonotope
