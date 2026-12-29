-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Basic
public import Zonotope.Chords
public import Zonotope.Shears

@[expose] public section
noncomputable section

/-!
# Finite slab presentations and the hyperplane slide

`HPoly.add_segment` and `HPoly.zone` use one-variable elimination in
`Zonotope.Chords`. The generic `slide_of_shear_pair` assembles a slide
from a speed and the moved-pair identities. For `hyperplane_slide`, projecting
the old rows leaves just one active equation, whose two roots give the endpoints.
-/

open Set
open scoped Pointwise Topology
namespace Zonotope

variable {n m : ℕ} {V : Set (Vec n)} {u v d : Vec n}

theorem HPoly.zero (n : ℕ) : HPoly ({0} : Set (Vec n)) := by
  refine ⟨Fin n, inferInstance, fun i => LinearMap.proj i, fun _ => 0, fun y => ?_⟩
  simp [funext_iff]

theorem HPoly.symm (h : HPoly V) (y : Vec n) : y ∈ V ↔ -y ∈ V := by
  obtain ⟨ι, _, f, c, hf⟩ := h
  simp [hf]

theorem HPoly.inter {W : Set (Vec n)} (hV : HPoly V) (hW : HPoly W) : HPoly (V ∩ W) := by
  obtain ⟨ι, hι, f, c, hf⟩ := hV
  obtain ⟨κ, hκ, g, b, hg⟩ := hW
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim f g, Sum.elim c b, fun y => ?_⟩
  simp [hf, hg, Sum.forall]

/-- The centered segment in coefficient coordinates. -/
theorem centered_segment_eq_image (d : Vec n) :
    segment ℝ (-d) d = (fun t : ℝ => t • d) '' Icc (-1 : ℝ) 1 := by
  let L : ℝ →ₗ[ℝ] Vec n := LinearMap.id.smulRight d
  rw [← segment_eq_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
  change _ = L.toAffineMap '' _
  rw [image_segment]
  simp [L]

theorem HPoly.cylinder (h : HPoly V) (d : Vec n) : HPoly (Chords.cylinder V d) := by
  classical
  obtain ⟨ι, hι, f, c, hf⟩ := h
  obtain ⟨g, b, _, hg⟩ := Chords.cylinder_slabs hf d
  exact ⟨_, Fintype.ofFinite _, g, b, hg⟩

/-- Eliminating the coefficient of a centered segment leaves the projected
constraints together with the old slabs widened by the segment. -/
theorem HPoly.add_segment (h : HPoly V) (d : Vec n) :
    HPoly (V + segment ℝ (-d) d) := by
  have hB := h.cylinder d
  obtain ⟨ι, hι, f, c, hf⟩ := h
  let W := {x | ∀ i, |f i x| ≤ c i + 1 * |f i d|}
  have hW : HPoly W := ⟨ι, hι, f, fun i => c i + 1 * |f i d|, fun _ => Iff.rfl⟩
  suffices V + segment ℝ (-d) d = Chords.cylinder V d ∩ W by
    rw [this]
    exact hB.inter hW
  ext x
  rw [centered_segment_eq_image, Set.mem_add, Set.mem_inter_iff]
  change _ ↔ x ∈ Chords.cylinder V d ∧ ∀ i, |f i x| ≤ c i + 1 * |f i d|
  rw [← Chords.thickened_iff hf zero_le_one]
  constructor
  · rintro ⟨w, hw, _, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, abs_le.mpr ht, by simpa using hw⟩
  rintro ⟨t, ht, hw⟩
  exact ⟨_, hw, t • d, ⟨t, abs_le.mp ht, rfl⟩, sub_add_cancel _ _⟩

/-- Split off one generator, allowing zero and redundant generators. -/
theorem Zono.eq_add_segment_tail (a : Fin (m + 1) → Vec n) :
    zone a = zone (fun i : Fin m => a i.succ) + segment ℝ (-(a 0)) (a 0) := by
  rw [centered_segment_eq_image]
  ext x
  rw [Set.mem_add]
  constructor
  · rintro ⟨c, hc, rfl⟩
    have hc' := Zono.mem_box.mp hc
    refine ⟨_, ⟨fun i => c i.succ, Zono.mem_box.mpr (fun i => hc' i.succ), rfl⟩,
      _, ⟨c 0, hc' 0, rfl⟩, ?_⟩
    simp [Fin.sum_univ_succ, add_comm]
  rintro ⟨_, ⟨c, hc, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
  refine ⟨Fin.cons t c, Zono.mem_box.mpr ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa using ht
    | succ j => simpa using Zono.mem_box.mp hc j
  · simp [Fin.sum_univ_succ, add_comm]

theorem HPoly.zone (a : Fin m → Vec n) : HPoly (Zonotope.zone a) := by
  induction m with
  | zero =>
    have heq : Zonotope.zone a = {0} := by
      ext x
      constructor
      · rintro ⟨c, _, rfl⟩
        simp
      rintro rfl
      exact ⟨0, Zono.mem_box.mpr (fun i => Fin.elim0 i), by simp⟩
    rw [heq]
    exact HPoly.zero n
  | succ m ih =>
    rw [Zono.eq_add_segment_tail]
    exact (ih _).add_segment _

theorem pair_eq_add_segments (V : Set (Vec n)) (u v : Vec n) :
    pair V u v = V + segment ℝ (-u) u + segment ℝ (-v) v := by
  rw [centered_segment_eq_image, centered_segment_eq_image]
  ext x
  simp_rw [Set.mem_add]
  constructor
  · rintro ⟨w, hw, r, hr, s, hs, rfl⟩
    exact ⟨_, ⟨w, hw, _, ⟨r, hr, rfl⟩, rfl⟩, _, ⟨s, hs, rfl⟩, rfl⟩
  rintro ⟨_, ⟨w, hw, _, ⟨r, hr, rfl⟩, rfl⟩, _, ⟨s, hs, rfl⟩, rfl⟩
  exact ⟨w, hw, r, hr, s, hs, rfl⟩

theorem HPoly.pair (h : HPoly V) (u v : Vec n) : HPoly (Zonotope.pair V u v) := by
  rw [pair_eq_add_segments]
  exact (h.add_segment u).add_segment v

theorem compact_pair (hc : IsCompact V) (u v : Vec n) : IsCompact (pair V u v) := by
  have hseg (d : Vec n) : IsCompact (segment ℝ (-d) d) := by
    rw [centered_segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  rw [pair_eq_add_segments]
  exact (hc.add (hseg u)).add (hseg v)

theorem HPoly.body (h : HPoly V) (hc : IsCompact V) (hcv : Convex ℝ V)
    (hint : (interior V).Nonempty) : Body V := by
  refine ⟨hc, hcv, h.symm, ?_⟩
  obtain ⟨ι, _, f, c, hf⟩ := h
  exact Chords.zero_mem_interior hf hint

/-- Turn the fiber computation into a slide. The speed supplies interior
at one point, and the shear homeomorphism carries it to each moved pair. -/
theorem slide_of_shear_pair {β : Vec n → ℝ} {l r : ℝ}
    (hV : HPoly V) (hc : IsCompact V) (hcv : Convex ℝ V)
    (hs : Speed (pair V u v) d β) (hl : l < 0) (hr : 0 < r)
    (hmove : ∀ t ∈ Icc l r,
      shear d β t '' pair V u v = pair V (u + t • d) (v + t • d)) :
    Slide (pair V u v) d β l r := by
  obtain ⟨x, hx, _⟩ := hs.moves
  have body (a b : Vec n) (hint : (interior (pair V a b)).Nonempty) : Body (pair V a b) :=
    (hV.pair a b).body (compact_pair hc a b) (Chords.convex_pair hcv a b) hint
  refine ⟨body u v ⟨x, hx⟩, hl, hr, hs, fun t ht => ?_⟩
  rw [hmove t ht]
  apply body
  rw [← hmove t ht]
  exact ⟨_, mem_interior_iff_mem_nhds.mpr
    ((hs.shearHomeomorph t).isOpenMap.image_mem_nhds (mem_interior_iff_mem_nhds.mp hx))⟩

variable {f : Vec n →ₗ[ℝ] ℝ}

/-- Pull each old slab back by the projection along d onto the kernel
of f. Add the kernel equation as the only slab active in direction d. -/
theorem HPoly.hyperplane_slabs (hV : HPoly V) (hker : V ⊆ LinearMap.ker f)
    (hd : f d ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → Vec n →ₗ[ℝ] ℝ) (b : ι → ℝ),
      (∀ y, y ∈ V ↔ ∀ i, |g i y| ≤ b i) ∧ ∀ i, g i d ≠ 0 → g i = f := by
  obtain ⟨ι, hι, g, c, hg⟩ := hV
  let P : Vec n →ₗ[ℝ] Vec n := LinearMap.id - ((f d)⁻¹ • f).smulRight d
  have hP (y : Vec n) : P y = y - (f y / f d) • d := by
    simp [P, div_eq_inv_mul]
  have hPd : P d = 0 := by rw [hP, div_self hd, one_smul, sub_self]
  let G : Option ι → Vec n →ₗ[ℝ] ℝ := (Option.elim · f (fun i => (g i).comp P))
  let B : Option ι → ℝ := (Option.elim · 0 c)
  refine ⟨Option ι, inferInstance, G, B, ?_, ?_⟩
  · intro y
    have fix (h : f y = 0) : P y = y := by simp [hP, h]
    constructor
    · intro hy
      have hfy := LinearMap.mem_ker.mp (hker hy)
      rintro (_ | i)
      · change |f y| ≤ 0
        simp [hfy]
      · change |g i (P y)| ≤ c i
        rw [fix hfy]
        exact (hg y).mp hy i
    intro h
    have hfy : f y = 0 := abs_nonpos_iff.mp (h none)
    apply (hg y).mpr
    intro i
    have hi : |g i (P y)| ≤ c i := h (some i)
    rwa [fix hfy] at hi
  · rintro (_ | i) hi
    · rfl
    · change g i (P d) ≠ 0 at hi
      simp [hPd] at hi

/-- Transversality makes the cylinder over V full-dimensional. -/
theorem interior_add_span_of_ker (hcv : Convex ℝ V) (h₀ : (0 : Vec n) ∈ V)
    (hspan : Submodule.span ℝ V = LinearMap.ker f) (hd : f d ≠ 0) :
    (interior (V + (Submodule.span ℝ {d} : Set (Vec n)))).Nonempty := by
  apply Chords.interior_add_span_of_span_eq_top hcv h₀
  rw [hspan]
  apply top_unique
  intro y _
  refine Submodule.mem_sup.mpr
    ⟨y - (f y / f d) • d, ?_, _, Submodule.mem_span_singleton.mpr ⟨f y / f d, rfl⟩,
      sub_add_cancel _ _⟩
  rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hd, sub_self]

/-- The individual roots for f on the moved generators are already
ordered, regardless of the orientation of the chosen normal. -/
theorem hyperplane_interval (hsign : f u * f v < 0) :
    let d := u - v
    let l := -(f u / f d)
    let r := -(f v / f d)
    f d ≠ 0 ∧ l < 0 ∧ 0 < r ∧
      (∀ t ∈ Icc l r, |f ((1 / 2 : ℝ) • (u + v) + t • d)| ≤ |f d| / 2) ∧
      f (u + l • d) = 0 ∧ f (v + r • d) = 0 := by
  let d := u - v
  have heq : f d = f u - f v := map_sub f u v
  have hdiv : 0 < f u / f d ∧ f v / f d < 0 := by
    rw [heq]
    rcases mul_neg_iff.mp hsign with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hd : 0 < f u - f v := by linarith
      exact ⟨div_pos hu hd, div_neg_of_neg_of_pos hv hd⟩
    · have hd : f u - f v < 0 := by linarith
      exact ⟨div_pos_of_neg_of_neg hu hd, div_neg_of_pos_of_neg hv hd⟩
  have hd : f d ≠ 0 := by
    intro h
    simp [h] at hdiv
  have root (x : Vec n) : f (x + (-(f x / f d)) • d) = 0 := by
    rw [map_add, map_smul, smul_eq_mul, neg_mul, div_mul_cancel₀ _ hd, add_neg_cancel]
  refine ⟨hd, neg_neg_of_pos hdiv.1, neg_pos.mpr hdiv.2, ?_, root u, root v⟩
  intro t ht
  obtain ⟨hl, hr⟩ := ht
  let a := (1 / 2 : ℝ) • (u + v)
  change |f (a + t • d)| ≤ |f d| / 2
  rw [map_add, map_smul f t d, smul_eq_mul, ← sub_neg_eq_add, ← neg_mul, Chords.slab_iff hd,
    sub_neg_eq_add, show |f d| / 2 / |f d| = 1 / 2 by field_simp]
  have hmid : f a / f d = (f u / f d + f v / f d) / 2 := by
    unfold a
    rw [map_smul, map_add, smul_eq_mul]
    ring
  have hdiff : f u / f d - f v / f d = 1 := by
    rw [← sub_div, ← heq, div_self hd]
  change -(f u / f d) ≤ t at hl
  change t ≤ -(f v / f d) at hr
  rw [hmid, abs_le]
  constructor <;> linarith only [hl, hr, hdiff]

/-- Hyperplane case of the geometric slide, with explicit endpoints.
The first generator enters the hyperplane on the left, the second on the right. -/
theorem hyperplane_slide_explicit
    (hV : HPoly V) (hc : IsCompact V) (hcv : Convex ℝ V) (h₀ : (0 : Vec n) ∈ V)
    (hspan : Submodule.span ℝ V = LinearMap.ker f) (hsign : f u * f v < 0)
    (huv : LinearIndependent ℝ ![u, v]) :
    let d := u - v
    let l := -(f u / f d)
    let r := -(f v / f d)
    ∃ β, Slide (pair V u v) d β l r ∧
      (∀ t ∈ Icc l r, shear d β t '' pair V u v = pair V (u + t • d) (v + t • d)) ∧
      f (u + l • d) = 0 ∧ f (v + r • d) = 0 := by
  obtain ⟨hd, hl, hr, hI, hu, hv⟩ := hyperplane_interval hsign
  have hker : V ⊆ LinearMap.ker f := by
    rw [← hspan]
    exact Submodule.subset_span
  obtain ⟨ι, hι, g, c, hg, hactive⟩ := hV.hyperplane_slabs hker hd
  have hint := interior_add_span_of_ker hcv h₀ hspan hd
  obtain ⟨β, hs, hmove⟩ := exists_shear_pair_indexed hc hcv hg huv hint
    (fun i hi => by rw [hactive i hi]; exact hsign)
  have hm (t : ℝ) (ht : t ∈ Icc (-(f u / f (u - v))) (-(f v / f (u - v)))) :=
    hmove t (fun i hi => by rw [hactive i hi]; exact hI t ht)
  exact ⟨β, slide_of_shear_pair hV hc hcv hs hl hr hm, hm, hu, hv⟩

/-- The hyperplane slide, packaged for choosing either endpoint of a tree.
The strict sign hypothesis implies that f is nonzero. -/
theorem hyperplane_slide
    (hV : HPoly V) (hc : IsCompact V) (hcv : Convex ℝ V) (h₀ : (0 : Vec n) ∈ V)
    (hspan : Submodule.span ℝ V = LinearMap.ker f) (hsign : f u * f v < 0)
    (huv : LinearIndependent ℝ ![u, v]) :
    ∃ β l r, Slide (pair V u v) (u - v) β l r ∧
      (∀ t ∈ Icc l r, shear (u - v) β t '' pair V u v =
        pair V (u + t • (u - v)) (v + t • (u - v))) ∧
      ∀ t ∈ ({l, r} : Set ℝ), f (u + t • (u - v)) = 0 ∨ f (v + t • (u - v)) = 0 := by
  obtain ⟨β, hs, hm, hu, hv⟩ := hyperplane_slide_explicit hV hc hcv h₀ hspan hsign huv
  refine ⟨β, _, _, hs, hm, ?_⟩
  intro t ht
  rcases Set.mem_insert_iff.mp ht with rfl | ht
  · exact Or.inl hu
  · rw [Set.mem_singleton_iff] at ht
    exact Or.inr (ht.symm ▸ hv)

end Zonotope
