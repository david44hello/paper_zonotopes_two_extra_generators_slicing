-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.PolySlide
public import Zonotope.Endpoint
public import Zonotope.Sharp
public import Zonotope.ReductionDefs

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

open scoped Pointwise

variable {n : ℕ} {V : Set (Vec n)} {u v : Vec n} {ι : Type} [Fintype ι]

theorem active_constraint {f : ι → Vec n →ₗ[ℝ] ℝ} {c : ι → ℝ}
    (hc : IsCompact V) (hne : V.Nonempty)
    (hV : ∀ x, x ∈ V ↔ ∀ i, |f i x| ≤ c i)
    {d : Vec n} (hd : d ≠ 0) : ∃ i, f i d ≠ 0 := by
  by_contra! hall
  obtain ⟨x,hx⟩ := hne
  obtain ⟨C,hC⟩ := hc.isBounded.exists_norm_le
  have C0 := (norm_nonneg x).trans (hC x hx)
  let t := (C+1)/‖d‖
  have ht : t • d ∈ V := by
    refine (hV _).mpr fun i => ?_
    simpa [hall] using (abs_nonneg (f i x)).trans ((hV x).mp hx i)
  have hp := norm_pos_iff.mpr hd
  have h := hC _ ht
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by unfold t; positivity : 0 ≤ t),
    show t * ‖d‖ = C+1 from div_mul_cancel₀ _ hp.ne'] at h
  linarith

/-- The paired movement for a finite slab presentation, allowing zero widths.
Only active rows constrain the parameter. Each endpoint kills exactly one
of the two moved vectors on a row which was active initially. -/
theorem pair_slide {f : ι → Vec n →ₗ[ℝ] ℝ} {c : ι → ℝ}
    (hc : IsCompact V) (hcv : Convex ℝ V)
    (hV : ∀ x, x ∈ V ↔ ∀ i, |f i x| ≤ c i)
    (hi : LinearIndependent ℝ ![u,v])
    (hint : (interior (V + (Submodule.span ℝ {u-v} : Set (Vec n)))).Nonempty)
    (hs : ∀ i, f i (u-v) ≠ 0 → f i u * f i v < 0) :
    ∃ β l r, Slide (pair V u v) (u-v) β l r ∧
      (∀ t, t ∈ Icc l r ↔ ∀ i, f i (u-v) ≠ 0 →
        |f i ((1/2 : ℝ) • (u+v) + t • (u-v))| ≤ |f i (u-v)|/2) ∧
      (∀ t ∈ Icc l r, shear (u-v) β t '' pair V u v = pair V (u+t • (u-v)) (v+t • (u-v))) ∧
      (∀ t ∈ ({l, r} : Set ℝ), ∃ i, f i (u-v) ≠ 0 ∧
        (f i (u+t • (u-v)) = 0 ∨ f i (v+t • (u-v)) = 0)) := by
  obtain ⟨β,hβ,move⟩ := exists_shear_pair_indexed hc hcv hV hi hint hs
  have ne : V.Nonempty := by
    obtain ⟨x,hx,_⟩ := hβ.moves
    obtain ⟨w,hw,_⟩ := interior_subset hx
    exact ⟨w,hw⟩
  obtain ⟨l,r,hl,hr,hadm,hend⟩ :=
    endpoint_pair f u v (active_constraint hc ne hV hβ.ne) hs
  have he := fun t ht => move t ((hadm t).mp ht)
  exact ⟨β,l,r,slide_of_shear_pair ⟨ι,inferInstance,f,c,hV⟩ hc hcv hβ hl hr he,hadm,he,hend⟩

theorem Frame.zone_mem (b : Frame n) (x : Vec n) :
    x ∈ zone b ↔ ∀ i, |b.coord i x| ≤ 1 := by
  constructor
  · rintro ⟨t,ht,rfl⟩ i
    have he (j : Fin n) : b.coord i (b j) = if j = i then 1 else 0 := b.repr_self_apply j i
    simp only [map_sum, map_smul, he, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact abs_le.mpr (Zono.mem_box.mp ht i)
  · intro h
    refine ⟨fun i => b.coord i x, Zono.mem_box.mpr (fun i => abs_le.mp (h i)), ?_⟩
    exact b.sum_repr x

theorem Frame.body (b : Frame n) : Body (zone b) :=
  Zono.body b.span_eq

theorem Frame.cylinder (b : Frame n) (d : Vec n) :
    (interior (zone b + (Submodule.span ℝ {d} : Set (Vec n)))).Nonempty := by
  exact ⟨0,interior_mono (Set.subset_add_left _ (Submodule.zero_mem _)) b.body.full⟩

theorem Frame.core_body (b : Frame n) (u v : Vec n) : Body (core b u v) := by
  have h : zone b ⊆ pair (zone b) u v := by
    intro x hx
    exact ⟨x,hx,0,by simp,0,by simp,by simp⟩
  exact ((HPoly.zone b).pair u v).body (compact_pair b.body.compact _ _)
    (Chords.convex_pair b.body.convex _ _) ⟨0,interior_mono h b.body.full⟩

end Zonotope
