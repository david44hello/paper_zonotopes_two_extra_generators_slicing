-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.PlaneOrder

@[expose] public section
noncomputable section

open Set
open scoped Pointwise
namespace Zonotope

namespace Plane

variable {n : ℕ} {P V : Set (Vec n)} {e g u v x : Vec n}
  {f F : Vec n →ₗ[ℝ] ℝ} {S : Finset ℝ} {w : ℝ → ℝ}

/-- Each endpoint has an active aligned row killing one moved generator.
When the remaining sum is just the enlarged base, use its kernel equation alone. -/
theorem Oriented.slide (h : Oriented e g S u v) (hc : Coords P e g f)
    (hw : ∀ s ∈ S, 0 < w s) (t : ℝ) :
    let V := pile P e g t w S
    ∃ β l r, Slide (pair V u v) (u - v) β l r ∧
      (∀ z ∈ Icc l r, shear (u - v) β z '' pair V u v =
        pair V (u + z • (u - v)) (v + z • (u - v))) ∧
      ∀ z ∈ ({l, r} : Set ℝ), ∃ F : Vec n →ₗ[ℝ] ℝ, Aligned e g S F ∧ F (u - v) ≠ 0 ∧
        (F (u + z • (u - v)) = 0 ∨ F (v + z • (u - v)) = 0) := by
  have hsign := h.sign_of_base hc.fe hc.fg
  have hd : f (u - v) ≠ 0 := (hyperplane_interval hsign).1
  have hi := h.independent hc
  dsimp only
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [pile, Finset.sum_empty, add_zero]
    have hb := extend_base hc.base (t • e)
    obtain ⟨β, l, r, hs, hm, hend⟩ := hyperplane_slide hb.slabs hb.compact hb.convex
      hb.zero (hc.span_base t) hsign hi
    exact ⟨β, l, r, hs, hm, fun z hz => ⟨f, Or.inl hc.fe, hd, hend z hz⟩⟩
  obtain ⟨hb, hsub⟩ := pile_base hc.base e g t w S
  obtain ⟨ι, hι, F, c, hF, ha⟩ := hc.present hS hw t
  have hint : (interior (pile P e g t w S + (line (u - v) : Set (Vec n)))).Nonempty := by
    apply Set.Nonempty.mono (interior_mono (Set.add_subset_add hsub (Set.Subset.refl _)))
    exact interior_add_span_of_ker hc.base.convex hc.base.zero hc.ker hd
  obtain ⟨β, l, r, hs, _, hm, hend⟩ := pair_slide hb.compact hb.convex hF hi hint
    (fun i => h.sign (ha i))
  refine ⟨β, l, r, hs, hm, fun z hz => ?_⟩
  obtain ⟨i, hne, hkill⟩ := hend z hz
  exact ⟨F i, ha i, hne, hkill⟩

/-- The killed segment can be absorbed without increasing the number of slopes. -/
theorem Oriented.absorb (h : Oriented e g S u v) (hp : Packed P e g S V)
    (hF : Aligned e g S F) (hd : F (u - v) ≠ 0) (hx : x ∈ line g ⊔ line e)
    (hz : F x = 0) : Packed P e g S (V + seg x) := by
  rcases decompose hx with ⟨c, rfl⟩ | ⟨s, c, hc, rfl⟩
  · exact hp.add_line c
  rw [map_smul, smul_eq_mul] at hz
  have hs := h.root_mem hF hd ((mul_eq_zero.mp hz).resolve_left hc)
  simpa only [Finset.insert_eq_of_mem hs] using hp.add_ray s c hc

/-- The remaining slopes, together with at most one new slope, suffice at either endpoint. -/
theorem Oriented.endpoint (h : Oriented e g S u v) (hp : Packed P e g S V)
    (hF : Aligned e g S F) (hd : F (u - v) ≠ 0) (z : ℝ)
    (hz : F (u + z • (u - v)) = 0 ∨ F (v + z • (u - v)) = 0) :
    ∃ T : Finset ℝ, Packed P e g T (pair V (u + z • (u - v)) (v + z • (u - v))) ∧
      T.card ≤ S.card + 1 := by
  have add (x y : Vec n) (hx : x ∈ line g ⊔ line e) (hy : y ∈ line g ⊔ line e)
      (hzero : F x = 0) :
      ∃ T : Finset ℝ, Packed P e g T (pair V x y) ∧ T.card ≤ S.card + 1 := by
    obtain ⟨T, hT, hcard, _⟩ := (h.absorb hp hF hd hx hzero).insert_vector hy
    rw [pair_eq_add_segments]
    exact ⟨T, hT, hcard⟩
  obtain ⟨hu, hv⟩ := h.mem
  have hm : z • (u - v) ∈ line g ⊔ line e := Submodule.smul_mem _ _ (Submodule.sub_mem _ hu hv)
  have hu' := Submodule.add_mem _ hu hm
  have hv' := Submodule.add_mem _ hv hm
  rcases hz with hz | hz
  · exact add _ _ hu' hv' hz
  rw [MixedSlide.pair_swap]
  exact add _ _ hv' hu' hz

end Plane
end Zonotope
