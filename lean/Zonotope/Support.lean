-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.CentroidDefs
public import Zonotope.Basic
public import Zonotope.Shears
public import Zonotope.PolarBody
public import Zonotope.Maps

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

variable {n : ℕ} {f : Vec n → ℝ} {E : LawNorm} {K : Set (Vec n)}

/-- Intersection of the supporting half-spaces prescribed by `f`. -/
def supportBody (f : Vec n → ℝ) : Set (Vec n) :=
  {x | ∀ u, dotProduct u x ≤ f u}

/-- The three norm laws needed to construct a symmetric convex body. -/
structure SupportNorm (f : Vec n → ℝ) : Prop where
  hom : ∀ (a : ℝ) (u : Vec n), f (a • u) = |a| * f u
  triangle : ∀ u v, f (u + v) ≤ f u + f v
  pos : ∀ u, u ≠ 0 → 0 < f u

namespace SupportNorm

/-- Bundle the norm laws for use with the seminorm form of Hahn–Banach. -/
def toSeminorm (hf : SupportNorm f) : Seminorm ℝ (Vec n) :=
  Seminorm.of f hf.triangle (fun a u => by rw [Real.norm_eq_abs, hf.hom])

theorem zero (hf : SupportNorm f) : f 0 = 0 := map_zero hf.toSeminorm

theorem nonneg (hf : SupportNorm f) (u : Vec n) : 0 ≤ f u :=
  apply_nonneg hf.toSeminorm u

theorem neg (hf : SupportNorm f) (u : Vec n) : f (-u) = f u :=
  map_neg_eq_map hf.toSeminorm u

/-- Bounding each coordinate in the standard basis gives a bound in the sup norm. -/
theorem upper (hf : SupportNorm f) (u : Vec n) :
    f u ≤ (∑ i : Fin n, f (Pi.single i 1)) * ‖u‖ := by
  have hs := Finset.le_sum_of_subadditive f hf.zero.le hf.triangle Finset.univ
    (fun i => (Pi.single i (u i) : Vec n))
  rw [Finset.univ_sum_single] at hs
  rw [Finset.sum_mul]
  refine hs.trans (Finset.sum_le_sum fun i _ => ?_)
  have hi : (Pi.single i (u i) : Vec n) = u i • (Pi.single i 1 : Vec n) := by
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [hi, hf.hom, mul_comm, ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (hf.nonneg _)

theorem continuous (hf : SupportNorm f) : Continuous f := by
  let C : NNReal := ⟨∑ i : Fin n, f (Pi.single i 1), Finset.sum_nonneg fun i _ => hf.nonneg _⟩
  have hl : LipschitzWith C f := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    rw [dist_eq_norm, dist_eq_norm]
    exact (hf.toSeminorm.norm_sub_map_le_sub u v).trans (hf.upper (u - v))
  exact hl.continuous

theorem polarFunction (hf : SupportNorm f) : PolarFunction f :=
  ⟨hf.continuous, hf.hom, hf.pos⟩

end SupportNorm

theorem isClosed_supportBody (f : Vec n → ℝ) : IsClosed (supportBody f) := by
  rw [supportBody, Set.ofPred_forall]
  exact isClosed_iInter fun u =>
    isClosed_le (continuous_const.dotProduct continuous_id) continuous_const

theorem convex_supportBody (f : Vec n → ℝ) : Convex ℝ (supportBody f) := by
  rw [supportBody, Set.ofPred_forall]
  exact convex_iInter fun u => convex_halfSpace_le ((dotProductEquiv ℝ (Fin n) u).isLinear) (f u)

theorem SupportNorm.neg_mem (hf : SupportNorm f) {x : Vec n} (hx : x ∈ supportBody f) :
    -x ∈ supportBody f := by
  intro u
  simpa only [dotProduct_neg, neg_dotProduct, hf.neg] using hx (-u)

/-- The tests in the coordinate directions bound the entire intersection. -/
theorem SupportNorm.compact (hf : SupportNorm f) : IsCompact (supportBody f) := by
  let b : Vec n := fun i => f (Pi.single i 1)
  have hub (x : Vec n) (hx : x ∈ supportBody f) : x ≤ b := by
    intro i
    simpa only [single_dotProduct, one_mul] using hx (Pi.single i 1)
  refine (isCompact_Icc (a := -b) (b := b)).of_isClosed_subset (isClosed_supportBody f) ?_
  exact fun x hx => ⟨neg_le.mp (hub _ (hf.neg_mem hx)), hub x hx⟩

/-- The lower bound on the sphere puts an open ℓ¹-ball in the intersection. -/
theorem SupportNorm.full (hf : SupportNorm f) : (0 : Vec n) ∈ interior (supportBody f) := by
  obtain ⟨c, hc, hl⟩ := hf.polarFunction.lower
  have ho : IsOpen {x : Vec n | ∑ i, |x i| < c} :=
    isOpen_lt (continuous_finsetSum _ fun i _ => (continuous_apply i).abs) continuous_const
  have h0 : (0 : Vec n) ∈ {x : Vec n | ∑ i, |x i| < c} := by simpa using hc
  refine mem_interior_iff_mem_nhds.mpr (mem_of_superset (ho.mem_nhds h0) ?_)
  intro x hx u
  calc
    dotProduct u x ≤ ∑ i, |x i| * ‖u‖ := by
      apply Finset.sum_le_sum
      intro i _
      refine (le_abs_self (u i * x i)).trans ?_
      rw [abs_mul, mul_comm, ← Real.norm_eq_abs (u i)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (abs_nonneg _)
    _ = (∑ i, |x i|) * ‖u‖ := (Finset.sum_mul ..).symm
    _ ≤ c * ‖u‖ := mul_le_mul_of_nonneg_right (le_of_lt hx) (norm_nonneg _)
    _ ≤ f u := hl u

theorem SupportNorm.body (hf : SupportNorm f) : Body (supportBody f) where
  compact := hf.compact
  convex := convex_supportBody f
  symm x := ⟨hf.neg_mem, fun hx => by simpa using hf.neg_mem hx⟩
  full := hf.full

/-- Extend the functional taking `a • u` to `a * f u` by Hahn–Banach, then
represent the extension by a dot product. -/
theorem SupportNorm.support (hf : SupportNorm f) (u : Vec n) :
    ∃ x ∈ supportBody f, dotProduct u x = f u := by
  rcases eq_or_ne u 0 with rfl | hu
  · exact ⟨0, interior_subset hf.full, by simp [hf.zero]⟩
  let S := Submodule.span ℝ ({u} : Set (Vec n))
  let l : Module.Dual ℝ S := f u • (LinearEquiv.coord ℝ (Vec n) u hu).toLinearMap
  have hdom (v : S) : l v ≤ hf.toSeminorm v := by
    let a := LinearEquiv.coord ℝ (Vec n) u hu v
    have hv : a • u = (v : Vec n) := LinearEquiv.coord_apply_smul ℝ (Vec n) u hu v
    calc
      l v = f u * a := rfl
      _ ≤ f u * |a| := mul_le_mul_of_nonneg_left (le_abs_self _) (hf.nonneg _)
      _ = f (v : Vec n) := by rw [mul_comm, ← hf.hom, hv]
  obtain ⟨g, hg, hle⟩ := Module.Dual.exists_extension_of_le_seminorm_real S l hdom
  have hgu : g u = f u := by
    let v : S := ⟨u, Submodule.mem_span_singleton_self u⟩
    refine (hg v).trans ?_
    change f u * LinearEquiv.coord ℝ (Vec n) u hu ⟨u, _⟩ = f u
    rw [LinearEquiv.coord_self, mul_one]
  obtain ⟨x, rfl⟩ := (dotProductEquiv ℝ (Fin n)).surjective g
  refine ⟨x, fun v => ?_, ?_⟩
  · rw [dotProduct_comm]
    exact (le_abs_self _).trans (hle v)
  · rw [dotProduct_comm]
    exact hgu

theorem SupportNorm.polar (hf : SupportNorm f) : polarAt (supportBody f) 0 = P f := by
  ext u
  constructor
  · intro hu
    obtain ⟨x, hx, he⟩ := hf.support u
    change f u ≤ 1
    simpa only [sub_zero, he] using hu x hx
  · intro hu x hx
    rw [sub_zero]
    exact (hx u).trans hu

/-- A closed convex set attaining all the prescribed supporting bounds is
the entire intersection. This also applies to projections of lifted bodies. -/
theorem supportBody_eq_of_attains (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hsub : K ⊆ supportBody f) (hatt : ∀ u, ∃ x ∈ K, dotProduct u x = f u) :
    supportBody f = K := by
  refine Subset.antisymm (fun x hx => ?_) hsub
  by_contra h
  obtain ⟨g, c, hlt, hgt⟩ := geometric_hahn_banach_closed_point hcv hcl h
  obtain ⟨u, hu⟩ := (dotProductEquiv ℝ (Fin n)).surjective g.toLinearMap
  have he (y : Vec n) : dotProduct u y = g y := DFunLike.congr_fun hu y
  obtain ⟨y, hy, hfy⟩ := hatt u
  have hle := hx u
  rw [← hfy, he, he] at hle
  exact (not_lt_of_ge hle) ((hlt y hy).trans hgt)

/-- A linear image has the support function obtained by pulling directions back
along its transpose. Naming the pullback explicitly allows coordinate formulas
for projections without computing their matrices. -/
theorem SupportNorm.image_eq (hf : SupportNorm f) {m : ℕ}
    (A : Vec n →ₗ[ℝ] Vec m) (B : Vec m → Vec n)
    (hAB : ∀ u x, dotProduct u (A x) = dotProduct (B u) x) :
    A '' supportBody f = supportBody (fun u => f (B u)) := by
  symm
  refine supportBody_eq_of_attains
    (hf.compact.image A.continuous_of_finiteDimensional).isClosed
    ((convex_supportBody f).linear_image A) ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩ u
    rw [hAB]
    exact hx (B u)
  · intro u
    obtain ⟨x, hx, he⟩ := hf.support (B u)
    exact ⟨A x, mem_image_of_mem A hx, (hAB u x).trans he⟩

/-- A linear form vanishing near the origin vanishes identically. -/
theorem eq_zero_of_dotProduct_eq_zero_nhds {u : Vec n}
    (h : ∀ᶠ x in 𝓝 (0 : Vec n), dotProduct u x = 0) : u = 0 := by
  have ht : Tendsto (fun t : ℝ => t • u) (𝓝[≠] 0) (𝓝 (0 : Vec n)) := by
    have hc : Continuous (fun t : ℝ => t • u) := continuous_id.smul continuous_const
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  obtain ⟨t, he, ht0⟩ := ((ht.eventually h).and self_mem_nhdsWithin).exists
  rw [dotProduct_smul, smul_eq_mul] at he
  exact dotProduct_self_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ht0)

theorem supp_supportNorm (h : Admissible E) (hK : Body K) : SupportNorm (supp E K) := by
  have hc (u : Vec n) : Continuous (fun x => dotProduct u x) :=
    continuous_const.dotProduct continuous_id
  constructor
  · intro a u
    simp only [supp, smul_dotProduct]
    exact h.hom hK _ (hc u) a
  · intro u v
    simp only [supp, add_dotProduct]
    exact h.triangle hK _ _ (hc u) (hc v)
  · intro u hu
    refine (h.nonneg hK _ (hc u)).lt_of_ne fun he => hu ?_
    have hz := (h.sep hK _ (hc u)).mp he.symm
    exact eq_zero_of_dotProduct_eq_zero_nhds
      (eventually_of_mem (mem_interior_iff_mem_nhds.mp hK.full) hz)

theorem supp_polarFunction (h : Admissible E) (hK : Body K) : PolarFunction (supp E K) :=
  (supp_supportNorm h hK).polarFunction

theorem centroid_body (h : Admissible E) (hK : Body K) : Body (centroid E K) :=
  (supp_supportNorm h hK).body

theorem centroid_support (h : Admissible E) (hK : Body K) (u : Vec n) :
    ∃ x ∈ centroid E K, dotProduct u x = supp E K u :=
  (supp_supportNorm h hK).support u

theorem polar_centroid (h : Admissible E) (hK : Body K) :
    polarAt (centroid E K) 0 = P (supp E K) :=
  (supp_supportNorm h hK).polar

private theorem dotProduct_linear_transpose (A : Vec n ≃ₗ[ℝ] Vec n) (u x : Vec n) :
    dotProduct ((LinearMap.toMatrix' A.toLinearMap).transpose.mulVec u) x =
      dotProduct u (A x) := by
  rw [dotProduct_comm, Matrix.dotProduct_transpose_mulVec, LinearMap.toMatrix'_mulVec]
  rfl

/-- Under a linear change of variables, the direction transforms by the transpose. -/
theorem supp_linear (A : Vec n ≃ₗ[ℝ] Vec n) (u : Vec n) :
    supp E (A '' K) u = supp E K ((LinearMap.toMatrix' A.toLinearMap).transpose.mulVec u) := by
  have hm : Measurable (fun x => |dotProduct u x|) :=
    (continuous_const.dotProduct continuous_id).abs.measurable
  unfold supp evalNorm
  rw [← (uniform_linear A K).map_eq, Measure.map_map hm (uniform_linear A K).measurable]
  simp only [Function.comp_def, dotProduct_linear_transpose]

private theorem centroid_image_subset (A : Vec n ≃ₗ[ℝ] Vec n) :
    A '' centroid E K ⊆ centroid E (A '' K) := by
  rintro _ ⟨x, hx, rfl⟩ u
  change dotProduct u (A x) ≤ supp E (A '' K) u
  rw [supp_linear, ← dotProduct_linear_transpose]
  exact hx _

/-- Equivariance of centroid bodies under invertible linear maps. -/
theorem centroid_linear (A : Vec n ≃ₗ[ℝ] Vec n) :
    centroid E (A '' K) = A '' centroid E K := by
  refine Subset.antisymm (fun y hy => ?_) (centroid_image_subset A)
  refine ⟨A.symm y, ?_, A.apply_symm_apply y⟩
  have h := centroid_image_subset (E := E) (K := A '' K) A.symm (mem_image_of_mem _ hy)
  simpa only [image_image, Function.comp_def, A.symm_apply_apply, image_id'] using h

end Zonotope
