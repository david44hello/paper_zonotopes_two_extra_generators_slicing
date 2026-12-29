-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace Zonotope

variable {n : ℕ} {K : Set (Vec n)} {d : Vec n} {β : Vec n → ℝ}

/-- A line-invariant speed gives an additive action by shears. -/
theorem shear_shear_of_inv (hinv : ∀ x (s : ℝ), β (x + s • d) = β x)
    (s t : ℝ) (x : Vec n) :
    shear d β s (shear d β t x) = shear d β (t + s) x := by
  simp only [shear, hinv, add_mul, add_smul, add_assoc]

theorem shear_zero_param (d : Vec n) (β : Vec n → ℝ) (x : Vec n) :
    shear d β 0 x = x := by
  simp [shear]

theorem continuous_shear (hβ : Continuous β) (d : Vec n) (t : ℝ) :
    Continuous (shear d β t) :=
  continuous_id.add ((continuous_const.mul hβ).smul continuous_const)

/-- The inverse of a slide uses the opposite parameter. -/
def Speed.shearHomeomorph (h : Speed K d β) (t : ℝ) : Vec n ≃ₜ Vec n where
  toFun := shear d β t
  invFun := shear d β (-t)
  left_inv x := by rw [shear_shear_of_inv h.inv, add_neg_cancel, shear_zero_param]
  right_inv x := by rw [shear_shear_of_inv h.inv, neg_add_cancel, shear_zero_param]
  continuous_toFun := continuous_shear h.cont d t
  continuous_invFun := continuous_shear h.cont d (-t)

@[simp] theorem Speed.shearHomeomorph_apply (h : Speed K d β) (t : ℝ) (x : Vec n) :
    h.shearHomeomorph t x = shear d β t x := rfl

@[simp] theorem Speed.shearHomeomorph_symm_apply (h : Speed K d β) (t : ℝ) (x : Vec n) :
    (h.shearHomeomorph t).symm x = shear d β (-t) x := rfl

theorem Speed.measurableEmbedding_shear (h : Speed K d β) (t : ℝ) :
    MeasurableEmbedding (shear d β t) :=
  (h.shearHomeomorph t).measurableEmbedding

section Product

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Translation of the second coordinate by a measurable function of the first. -/
theorem measurePreserving_add_snd [Add Y] [MeasurableAdd₂ Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] [ν.IsAddRightInvariant]
    {g : X → Y} (hg : Measurable g) :
    MeasurePreserving (fun p : X × Y => (p.1, p.2 + g p.1)) (μ.prod ν) (μ.prod ν) :=
  (MeasurePreserving.id μ).skew_product (g := fun x y => y + g x)
    (measurable_snd.add (hg.comp measurable_fst))
    (Eventually.of_forall fun x => (measurePreserving_add_right ν (g x)).map_eq)

/-- Translation of the first coordinate by a measurable function of the second. -/
theorem measurePreserving_add_fst [Add X] [MeasurableAdd₂ X]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] [μ.IsAddRightInvariant]
    {g : Y → X} (hg : Measurable g) :
    MeasurePreserving (fun p : X × Y => (p.1 + g p.2, p.2)) (μ.prod ν) (μ.prod ν) :=
  Measure.measurePreserving_swap.comp
    ((measurePreserving_add_snd ν μ hg).comp Measure.measurePreserving_swap)

/-- Recover a measure-preserving map by testing the product map on unit-height cylinders. -/
theorem measurePreserving_of_prod_id {μ : Measure X} {ν : Measure Y} {f : X → Y}
    (h : MeasurePreserving (fun p : X × ℝ => (f p.1, p.2))
      (μ.prod volume) (ν.prod volume)) : MeasurePreserving f μ ν := by
  have hf : Measurable f :=
    (h.measurable.comp (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))).fst
  refine ⟨hf, ?_⟩
  ext s hs
  rw [Measure.map_apply hf hs]
  have hc := h.measure_preimage
    (hs.prod (measurableSet_Icc (a := (0 : ℝ)) (b := 1))).nullMeasurableSet
  change μ.prod volume ((f ⁻¹' s) ×ˢ Icc (0 : ℝ) 1) = ν.prod volume (s ×ˢ Icc (0 : ℝ) 1) at hc
  simpa [Measure.prod_prod, Real.volume_Icc] using hc

end Product

/-- Fubini argument for a shear along a fixed vector. On the product with a real line,
translate first by `-r • d`, then shift `r` by `g x`, translate back using the new coordinate,
and undo the shift of `r`. Line invariance makes the net displacement exactly `g x • d`. -/
theorem measurePreserving_add_smul_of_inv {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableSMul₂ ℝ E]
    (μ : Measure E) [SFinite μ] [μ.IsAddRightInvariant] {g : E → ℝ} {d : E}
    (hg : Measurable g) (hinv : ∀ x (r : ℝ), g (x + r • d) = g x) :
    MeasurePreserving (fun x => x + g x • d) μ μ := by
  have h₁ := measurePreserving_add_fst μ volume (g := fun r : ℝ => (-r) • d)
    (measurable_id.neg.smul measurable_const)
  have h₂ := measurePreserving_add_snd μ volume hg
  have h₃ := measurePreserving_add_fst μ volume (g := fun r : ℝ => r • d)
    (measurable_id.smul measurable_const)
  have h₄ := measurePreserving_add_snd μ volume hg.neg
  apply measurePreserving_of_prod_id
  convert h₄.comp (h₃.comp (h₂.comp h₁)) using 1
  funext ⟨x, r⟩
  simp only [Function.comp_apply, Pi.neg_apply, hinv, add_assoc, ← add_smul,
    neg_add_cancel_left, add_neg_cancel, add_zero]

/-- Measurability and line invariance alone suffice for volume preservation. -/
theorem measurePreserving_shear_of_inv (hβ : Measurable β)
    (hinv : ∀ x (s : ℝ), β (x + s • d) = β x) (t : ℝ) :
    MeasurePreserving (shear d β t) (volume : Measure (Vec n)) volume :=
  measurePreserving_add_smul_of_inv volume (d := d) (g := fun x => t * β x)
    (measurable_const.mul hβ) (fun x s => by rw [hinv])

theorem Speed.measurePreserving_shear (h : Speed K d β) (t : ℝ) :
    MeasurePreserving (shear d β t) (volume : Measure (Vec n)) volume :=
  measurePreserving_shear_of_inv h.cont.measurable h.inv t

/-- A measure-preserving measurable embedding preserves outer measure of every image. -/
theorem measure_image_of_measurePreserving {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y}
    (hf : MeasurePreserving f μ ν) (he : MeasurableEmbedding f) (s : Set X) :
    ν (f '' s) = μ s := by
  rw [← hf.measure_preimage_emb he, preimage_image_eq _ he.injective]

/-- Push the normalized restriction of volume forward under a volume-preserving embedding. -/
theorem measurePreserving_uniform_image {m : ℕ} {f : Vec n → Vec m}
    (hf : MeasurePreserving f (volume : Measure (Vec n)) volume)
    (he : MeasurableEmbedding f) (s : Set (Vec n)) :
    MeasurePreserving f (uniform s) (uniform (f '' s)) := by
  refine ⟨hf.measurable, ?_⟩
  unfold uniform
  rw [Measure.map_smul _ hf.measurable.aemeasurable,
    (hf.restrict_image_emb he s).map_eq, measure_image_of_measurePreserving hf he]

theorem Speed.volume_shear_image (h : Speed K d β) (t : ℝ) (s : Set (Vec n)) :
    volume (shear d β t '' s) = volume s :=
  measure_image_of_measurePreserving (h.measurePreserving_shear t) (h.measurableEmbedding_shear t) s

theorem Speed.measurePreserving_shear_uniform (h : Speed K d β) (t : ℝ) (s : Set (Vec n)) :
    MeasurePreserving (shear d β t) (uniform s) (uniform (shear d β t '' s)) :=
  measurePreserving_uniform_image (h.measurePreserving_shear t) (h.measurableEmbedding_shear t) s

section Lipschitz

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace F]
    {f : E → F} {C : ℝ≥0}

/-- A common bound on distances from each point to sufficiently close points is global.
Propagate the bound from the left endpoint of a segment by continuous induction. -/
theorem lipschitzWith_of_eventually_dist_le
    (hloc : ∀ x, ∀ᶠ y in 𝓝 x, dist (f x) (f y) ≤ C * dist x y) :
    LipschitzWith C f := by
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.2 fun x => tendsto_iff_dist_tendsto_zero.2 ?_
    simp_rw [dist_comm _ (f x)]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (hloc x) ?_
    have h : Continuous (fun y => (C : ℝ) * dist x y) :=
      continuous_const.mul (continuous_const.dist continuous_id)
    simpa using h.tendsto x
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  let γ : ℝ → E := AffineMap.lineMap x y
  have hγ : Continuous γ := (lipschitzWith_lineMap (𝕜 := ℝ) x y).continuous
  let s := {t : ℝ | dist (f x) (f (γ t)) ≤ C * (t * dist x y)}
  have hclosed : IsClosed s :=
    isClosed_le (continuous_const.dist (hf.comp hγ))
      (continuous_const.mul (continuous_id.mul continuous_const))
  have h₀ : (0 : ℝ) ∈ s := by simp [s, γ]
  have step : ∀ t ∈ s ∩ Ico 0 1, s ∈ 𝓝[>] t := by
    rintro t ⟨ht, _⟩
    have hlocal : ∀ᶠ u in 𝓝[>] t, dist (f (γ t)) (f (γ u)) ≤ C * dist (γ t) (γ u) :=
      (hγ.continuousWithinAt (s := Ioi t) (x := t)).eventually (hloc (γ t))
    filter_upwards [hlocal, self_mem_nhdsWithin] with u hu htu
    change t < u at htu
    change dist (f x) (f (γ t)) ≤ C * (t * dist x y) at ht
    change dist (f x) (f (γ u)) ≤ C * (u * dist x y)
    calc
      _ ≤ dist (f x) (f (γ t)) + dist (f (γ t)) (f (γ u)) := dist_triangle _ _ _
      _ ≤ C * (t * dist x y) + C * dist (γ t) (γ u) := add_le_add ht hu
      _ = _ := by
        dsimp [γ]
        rw [dist_lineMap_lineMap, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr htu.le)]
        ring
  have h₁ := (hclosed.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin h₀ step
    (right_mem_Icc.mpr zero_le_one)
  simpa [s, γ] using h₁

/-- A continuous selection from finitely many maps with a common Lipschitz constant
has the same Lipschitz constant. Near `x` we can discard all pieces disagreeing at `x`. -/
theorem lipschitzWith_of_finite_selection {ι : Type*} (a : Finset ι) (g : ι → E → F)
    (hf : Continuous f) (hg : ∀ i ∈ a, LipschitzWith C (g i))
    (hsel : ∀ x, ∃ i ∈ a, f x = g i x) :
    LipschitzWith C f := by
  apply lipschitzWith_of_eventually_dist_le
  intro x
  have hmatch : ∀ᶠ y in 𝓝 x, ∀ i ∈ a, f y = g i y → f x = g i x := by
    rw [eventually_all_finset]
    intro i hi
    by_cases hx : f x = g i x
    · exact Eventually.of_forall fun _ _ => hx
    · have hne := (hf.continuousAt.ne_iff_eventually_ne (hg i hi).continuous.continuousAt).mp hx
      exact hne.mono fun _ hy he => (hy he).elim
  filter_upwards [hmatch] with y hy
  obtain ⟨i, hi, he⟩ := hsel y
  rw [hy i hi he, he]
  exact (hg i hi).dist_le_mul x y

/-- The maximum operator norm of the linear parts bounds the Lipschitz constant. -/
theorem lipschitzWith_of_finite_affine_selection [FiniteDimensional ℝ E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {b : E → G} (a : Finset ((E →ₗ[ℝ] G) × G)) (hb : Continuous b)
    (hsel : ∀ x, ∃ p ∈ a, b x = p.1 x + p.2) :
    LipschitzWith (a.sup fun p => ‖p.1.toContinuousLinearMap‖₊) b := by
  refine lipschitzWith_of_finite_selection a (fun p x => p.1 x + p.2) hb ?_ hsel
  intro p hp
  have hp' := p.1.toContinuousLinearMap.lipschitzWith.add (LipschitzWith.const p.2)
  rw [add_zero] at hp'
  exact hp'.weaken (Finset.le_sup (f := fun q : (E →ₗ[ℝ] G) × G =>
    ‖q.1.toContinuousLinearMap‖₊) hp)

end Lipschitz

theorem Speed.lipschitzWith (h : Speed K d β) : ∃ C : ℝ≥0, LipschitzWith C β := by
  obtain ⟨a, ha⟩ := h.pieces
  refine ⟨_, lipschitzWith_of_finite_affine_selection a h.cont ?_⟩
  intro x
  obtain ⟨p, hp, _, he⟩ := ha x
  exact ⟨p, hp, he⟩

/-- An explicit Lipschitz bound, the same for parameters `t` and `-t`. -/
theorem lipschitzWith_shear {C : ℝ≥0} (hβ : LipschitzWith C β) (d : Vec n) (t : ℝ) :
    LipschitzWith (1 + ‖d‖₊ * (‖t‖₊ * C)) (shear d β t) := by
  have hd := (ContinuousLinearMap.toSpanSingleton ℝ d).lipschitzWith
  rw [ContinuousLinearMap.nnNorm_toSpanSingleton] at hd
  exact LipschitzWith.id.add (hd.comp ((lipschitzWith_smul t).comp hβ))

theorem Speed.lipschitzWith_shear (h : Speed K d β) (t : ℝ) :
    ∃ C : ℝ≥0, LipschitzWith C (shear d β t) := by
  obtain ⟨C, hC⟩ := h.lipschitzWith
  exact ⟨_, Zonotope.lipschitzWith_shear hC d t⟩

/-- Both directions have the same Lipschitz bound on the whole space. -/
theorem Speed.bilipschitz_shear (h : Speed K d β) (t : ℝ) :
    ∃ C : ℝ≥0, LipschitzWith C (shear d β t) ∧ AntilipschitzWith C (shear d β t) := by
  obtain ⟨C, hC⟩ := h.lipschitzWith
  refine ⟨_, Zonotope.lipschitzWith_shear hC d t, ?_⟩
  have hinv := Zonotope.lipschitzWith_shear hC d (-t)
  rw [nnNorm_neg] at hinv
  exact hinv.to_rightInverse (h.shearHomeomorph t).symm_apply_apply

end Zonotope
