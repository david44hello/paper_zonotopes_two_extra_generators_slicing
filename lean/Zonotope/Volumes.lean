-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

/-!
# Direct volumes in Sections 5 and 6

* `convexOn_volume_linear_image` treats arbitrary rank-one motions.
* `convexOn_volume_centroid_image` specializes the product-coordinate argument
  to the moving projection of a body of height and speed pairs.
* `Volumes.volume_chord` gives the equality condition on almost every fiber.
  The strictness results use either this condition or global supporting forms.

The projection to the horizontal space is independent of time. We integrate
section lengths directly, so a null projection requires no special case.
-/

namespace Volumes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {C : Set E}

/-! ## Widths of linear images in the line -/

/-- On a nonempty compact convex set the length of a linear image in the line
is attained as a difference of values. -/
theorem exists_width (hC : IsCompact C) (hcv : Convex ℝ C) (hne : C.Nonempty)
    (f : E →ₗ[ℝ] ℝ) :
    ∃ u ∈ C, ∃ l ∈ C, volume.real (f '' C) = f u - f l := by
  have hf := f.continuous_of_finiteDimensional.continuousOn (s := C)
  obtain ⟨u, hu, hmax⟩ := hC.exists_isMaxOn hne hf
  obtain ⟨l, hl, hmin⟩ := hC.exists_isMinOn hne hf
  refine ⟨u, hu, l, hl, ?_⟩
  have he : f '' C = Icc (f l) (f u) := by
    refine Subset.antisymm ?_ ((hcv.linear_image f).ordConnected.out
      (mem_image_of_mem f hl) (mem_image_of_mem f hu))
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hmin hx, hmax hx⟩
  rw [he, Real.volume_real_Icc_of_le (hmax hl)]

theorem sub_le_width (hC : IsCompact C) (hcv : Convex ℝ C)
    (f : E →ₗ[ℝ] ℝ) {u l : E} (hu : u ∈ C) (hl : l ∈ C) :
    f u - f l ≤ volume.real (f '' C) := by
  have hsub : Icc (f l) (f u) ⊆ f '' C :=
    (hcv.linear_image f).ordConnected.out (mem_image_of_mem f hl) (mem_image_of_mem f hu)
  have h := measureReal_mono (μ := volume) hsub
    (hC.image f.continuous_of_finiteDimensional).measure_ne_top
  rw [Real.volume_real_Icc] at h
  exact (le_max_left _ _).trans h

theorem isMaxOn_of_sub_eq_width (hC : IsCompact C) (hcv : Convex ℝ C)
    (f : E →ₗ[ℝ] ℝ) {u l : E} (hl : l ∈ C)
    (he : f u - f l = volume.real (f '' C)) : IsMaxOn f C u := by
  refine isMaxOn_iff.mpr fun x hx => ?_
  exact (sub_le_sub_iff_right (f l)).mp ((sub_le_width hC hcv f hx hl).trans_eq he.symm)

/-- The length of the image in the line under a moving linear functional. -/
def width (C : Set E) (w b : E →ₗ[ℝ] ℝ) (t : ℝ) : ℝ :=
  volume.real ((w + t • b) '' C)

/-- A pair attaining the width at the intermediate time gives lower bounds
at both endpoints. Equality with positive weights forces its upper point
to maximize both endpoint heights. -/
theorem width_chord (hC : IsCompact C) (hcv : Convex ℝ C)
    (w b : E →ₗ[ℝ] ℝ) (s t : ℝ) {a c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c = 1) :
    width C w b (a * s + c * t) ≤ a * width C w b s + c * width C w b t ∧
    (C.Nonempty → 0 < a → 0 < c →
      width C w b (a * s + c * t) = a * width C w b s + c * width C w b t →
      ∃ u ∈ C, IsMaxOn (w + s • b) C u ∧ IsMaxOn (w + t • b) C u) := by
  rcases C.eq_empty_or_nonempty with h | hne
  · simp [h, width]
  obtain ⟨u, hu, l, hl, he⟩ := exists_width hC hcv hne (w + (a * s + c * t) • b)
  let g := fun r : ℝ => (w + r • b) u - (w + r • b) l
  have hg (r : ℝ) : g r ≤ width C w b r := sub_le_width hC hcv _ hu hl
  have hmid : width C w b (a * s + c * t) = a * g s + c * g t := by
    rw [width, he]
    simp only [g, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linear_combination (w l - w u) * hac
  rw [hmid]
  have hs := mul_le_mul_of_nonneg_left (hg s) ha
  have ht := mul_le_mul_of_nonneg_left (hg t) hc
  refine ⟨add_le_add hs ht, fun _ ha' hc' heq => ⟨u, hu, ?_, ?_⟩⟩
  · apply isMaxOn_of_sub_eq_width hC hcv _ hl
    exact (hg s).eq_or_lt.resolve_right fun h =>
      (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h ha') ht).ne heq
  · apply isMaxOn_of_sub_eq_width hC hcv _ hl
    exact (hg t).eq_or_lt.resolve_right fun h =>
      (add_lt_add_of_le_of_lt hs (mul_lt_mul_of_pos_left h hc')).ne heq

theorem convexOn_width (hC : IsCompact C) (hcv : Convex ℝ C) (w b : E →ₗ[ℝ] ℝ) :
    ConvexOn ℝ univ (width C w b) :=
  ⟨convex_univ, fun s _ t _ _ _ ha hc hac => (width_chord hC hcv w b s t ha hc hac).1⟩

variable {n : ℕ}

/-! ## Integration of sections over a fixed horizontal space -/

/-- Fubini for real volume, including integrability of the section lengths. -/
theorem volume_sections {K : Set (Vec n × ℝ)} (hK : IsCompact K) :
    Integrable (fun y : Vec n => volume.real (Prod.mk y ⁻¹' K)) ∧
    volume.real K = ∫ y : Vec n, volume.real (Prod.mk y ⁻¹' K) := by
  have hi : Integrable (K.indicator (1 : Vec n × ℝ → ℝ)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, integrable_indicator_iff hK.measurableSet]
    exact integrableOn_const hK.measure_ne_top
  have hsec (y : Vec n) :
      volume.real (Prod.mk y ⁻¹' K) = ∫ z : ℝ, K.indicator (1 : Vec n × ℝ → ℝ) (y, z) := by
    rw [← integral_indicator_one (hK.measurableSet.preimage measurable_prodMk_left)]
    exact integral_congr_ae (Eventually.of_forall fun z =>
      indicator_comp_right (g := (1 : Vec n × ℝ → ℝ)) (Prod.mk y) (x := z))
  simp_rw [hsec]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [← integral_indicator_one hK.measurableSet, Measure.volume_eq_prod]
  exact integral_prod _ hi

/-- The coefficient fiber above a fixed horizontal point. -/
def fiber (C : Set E) (Y : E →ₗ[ℝ] Vec n) (y : Vec n) : Set E :=
  C ∩ Y ⁻¹' {y}

theorem compact_fiber (hC : IsCompact C) (Y : E →ₗ[ℝ] Vec n) (y : Vec n) :
    IsCompact (fiber C Y y) :=
  hC.inter_right (isClosed_singleton.preimage Y.continuous_of_finiteDimensional)

omit [FiniteDimensional ℝ E] in
theorem convex_fiber (hcv : Convex ℝ C) (Y : E →ₗ[ℝ] Vec n) (y : Vec n) :
    Convex ℝ (fiber C Y y) :=
  hcv.inter ((convex_singleton y).linear_preimage Y)

omit [FiniteDimensional ℝ E] in
theorem section_image (C : Set E) (Y : E →ₗ[ℝ] Vec n) (f : E →ₗ[ℝ] ℝ) (y : Vec n) :
    Prod.mk y ⁻¹' (Y.prod f '' C) = f '' fiber C Y y := by
  ext z
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨x, ⟨hx, congrArg Prod.fst h⟩, congrArg Prod.snd h⟩
  · rintro ⟨x, ⟨hx, hy⟩, rfl⟩
    exact ⟨x, hx, Prod.ext hy rfl⟩

theorem volume_eq_integral_width (hC : IsCompact C) (Y : E →ₗ[ℝ] Vec n)
    (w b : E →ₗ[ℝ] ℝ) (t : ℝ) :
    Integrable (fun y => width (fiber C Y y) w b t) ∧
    volume.real ((fun x => (Y x, w x + t * b x)) '' C) =
      ∫ y, width (fiber C Y y) w b t := by
  have h := volume_sections (hC.image (Y.prod (w + t • b)).continuous_of_finiteDimensional)
  simp_rw [section_image] at h
  exact h

/-- The chord inequality for product coordinates. For positive weights,
equality forces a common upper maximizer on almost every nonempty fiber. -/
theorem volume_chord (hC : IsCompact C) (hcv : Convex ℝ C)
    (Y : E →ₗ[ℝ] Vec n) (w b : E →ₗ[ℝ] ℝ) (s t : ℝ)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c = 1) :
    let V := fun r : ℝ => volume.real ((fun x => (Y x, w x + r * b x)) '' C)
    V (a * s + c * t) ≤ a * V s + c * V t ∧
    (0 < a → 0 < c → V (a * s + c * t) = a * V s + c * V t →
      ∀ᵐ y ∂volume, y ∈ Y '' C →
        ∃ u ∈ fiber C Y y, IsMaxOn (w + s • b) (fiber C Y y) u ∧
          IsMaxOn (w + t • b) (fiber C Y y) u) := by
  let f := fun r y => width (fiber C Y y) w b r
  have hsec := volume_eq_integral_width hC Y w b
  have hi (r : ℝ) : Integrable (f r) := (hsec r).1
  have hs := (hi s).const_mul a
  have ht := (hi t).const_mul c
  have hpoint (y : Vec n) :=
    width_chord (compact_fiber hC Y y) (convex_fiber hcv Y y) w b s t ha hc hac
  have hle : f (a * s + c * t) ≤ᵐ[volume] (fun y => a * f s y + c * f t y) :=
    Eventually.of_forall fun y => (hpoint y).1
  dsimp only
  rw [(hsec _).2, (hsec s).2, (hsec t).2,
    ← integral_const_mul, ← integral_const_mul, ← integral_add hs ht]
  refine ⟨integral_mono_ae (hi _) (hs.add ht) hle, fun ha' hc' he => ?_⟩
  have heq := (integral_eq_iff_of_ae_le (hi _) (hs.add ht) hle).mp he
  filter_upwards [heq] with y hy
  rintro ⟨x, hx, hxy⟩
  exact (hpoint y).2 ⟨x, hx, hxy⟩ ha' hc' hy

/-- Direct volume convexity in fixed horizontal coordinates. -/
theorem convexOn_volume_prod (hC : IsCompact C) (hcv : Convex ℝ C)
    (Y : E →ₗ[ℝ] Vec n) (w b : E →ₗ[ℝ] ℝ) :
    ConvexOn ℝ univ (fun t : ℝ => volume.real ((fun x => (Y x, w x + t * b x)) '' C)) :=
  ⟨convex_univ, fun s _ t _ _ _ ha hc hac => (volume_chord hC hcv Y w b s t ha hc hac).1⟩

/-- A positive-measure set of fibers without a common upper maximizer for
each pair of distinct times suffices for strict volume convexity. -/
theorem strictConvexOn_volume_prod (hC : IsCompact C) (hcv : Convex ℝ C)
    (Y : E →ₗ[ℝ] Vec n) (w b : E →ₗ[ℝ] ℝ)
    (hsep : ∀ s t : ℝ, s ≠ t →
      0 < volume {y ∈ Y '' C | ¬ ∃ u ∈ fiber C Y y,
        IsMaxOn (w + s • b) (fiber C Y y) u ∧ IsMaxOn (w + t • b) (fiber C Y y) u}) :
    StrictConvexOn ℝ univ (fun t : ℝ => volume.real ((fun x => (Y x, w x + t * b x)) '' C)) := by
  refine ⟨convex_univ, ?_⟩
  intro s _ t _ hst a c ha hc hac
  have h := volume_chord hC hcv Y w b s t ha.le hc.le hac
  refine lt_of_le_of_ne h.1 fun he => (hsep s t hst).ne' ?_
  refine measure_mono_null ?_ (ae_iff.mp (h.2 ha hc he))
  intro y hy hh
  exact hy.2 (hh hy.1)

/-- Interior-point version of the strictness criterion in Section 6. -/
theorem strictConvexOn_volume_prod_of_interior (hC : IsCompact C) (hcv : Convex ℝ C)
    (Y : E →ₗ[ℝ] Vec n) (w b : E →ₗ[ℝ] ℝ) (hint : (interior (Y '' C)).Nonempty)
    (hsep : ∀ y ∈ interior (Y '' C), ∀ s t : ℝ, s ≠ t →
      ¬ ∃ u ∈ fiber C Y y, IsMaxOn (fun x => w x + s * b x) (fiber C Y y) u ∧
        IsMaxOn (fun x => w x + t * b x) (fiber C Y y) u) :
    StrictConvexOn ℝ univ (fun t : ℝ => volume.real ((fun x => (Y x, w x + t * b x)) '' C)) := by
  refine strictConvexOn_volume_prod hC hcv Y w b fun s t hst => ?_
  exact lt_of_lt_of_le (isOpen_interior.measure_pos volume hint)
    (measure_mono fun y hy => ⟨interior_subset hy, hsep y hy s t hst⟩)

/-! ## From fiber maxima to global supporting forms -/

/-- Support the upper height at an interior horizontal point. The hypograph
contains a point directly below in its interior. Consequently the separating
functional has a strictly positive vertical coefficient and can be normalized. -/
theorem exists_support_of_isMaxOn_fiber (hC : IsCompact C) (hcv : Convex ℝ C)
    (Y : E →ₗ[ℝ] Vec n) (f : E →ₗ[ℝ] ℝ) {u : E} (hu : u ∈ C)
    (hy : Y u ∈ interior (Y '' C)) (hmax : IsMaxOn f (fiber C Y (Y u)) u) :
    ∃ p : Vec n →ₗ[ℝ] ℝ, IsMaxOn (fun x => p (Y x) + f x) C u := by
  let H := {z : Vec n × ℝ | ∃ x ∈ C, Y x = z.1 ∧ z.2 ≤ f x}
  have hH : Convex ℝ H := by
    rintro z ⟨x, hx, hYx, hz⟩ z' ⟨x', hx', hYx', hz'⟩ a c ha hc hac
    refine ⟨a • x + c • x', hcv hx hx' ha hc hac, ?_, ?_⟩
    · rw [map_add, map_smul, map_smul, hYx, hYx']
      rfl
    · rw [map_add, map_smul, map_smul]
      exact add_le_add (mul_le_mul_of_nonneg_left hz ha) (mul_le_mul_of_nonneg_left hz' hc)
  have htop : (Y u, f u) ∉ interior H := by
    have hsub : Prod.mk (Y u) ⁻¹' H ⊆ Iic (f u) := by
      rintro r ⟨x, hx, he, hr⟩
      exact hr.trans (hmax ⟨hx, he⟩)
    intro hi
    have hcont : Continuous (Prod.mk (Y u) : ℝ → Vec n × ℝ) :=
      continuous_const.prodMk continuous_id
    have h : f u ∈ interior (Iic (f u)) :=
      interior_mono hsub (preimage_interior_subset_interior_preimage hcont hi)
    simp at h
  obtain ⟨l, _, hl⟩ := hC.exists_isMinOn ⟨u, hu⟩ f.continuous_of_finiteDimensional.continuousOn
  have hbelow : (Y u, f l - 1) ∈ interior H := by
    have hsub : interior (Y '' C) ×ˢ Iio (f l) ⊆ H := by
      intro z hz
      obtain ⟨x, hx, hx'⟩ := interior_subset hz.1
      exact ⟨x, hx, hx', (le_of_lt hz.2).trans (hl hx)⟩
    exact interior_maximal hsub (isOpen_interior.prod isOpen_Iio)
      ⟨hy, sub_lt_self _ zero_lt_one⟩
  obtain ⟨L, hL, hbound⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point hH htop ⟨_, hbelow⟩
  have hlt : L (Y u, f l - 1) < L (Y u, f u) := by
    have hsub : L '' H ⊆ Iic (L (Y u, f u)) := image_subset_iff.mpr hbound
    have hi := interior_mono hsub ((L.isOpenMap_of_ne_zero hL).image_interior_subset H
      (mem_image_of_mem L hbelow))
    rwa [interior_Iic, mem_Iio] at hi
  let p := L.toLinearMap.comp (LinearMap.inl ℝ (Vec n) ℝ)
  let a := L (0, 1)
  have hdec (y : Vec n) (r : ℝ) : L (y, r) = p y + a * r := by
    calc
      L (y, r) = L ((y, 0) + r • ((0, 1) : Vec n × ℝ)) := by simp
      _ = p y + a * r := by rw [map_add, map_smul, smul_eq_mul, mul_comm r]; rfl
  have ha : 0 < a := by
    rw [hdec, hdec, add_lt_add_iff_left] at hlt
    by_contra! h
    exact hlt.not_ge (mul_le_mul_of_nonpos_left
      ((sub_le_self _ zero_le_one).trans (hl hu)) h)
  refine ⟨a⁻¹ • p, isMaxOn_iff.mpr fun x hx => ?_⟩
  have hb := hbound (Y x, f x) ⟨x, hx, rfl, le_rfl⟩
  rw [hdec, hdec] at hb
  simpa only [mul_add, inv_mul_cancel_left₀ ha.ne', LinearMap.smul_apply, smul_eq_mul] using
    mul_le_mul_of_nonneg_left hb (inv_pos.mpr ha).le

/-- It suffices to rule out common maximizers of *global* supporting forms
with the two different height coefficients. -/
theorem strictConvexOn_volume_prod_of_support (hC : IsCompact C) (hcv : Convex ℝ C)
    (Y : E →ₗ[ℝ] Vec n) (w b : E →ₗ[ℝ] ℝ) (hint : (interior (Y '' C)).Nonempty)
    (hsep : ∀ s t : ℝ, s ≠ t → ∀ p q : Vec n →ₗ[ℝ] ℝ,
      ¬ ∃ u ∈ C, IsMaxOn (fun x => p (Y x) + (w x + s * b x)) C u ∧
        IsMaxOn (fun x => q (Y x) + (w x + t * b x)) C u) :
    StrictConvexOn ℝ univ (fun t : ℝ => volume.real ((fun x => (Y x, w x + t * b x)) '' C)) := by
  refine strictConvexOn_volume_prod_of_interior hC hcv Y w b hint ?_
  rintro y hy s t hst ⟨u, ⟨hu, hYu⟩, hs, ht⟩
  change Y u = y at hYu
  subst y
  obtain ⟨p, hp⟩ := exists_support_of_isMaxOn_fiber hC hcv Y (w + s • b) hu hy hs
  obtain ⟨q, hq⟩ := exists_support_of_isMaxOn_fiber hC hcv Y (w + t • b) hu hy ht
  exact hsep s t hst p q ⟨u, hu, hp, hq⟩

/-- If the support function is represented by a strictly convex norm, every
pair of supporting forms at the same point lies on a common ray. -/
theorem sameRay_of_common_support
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [StrictConvexSpace ℝ F]
    (hC : IsCompact C) (hint : (interior C).Nonempty)
    (A : (E →ₗ[ℝ] ℝ) →ₗ[ℝ] F) (hsupp : ∀ p : E →ₗ[ℝ] ℝ, sSup (p '' C) = ‖A p‖)
    {u : E} (hu : u ∈ C) {p q : E →ₗ[ℝ] ℝ} (hp : IsMaxOn p C u) (hq : IsMaxOn q C u) :
    SameRay ℝ p q := by
  have hle (r : E →ₗ[ℝ] ℝ) {x : E} (hx : x ∈ C) : r x ≤ ‖A r‖ := by
    rw [← hsupp]
    exact le_csSup (hC.image r.continuous_of_finiteDimensional).bddAbove (mem_image_of_mem r hx)
  have hinj : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).mpr fun r hr => ?_
    apply LinearMap.ker_eq_top.mp
    apply Submodule.eq_top_of_nonempty_interior'
    refine hint.mono (interior_mono ?_)
    intro x hx
    have h₁ := hle r hx
    have h₂ := hle (-r) hx
    simp only [hr, map_neg, neg_zero, norm_zero, LinearMap.neg_apply, neg_nonpos] at h₁ h₂
    exact LinearMap.mem_ker.mpr (le_antisymm h₁ h₂)
  have hval (r : E →ₗ[ℝ] ℝ) (hr : IsMaxOn r C u) : ‖A r‖ = r u := by
    rw [← hsupp]
    refine IsGreatest.csSup_eq ⟨mem_image_of_mem r hu, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hr hx
  apply hinj.sameRay_map_iff.mp
  apply sameRay_iff_norm_add.mpr
  refine le_antisymm (norm_add_le _ _) ?_
  rw [← map_add, hval p hp, hval q hq]
  exact hle (p + q) hu

/-! ## Arbitrary directions -/

/-- Split off the line spanned by the nonzero direction, using a complement
for the first coordinates. -/
theorem exists_vertical_equiv (d : Vec (n + 1)) (hd : d ≠ 0) :
    ∃ e : Vec (n + 1) ≃ₗ[ℝ] Vec n × ℝ, e d = (0, 1) := by
  obtain ⟨S, hS⟩ := (Submodule.span ℝ {d}).exists_isCompl
  have hdim : Module.finrank ℝ (Vec n) = Module.finrank ℝ S := by
    have h := Submodule.finrank_add_eq_of_isCompl hS.symm
    rw [finrank_span_singleton hd, Module.finrank_pi, Fintype.card_fin] at h
    rw [Module.finrank_pi, Fintype.card_fin]
    exact (Nat.add_right_cancel h).symm
  let f := LinearEquiv.ofFinrankEq (Vec n) S hdim
  let g := (f.prodCongr (LinearEquiv.toSpanNonzeroSingleton ℝ _ d hd)).trans
    (S.prodEquivOfIsCompl _ hS.symm)
  refine ⟨g.symm, g.symm_apply_eq.mpr ?_⟩
  simp [g]

/-- The linear change to product coordinates multiplies all volumes by a
single positive factor, independent of the set. -/
theorem volume_change_coordinates (e : Vec (n + 1) ≃ₗ[ℝ] Vec n × ℝ) :
    ∃ k : ℝ, 0 < k ∧ ∀ K : Set (Vec (n + 1)), IsCompact K →
      volume.real K = k * volume.real (e '' K) := by
  let μ := (volume : Measure (Vec (n + 1))).map e
  have : (volume : Measure (Vec n × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have : μ.IsAddHaarMeasure := e.toContinuousLinearEquiv.isAddHaarMeasure_map volume
  refine ⟨μ.addHaarScalarFactor volume, ?_, ?_⟩
  · exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume
  intro K hK
  have he : μ (e '' K) = volume K := by
    have hcont : Continuous e := e.continuous_of_finiteDimensional
    rw [show μ = volume.map e from rfl, Measure.map_apply hcont.measurable
        (hK.image hcont).measurableSet,
      Set.preimage_image_eq _ e.injective]
  rw [measureReal_def, ← he, measureReal_def]
  conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul μ volume, smul_apply]
  simp

/-- Coordinate reduction for a rank-one motion. The same horizontal map,
height, and volume factor work at every time. -/
theorem volume_rankOne_eq_prod (hC : IsCompact C) (X : E →ₗ[ℝ] Vec (n + 1))
    (b : E →ₗ[ℝ] ℝ) (d : Vec (n + 1)) (hd : d ≠ 0) :
    ∃ (Y : E →ₗ[ℝ] Vec n) (w : E →ₗ[ℝ] ℝ) (k : ℝ), 0 < k ∧ ∀ t : ℝ,
      volume.real ((fun x => X x + (t * b x) • d) '' C) =
        k * volume.real ((fun x => (Y x, w x + t * b x)) '' C) := by
  obtain ⟨e, he⟩ := exists_vertical_equiv d hd
  obtain ⟨k, hk, hvol⟩ := volume_change_coordinates e
  let F := e.toLinearMap.comp X
  let Y := (LinearMap.fst ℝ (Vec n) ℝ).comp F
  let w := (LinearMap.snd ℝ (Vec n) ℝ).comp F
  refine ⟨Y, w, k, hk, fun t => ?_⟩
  have hK : IsCompact ((fun x => X x + (t * b x) • d) '' C) :=
    hC.image (X.continuous_of_finiteDimensional.add
      ((continuous_const.mul b.continuous_of_finiteDimensional).smul continuous_const))
  rw [hvol _ hK, image_image]
  have hmap (x : E) : e (X x + (t * b x) • d) = (Y x, w x + t * b x) := by
    rw [map_add, map_smul, he, show e (X x) = (Y x, w x) from rfl]
    simp
  simp_rw [hmap]

/-- Direct volume convexity for arbitrary finite-dimensional coefficient spaces. -/
theorem convexOn_volume_rankOne (hC : IsCompact C) (hcv : Convex ℝ C)
    (X : E →ₗ[ℝ] Vec n) (b : E →ₗ[ℝ] ℝ) (d : Vec n) :
    ConvexOn ℝ univ (fun t : ℝ => volume.real ((fun x => X x + (t * b x) • d) '' C)) := by
  by_cases hd : d = 0
  · subst d
    simp only [smul_zero, add_zero]
    exact convexOn_const _ convex_univ
  cases n with
  | zero => exact (hd (Subsingleton.elim _ _)).elim
  | succ n =>
    obtain ⟨Y, w, k, hk, hvol⟩ := volume_rankOne_eq_prod hC X b d hd
    simp_rw [hvol]
    exact (convexOn_volume_prod hC hcv Y w b).smul hk.le

end Volumes

/-! ## Applications to the two moving images -/

/-- The direct volume step in Theorem 5.1. No rank, interior or nonemptiness
assumption is needed on the coefficient set or the moving images. -/
theorem convexOn_volume_linear_image {n m : ℕ} (C : Set (Vec m)) (hC : IsCompact C)
    (hcv : Convex ℝ C) (X : Vec m →ₗ[ℝ] Vec n) (b : Vec m →ₗ[ℝ] ℝ) (d : Vec n) :
    ConvexOn ℝ univ (fun t : ℝ =>
      volume.real ((fun c => X c + (t * b c) • d) '' C)) :=
  Volumes.convexOn_volume_rankOne hC hcv X b d

/-- The image used for direct centroid volumes in Theorem 6.1, in coordinates
consisting of a horizontal vector, an initial height and a speed. -/
theorem convexOn_volume_centroid_image {n : ℕ} (D : Set (Vec n × ℝ × ℝ))
    (hD : IsCompact D) (hcv : Convex ℝ D) :
    ConvexOn ℝ univ (fun t : ℝ =>
      volume.real ((fun x : Vec n × ℝ × ℝ => (x.1, x.2.1 + t * x.2.2)) '' D)) :=
  Volumes.convexOn_volume_prod hD hcv (LinearMap.fst ℝ (Vec n) (ℝ × ℝ))
    ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ (Vec n) (ℝ × ℝ)))
    ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ (Vec n) (ℝ × ℝ)))

/-- Strictness for the centroid image if the supporting forms with last
coordinates `(1,s)` and `(1,t)` have no common maximizer for distinct times. -/
theorem strictConvexOn_volume_centroid_image {n : ℕ} (D : Set (Vec n × ℝ × ℝ))
    (hD : IsCompact D) (hcv : Convex ℝ D) (hint : (interior D).Nonempty)
    (hsep : ∀ s t : ℝ, s ≠ t → ∀ p q : Vec n →ₗ[ℝ] ℝ,
      ¬ ∃ u ∈ D, IsMaxOn (fun x => p x.1 + (x.2.1 + s * x.2.2)) D u ∧
        IsMaxOn (fun x => q x.1 + (x.2.1 + t * x.2.2)) D u) :
    StrictConvexOn ℝ univ (fun t : ℝ =>
      volume.real ((fun x : Vec n × ℝ × ℝ => (x.1, x.2.1 + t * x.2.2)) '' D)) :=
  Volumes.strictConvexOn_volume_prod_of_support hD hcv (LinearMap.fst ℝ (Vec n) (ℝ × ℝ))
    ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ (Vec n) (ℝ × ℝ)))
    ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ (Vec n) (ℝ × ℝ)))
    ((hint.image Prod.fst).mono (isOpenMap_fst.image_interior_subset D)) hsep

/-- The strict direct volume step of Theorem 6.1 for a support function
represented by a strictly convex norm. Full dimensionality of D already
forces the representing linear map to be injective. -/
theorem strictConvexOn_volume_centroid_image_of_norm {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [StrictConvexSpace ℝ F]
    (D : Set (Vec n × ℝ × ℝ)) (hD : IsCompact D) (hcv : Convex ℝ D)
    (hint : (interior D).Nonempty)
    (A : ((Vec n × ℝ × ℝ) →ₗ[ℝ] ℝ) →ₗ[ℝ] F)
    (hsupp : ∀ p : (Vec n × ℝ × ℝ) →ₗ[ℝ] ℝ, sSup (p '' D) = ‖A p‖) :
    StrictConvexOn ℝ univ (fun t : ℝ =>
      volume.real ((fun x : Vec n × ℝ × ℝ => (x.1, x.2.1 + t * x.2.2)) '' D)) := by
  refine strictConvexOn_volume_centroid_image D hD hcv hint ?_
  rintro s t hst p q ⟨u, hu, hp, hq⟩
  let form (p : Vec n →ₗ[ℝ] ℝ) (s : ℝ) : (Vec n × ℝ × ℝ) →ₗ[ℝ] ℝ :=
    p.comp (LinearMap.fst ℝ _ _) +
      (LinearMap.fst ℝ ℝ ℝ + s • LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ _ _)
  have h1 (p : Vec n →ₗ[ℝ] ℝ) (s : ℝ) : form p s (0, 1, 0) = 1 := by simp [form]
  have h2 (p : Vec n →ₗ[ℝ] ℝ) (s : ℝ) : form p s (0, 0, 1) = s := by simp [form]
  have hne (p : Vec n →ₗ[ℝ] ℝ) (s : ℝ) : form p s ≠ 0 := by
    intro h
    have := h1 p s
    simp [h] at this
  have hray := Volumes.sameRay_of_common_support hD hint A hsupp hu
    (p := form p s) (q := form q t) hp hq
  obtain ⟨a, c, ha, _, he⟩ := hray.exists_pos (hne p s) (hne q t)
  have hac := LinearMap.congr_fun he (0, 1, 0)
  simp only [LinearMap.smul_apply, h1, smul_eq_mul, mul_one] at hac
  have heq := LinearMap.congr_fun he (0, 0, 1)
  simp only [LinearMap.smul_apply, h2, smul_eq_mul, ← hac] at heq
  exact hst (mul_left_cancel₀ ha.ne' heq)

end Zonotope
