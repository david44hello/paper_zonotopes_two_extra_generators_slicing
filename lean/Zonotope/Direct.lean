-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.CentroidDefs
public import Zonotope.Shears
public import Zonotope.Volumes
public import Zonotope.Support

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

variable {n : ℕ} {E : LawNorm} {K : Set (Vec n)} {d : Vec n} {β : Vec n → ℝ} {l r : ℝ}

/-!
# Direct centroid volumes along a slide (Theorem 6.1)

The lift uses the graph of the speed in the original coordinates. Its
support bounds become the centroid bounds under the moving projection.
For strictness we first prove uniqueness of a supporting form after
normalization, then change to coordinates in which the motion is vertical.
-/

namespace Direct

/-- Split off the speed coordinate in the lifted space. -/
def split (n : ℕ) : Vec (n + 1) ≃ₗ[ℝ] Vec n × ℝ where
  toFun z := (fun i => z i.succ, z 0)
  invFun x := Fin.cons x.2 x.1
  left_inv z := by ext i; cases i using Fin.cases <;> simp
  right_inv x := by ext <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The original point with its speed adjoined. -/
def graph (β : Vec n → ℝ) (x : Vec n) : Vec (n + 1) := (split n).symm (x, β x)

theorem continuous_graph (s : Slide K d β l r) : Continuous (graph β) :=
  (split n).symm.continuous_of_finiteDimensional.comp (continuous_id.prodMk s.speed.cont)

/-- Over a neighborhood of zero the graph contains the whole horizontal
patch. One moving point then detects the remaining coefficient. -/
theorem eq_zero_of_graph (s : Slide K d β l r) {p : Vec (n + 1) →ₗ[ℝ] ℝ}
    (hp : ∀ x ∈ K, p (graph β x) = 0) : p = 0 := by
  let q := p.comp (split n).symm.toLinearMap
  let L := q.comp (LinearMap.inl ℝ (Vec n) ℝ)
  have hL : L = 0 := by
    apply LinearMap.ker_eq_top.mp
    apply Submodule.eq_top_of_nonempty_interior'
    refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [mem_interior_iff_mem_nhds.mp s.base.full, s.speed.zero] with x hx hz
    change q (x, 0) = 0
    simpa only [hz] using (show q (x, β x) = 0 from hp x hx)
  have dec (x : Vec n) (a : ℝ) : q (x, a) = a * q (0, 1) := by
    have hx : q (x, 0) = 0 := LinearMap.congr_fun hL x
    rw [show (x, a) = (x, (0 : ℝ)) + a • ((0, 1) : Vec n × ℝ) by simp,
      map_add, hx, zero_add, map_smul, smul_eq_mul]
  obtain ⟨x, hx, hm⟩ := s.speed.moves
  have hq : q (x, β x) = 0 := hp x (interior_subset hx)
  rw [dec] at hq
  have h0 := (mul_eq_zero.mp hq).resolve_left hm
  apply LinearMap.ext
  intro z
  obtain ⟨⟨y, b⟩, rfl⟩ := (split n).symm.surjective z
  change q (y, b) = 0
  rw [dec, h0, mul_zero]

/-- Positivity holds for the restriction of any nonzero form to the graph. -/
theorem graph_pos (s : Slide K d β l r) (h : Admissible E)
    {p : Vec (n + 1) →ₗ[ℝ] ℝ} (hp : p ≠ 0) :
    0 < evalNorm E K (p ∘ graph β) := by
  have hc := p.continuous_of_finiteDimensional.comp (continuous_graph s)
  exact (h.nonneg s.base _ hc).lt_of_ne fun he =>
    hp (eq_zero_of_graph s ((h.sep s.base _ hc).mp he.symm))

/-- The proposed support function of the lift, in the original coordinates. -/
def liftedNorm (E : LawNorm) (K : Set (Vec n)) (β : Vec n → ℝ) (u : Vec (n + 1)) : ℝ :=
  evalNorm E K (fun x => dotProduct u (graph β x))

theorem supportNorm (s : Slide K d β l r) (h : Admissible E) :
    SupportNorm (liftedNorm E K β) where
  hom a u := by
    simp only [liftedNorm, smul_dotProduct]
    exact h.hom s.base _ (continuous_const.dotProduct (continuous_graph s)) a
  triangle u v := by
    simp only [liftedNorm, add_dotProduct]
    exact h.triangle s.base _ _ (continuous_const.dotProduct (continuous_graph s))
      (continuous_const.dotProduct (continuous_graph s))
  pos u hu :=
    graph_pos s h ((dotProductEquiv ℝ (Fin (n + 1))).map_ne_zero_iff.mpr hu)

/-- The fixed lifted body for the entire slide. -/
def liftedBody (E : LawNorm) (K : Set (Vec n)) (β : Vec n → ℝ) : Set (Vec (n + 1)) :=
  supportBody (liftedNorm E K β)

theorem body (s : Slide K d β l r) (h : Admissible E) : Body (liftedBody E K β) :=
  (supportNorm s h).body

/-- Test the defining half-spaces with an arbitrary linear form. -/
theorem le_support {z : Vec (n + 1)} (hz : z ∈ liftedBody E K β)
    (p : Vec (n + 1) →ₗ[ℝ] ℝ) : p z ≤ evalNorm E K (p ∘ graph β) := by
  obtain ⟨u, rfl⟩ := (dotProductEquiv ℝ (Fin (n + 1))).surjective p
  exact hz u

theorem attains (s : Slide K d β l r) (h : Admissible E) (p : Vec (n + 1) →ₗ[ℝ] ℝ) :
    ∃ z ∈ liftedBody E K β, p z = evalNorm E K (p ∘ graph β) := by
  obtain ⟨u, rfl⟩ := (dotProductEquiv ℝ (Fin (n + 1))).surjective p
  exact (supportNorm s h).support u

/-! ## The moving image -/

def point (n : ℕ) : Vec (n + 1) →ₗ[ℝ] Vec n :=
  (LinearMap.fst ℝ _ _).comp (split n).toLinearMap

def speed (n : ℕ) : Vec (n + 1) →ₗ[ℝ] ℝ :=
  (LinearMap.snd ℝ _ _).comp (split n).toLinearMap

/-- Project the lifted point by adding the displacement in direction `d`. -/
def motion (d : Vec n) (t : ℝ) : Vec (n + 1) →ₗ[ℝ] Vec n :=
  point n + (t • speed n).smulRight d

theorem motion_apply (d : Vec n) (t : ℝ) (z : Vec (n + 1)) :
    motion d t z = (split n z).1 + (t * (split n z).2) • d := rfl

theorem motion_graph (d : Vec n) (β : Vec n → ℝ) (t : ℝ) (x : Vec n) :
    motion d t (graph β x) = shear d β t x := by
  rw [motion_apply, graph, LinearEquiv.apply_symm_apply]
  rfl

/-- Moving the uniform law by the shear pulls a linear test back to the graph. -/
theorem supp_motion (s : Slide K d β l r) (t : ℝ) (u : Vec n) :
    supp E (shear d β t '' K) u =
      evalNorm E K (fun x => dotProduct u (motion d t (graph β x))) := by
  have hm := s.speed.measurePreserving_shear_uniform t K
  have hc : Continuous (fun x => |dotProduct u x|) :=
    (continuous_const.dotProduct continuous_id).abs
  simp only [supp, evalNorm, motion_graph]
  rw [← hm.map_eq, Measure.map_map hc.measurable hm.measurable]
  rfl

/-- At every real time, transporting the uniform law gives `supp_motion`.
Identifying the centroid body with the projected lift also uses `Admissible E`. -/
theorem centroid_eq_image (s : Slide K d β l r) (h : Admissible E) (t : ℝ) :
    centroid E (shear d β t '' K) = motion d t '' liftedBody E K β := by
  have hD := body s h
  change supportBody (supp E (shear d β t '' K)) = _
  refine supportBody_eq_of_attains
    (hD.compact.image (motion d t).continuous_of_finiteDimensional).isClosed
    (hD.convex.linear_image _) ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩ u
    rw [supp_motion s]
    exact le_support hz ((dotProductEquiv ℝ (Fin n) u).comp (motion d t))
  · intro u
    obtain ⟨z, hz, he⟩ := attains s h ((dotProductEquiv ℝ (Fin n) u).comp (motion d t))
    exact ⟨_, mem_image_of_mem (motion d t) hz, he.trans (supp_motion s t u).symm⟩

theorem convexOn (s : Slide K d β l r) (h : Admissible E) :
    ConvexOn ℝ univ (fun t => volume.real (centroid E (shear d β t '' K))) := by
  have hD := body s h
  simp_rw [centroid_eq_image s h]
  exact convexOn_volume_linear_image _ hD.compact hD.convex (point n) (speed n) d

/-! ## Strictness of the support inequality -/

/-- Normalize a supporting form at a maximizer. Its value there and the
norm of its restriction to the graph both become one. -/
theorem normalize (s : Slide K d β l r) (h : Admissible E)
    {z : Vec (n + 1)} (hz : z ∈ liftedBody E K β)
    {p : Vec (n + 1) →ₗ[ℝ] ℝ} (hp : p ≠ 0) (hm : IsMaxOn p (liftedBody E K β) z) :
    ∃ a : ℝ, 0 < a ∧ (a • p) z = 1 ∧ evalNorm E K ((a • p) ∘ graph β) = 1 := by
  have hpos := graph_pos s h hp
  obtain ⟨y, hy, he⟩ := attains s h p
  have hz' := (le_support hz p).antisymm (he.symm.le.trans (hm hy))
  refine ⟨_, inv_pos.mpr hpos, ?_, ?_⟩
  · rw [LinearMap.smul_apply, smul_eq_mul, hz', inv_mul_cancel₀ hpos.ne']
  · have hc := p.continuous_of_finiteDimensional.comp (continuous_graph s)
    exact (h.hom s.base _ hc _).trans (by
      rw [abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne'])

/-- Two unit forms attaining one at the same point would attain two in
the triangle inequality. Strictness forces agreement on the graph, which
determines the forms everywhere. -/
theorem unit_unique (s : Slide K d β l r) (hs : StrictNorm E)
    {z : Vec (n + 1)} (hz : z ∈ liftedBody E K β)
    {p q : Vec (n + 1) →ₗ[ℝ] ℝ} (hp : p z = 1) (hq : q z = 1)
    (hp' : evalNorm E K (p ∘ graph β) = 1) (hq' : evalNorm E K (q ∘ graph β) = 1) :
    p = q := by
  have he : EqOn (p ∘ graph β) (q ∘ graph β) K := by
    by_contra hne
    have hlt := hs s.base _ _ (p.continuous_of_finiteDimensional.comp (continuous_graph s))
      (q.continuous_of_finiteDimensional.comp (continuous_graph s)) hp' hq' hne
    have hle := le_support hz (p + q)
    rw [LinearMap.add_apply, hp, hq, one_add_one_eq_two] at hle
    exact hlt.not_ge hle
  apply sub_eq_zero.mp
  exact eq_zero_of_graph s fun x hx => sub_eq_zero.mpr (he hx)

/-- A common maximizer determines the form once its value on a fixed
vector is prescribed to be one. -/
theorem eq_of_common_max (s : Slide K d β l r) (h : Admissible E) (hs : StrictNorm E)
    {z v : Vec (n + 1)} (hz : z ∈ liftedBody E K β)
    {p q : Vec (n + 1) →ₗ[ℝ] ℝ} (hp : p v = 1) (hq : q v = 1)
    (hm : IsMaxOn p (liftedBody E K β) z) (hn : IsMaxOn q (liftedBody E K β) z) :
    p = q := by
  obtain ⟨a, ha, hpa, hpa'⟩ := normalize s h hz (fun h0 => by simp [h0] at hp) hm
  obtain ⟨b, _, hqb, hqb'⟩ := normalize s h hz (fun h0 => by simp [h0] at hq) hn
  have he := unit_unique s hs hz hpa hqb hpa' hqb'
  have hab := LinearMap.congr_fun he v
  simp only [LinearMap.smul_apply, smul_eq_mul, hp, hq, mul_one] at hab
  subst b
  exact smul_right_injective _ ha.ne' he

/-! ## Supporting forms in coordinates adapted to the direction -/

variable {m : ℕ}

/-- A global supporting form extending the height at time `t`. -/
def form (p : Vec m →ₗ[ℝ] ℝ) (t : ℝ) : (Vec m × ℝ × ℝ) →ₗ[ℝ] ℝ :=
  p.comp (LinearMap.fst ℝ _ _) +
    (LinearMap.fst ℝ ℝ ℝ + t • LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ _ _)

/-- The height coefficient fixes the scale, so the speed coefficient
recovers the time from any common maximizing point. -/
theorem no_common_max (s : Slide K d β l r) (h : Admissible E) (hs : StrictNorm E)
    (e : Vec (n + 1) ≃ₗ[ℝ] Vec m × ℝ × ℝ) (t u : ℝ) (htu : t ≠ u)
    (p q : Vec m →ₗ[ℝ] ℝ) :
    let D := e '' liftedBody E K β
    ¬ ∃ z ∈ D, IsMaxOn (fun x => p x.1 + (x.2.1 + t * x.2.2)) D z ∧
      IsMaxOn (fun x => q x.1 + (x.2.1 + u * x.2.2)) D z := by
  dsimp only
  rintro ⟨_, ⟨z, hz, rfl⟩, hp, hq⟩
  have he := eq_of_common_max s h hs hz (v := e.symm (0, 1, 0))
    (p := (form p t).comp e.toLinearMap) (q := (form q u).comp e.toLinearMap)
    (by simp [form]) (by simp [form])
    (isMaxOn_iff.mpr fun _ hy => hp (mem_image_of_mem e hy))
    (isMaxOn_iff.mpr fun _ hy => hq (mem_image_of_mem e hy))
  apply htu
  simpa [form] using LinearMap.congr_fun he (e.symm (0, 0, 1))

/-- Apply the fiber criterion in the coordinates of the paper. -/
theorem strictConvexOn_image (s : Slide K d β l r) (h : Admissible E) (hs : StrictNorm E)
    (e : Vec (n + 1) ≃ₗ[ℝ] Vec m × ℝ × ℝ) :
    StrictConvexOn ℝ univ (fun t : ℝ => volume.real
      ((fun x : Vec m × ℝ × ℝ => (x.1, x.2.1 + t * x.2.2)) '' (e '' liftedBody E K β))) := by
  have hD := body s h
  have ho := e.toLinearMap.isOpenMap_of_finiteDimensional e.surjective
  exact strictConvexOn_volume_centroid_image _ (hD.compact.image e.continuous_of_finiteDimensional)
    (hD.convex.linear_image e.toLinearMap)
    ⟨_, ho.image_interior_subset _ (mem_image_of_mem e hD.full)⟩ (no_common_max s h hs e)

/-- Apply the base change of coordinates to the point and retain the speed. -/
def adapted (e : Vec (m + 1) ≃ₗ[ℝ] Vec m × ℝ) :
    Vec (m + 1 + 1) ≃ₗ[ℝ] Vec m × ℝ × ℝ :=
  ((split (m + 1)).trans (e.prodCongr (LinearEquiv.refl ℝ ℝ))).trans
    (LinearEquiv.prodAssoc ℝ (Vec m) ℝ ℝ)

theorem adapted_motion {d : Vec (m + 1)} (e : Vec (m + 1) ≃ₗ[ℝ] Vec m × ℝ)
    (he : e d = (0, 1)) (t : ℝ) (z : Vec (m + 1 + 1)) :
    e (motion d t z) = ((adapted e z).1, (adapted e z).2.1 + t * (adapted e z).2.2) := by
  rw [motion_apply, map_add, map_smul, he]
  apply Prod.ext <;> simp [adapted]

/-- In coordinates with `d` vertical the moving volume differs from the
product-coordinate volume by a single positive factor for all times. -/
theorem volume_motion {d : Vec (m + 1)} (hd : d ≠ 0)
    {D : Set (Vec (m + 1 + 1))} (hD : IsCompact D) :
    ∃ (A : Vec (m + 1 + 1) ≃ₗ[ℝ] Vec m × ℝ × ℝ) (k : ℝ), 0 < k ∧ ∀ t : ℝ,
      volume.real (motion d t '' D) = k * volume.real
        ((fun x : Vec m × ℝ × ℝ => (x.1, x.2.1 + t * x.2.2)) '' (A '' D)) := by
  obtain ⟨e, he⟩ := Volumes.exists_vertical_equiv d hd
  obtain ⟨k, hk, hvol⟩ := Volumes.volume_change_coordinates e
  refine ⟨adapted e, k, hk, fun t => ?_⟩
  rw [hvol _ (hD.image (motion d t).continuous_of_finiteDimensional), image_image, image_image]
  simp_rw [adapted_motion e he]

theorem strictConvexOn (s : Slide K d β l r) (h : Admissible E) (hs : StrictNorm E) :
    StrictConvexOn ℝ univ (fun t => volume.real (centroid E (shear d β t '' K))) := by
  cases n with
  | zero => exact (s.speed.ne (Subsingleton.elim _ _)).elim
  | succ m =>
    obtain ⟨A, k, hk, hvol⟩ := volume_motion s.speed.ne (body s h).compact
    have hv := strictConvexOn_image s h hs A
    simp_rw [centroid_eq_image s h, hvol]
    refine ⟨convex_univ, ?_⟩
    intro t ht u hu htu a b ha hb hab
    have hlt := mul_lt_mul_of_pos_left (hv.2 ht hu htu ha hb hab) hk
    simp only [smul_eq_mul, mul_add k, mul_left_comm k a, mul_left_comm k b] at hlt
    exact hlt

end Direct

/-- Convexity of the direct centroid volume along the full slide. -/
theorem Slide.directConvex (s : Slide K d β l r) (h : Admissible E) :
    DirectConvex E K d β l r :=
  (Direct.convexOn s h).subset (subset_univ _) (convex_Icc _ _)

/-- Strict convexity of the direct centroid volume for a strictly convex norm. -/
theorem Slide.directStrict (s : Slide K d β l r) (h : Admissible E) (hs : StrictNorm E) :
    DirectStrict E K d β l r :=
  (Direct.strictConvexOn s h hs).subset (subset_univ _) (convex_Icc _ _)

/-- The direct volume step of Theorem 6.1 for admissible norms. -/
theorem Slide.direct (s : Slide K d β l r) (h : Admissible E) :
    DirectConvex E K d β l r ∧ (StrictNorm E → DirectStrict E K d β l r) :=
  ⟨s.directConvex h, s.directStrict h⟩

end Zonotope
