-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.PolarOneDim

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

namespace Polar

variable {d n k : ℕ}

/-- `Growth` requires continuity and a positive linear lower bound.
The bound gives positivity and, for `d < n`, an integrable majorant for `(r x ^ n)⁻¹`. -/
structure Growth (r : Vec d → ℝ) : Prop where
  cont : Continuous r
  lower : ∃ c : ℝ, 0 < c ∧ ∀ x, c * (1 + ‖x‖) ≤ r x

theorem Growth.pos {r : Vec d → ℝ} (hr : Growth r) (x : Vec d) : 0 < r x := by
  obtain ⟨c, hc, hl⟩ := hr.lower
  exact lt_of_lt_of_le (by positivity) (hl x)

theorem integrable_majorant (hn : d < n) (c : ℝ) :
    Integrable (fun x : Vec d => ((c * (1 + ‖x‖)) ^ n)⁻¹) := by
  have hdim : (Module.finrank ℝ (Vec d) : ℝ) < n := by
    rw [Module.finrank_pi, Fintype.card_fin]
    exact_mod_cast hn
  have h := (integrable_one_add_norm (μ := volume) hdim).const_mul (c ^ n)⁻¹
  refine h.congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, mul_pow, mul_inv]

theorem le_majorant {c u : ℝ} (hc : 0 < c) (x : Vec d)
    (hu : c * (1 + ‖x‖) ≤ u) (n : ℕ) :
    ‖(u ^ n)⁻¹‖ ≤ ((c * (1 + ‖x‖)) ^ n)⁻¹ := by
  have hc' : 0 < c * (1 + ‖x‖) := by positivity
  rw [Real.norm_of_nonneg (inv_pos.mpr (pow_pos (hc'.trans_le hu) n)).le]
  exact inv_anti₀ (pow_pos hc' _) (pow_le_pow_left₀ hc'.le hu _)

theorem Growth.profile {r : Vec d → ℝ} (hr : Growth r) (hn : d < n) : Profile n r := by
  obtain ⟨c, hc, hl⟩ := hr.lower
  have hcont : Continuous (fun x => (r x ^ n)⁻¹) :=
    (hr.cont.pow n).inv₀ fun x => (pow_pos (hr.pos x) _).ne'
  exact ⟨hr.cont, hr.pos, (integrable_majorant hn c).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun x => le_majorant hc x (hl x) n)⟩

/-- Split off the first coordinate using the volume-preserving equivalence. -/
def joinVec (x : ℝ) (u : Vec d) : Vec (d + 1) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm (x, u)

theorem joinVec_eq (x : ℝ) (u : Vec d) :
    joinVec x u = Fin.cons (α := fun _ => ℝ) x u :=
  Fin.insertNth_zero' x u

theorem joinVec_combo (a b x y : ℝ) (u v : Vec d) :
    joinVec (a * x + b * y) (a • u + b • v) =
      a • joinVec x u + b • joinVec y v := by
  ext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [joinVec_eq]

theorem joinVec_exists (z : Vec (d + 1)) : ∃ x u, joinVec x u = z := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
  exact ⟨(e z).1, (e z).2, e.symm_apply_apply z⟩

theorem norm_le_joinVec (x : ℝ) (u : Vec d) : ‖u‖ ≤ ‖joinVec x u‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  simpa only [joinVec_eq, Fin.cons_succ] using norm_le_pi_norm (joinVec x u) i.succ

theorem continuous_joinVec : Continuous (fun p : ℝ × Vec d => joinVec p.1 p.2) := by
  simp only [joinVec_eq]
  exact Continuous.finCons (A := fun _ : Fin (d + 1) => ℝ) continuous_fst continuous_snd

theorem Growth.slice {r : Vec (d + 1) → ℝ} (hr : Growth r) (x : ℝ) :
    Growth (fun u : Vec d => r (joinVec x u)) := by
  obtain ⟨c, hc, hl⟩ := hr.lower
  refine ⟨hr.cont.comp (continuous_joinVec.comp (continuous_const.prodMk continuous_id)),
    c, hc, fun u => le_trans ?_ (hl _)⟩
  exact mul_le_mul_of_nonneg_left (add_le_add_right (norm_le_joinVec x u) _) hc.le

/-- Fubini for the first coordinate. -/
theorem split_mass {r : Vec (d + 1) → ℝ} (hr : Profile n r) :
    Integrable (fun x : ℝ => mass n (fun u : Vec d => r (joinVec x u))) ∧
    (∫ x : ℝ, mass n (fun u : Vec d => r (joinVec x u))) = mass n r := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
  have hp : MeasurePreserving e.symm (volume : Measure (ℝ × Vec d)) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
  let f := fun z => (r z ^ n)⁻¹
  have hi : Integrable (f ∘ e.symm) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hp.integrable_comp_emb e.symm.measurableEmbedding).mpr hr.integ
  refine ⟨hi.integral_prod_left, ?_⟩
  calc
    _ = ∫ p, (f ∘ e.symm) p ∂(volume.prod volume) := (integral_prod _ hi).symm
    _ = mass n r := by rw [← Measure.volume_eq_prod]; exact hp.integral_comp' f

/-- Continuity of slice masses by domination uniform in the first coordinate. -/
theorem continuous_sliceMass {r : Vec (d + 1) → ℝ} (hr : Growth r) (hn : d < n) :
    Continuous (fun x : ℝ => mass n (fun u : Vec d => r (joinVec x u))) := by
  obtain ⟨c, hc, hl⟩ := hr.lower
  have hcont : Continuous (fun p : ℝ × Vec d => (r (joinVec p.1 p.2) ^ n)⁻¹) :=
    ((hr.cont.comp continuous_joinVec).pow n).inv₀ fun p => (pow_pos (hr.pos _) _).ne'
  refine continuous_of_dominated (F := fun x u => (r (joinVec x u) ^ n)⁻¹)
    (fun x => ((hr.slice x).profile hn).cont_inv_pow.aestronglyMeasurable)
    (fun x => ae_of_all _ fun u => ?_) (integrable_majorant hn c)
    (ae_of_all _ fun u => hcont.comp (continuous_id.prodMk continuous_const))
  exact le_majorant hc u (le_trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (norm_le_joinVec x u) _) hc.le)
    (hl (joinVec x u))) n

/-- Integrate over the last `d` coordinates and take the reciprocal
`k`-th root, so that the resulting function has exponent `k` on the line. -/
def marginal (k : ℕ) (r : Vec (d + 1) → ℝ) (x : ℝ) : ℝ :=
  radius k (mass (d + k) (fun u : Vec d => r (joinVec x u)))

theorem marginal_spec {r : Vec (d + 1) → ℝ} (hr : Growth r) (hk : 1 < k) :
    Profile k (marginal k r) ∧ mass k (marginal k r) = mass (d + k) r := by
  have hk' : 0 < k := by omega
  have hn : d < d + k := by omega
  let M := fun x : ℝ => mass (d + k) (fun u : Vec d => r (joinVec x u))
  have hm (x : ℝ) : 0 < M x := ((hr.slice x).profile hn).mass_pos
  obtain ⟨hi, he⟩ := split_mass (hr.profile (show d + 1 < d + k by omega))
  have hpow : (fun x => (marginal k r x ^ k)⁻¹) = M := by
    funext x
    change (radius k (M x) ^ k)⁻¹ = M x
    rw [radius_pow hk' (hm x), inv_inv]
  refine ⟨⟨?_, fun x => radius_pos k (hm x), ?_⟩, ?_⟩
  · have hc : Continuous M := continuous_sliceMass hr hn
    exact (hc.inv₀ fun x => (hm x).ne').rpow_const (fun _ => Or.inr (by positivity))
  · rw [hpow]
    exact hi
  · unfold mass
    rw [hpow]
    exact he

theorem mass_zero (r : Vec 0 → ℝ) (k : ℕ) :
    mass k r = (r 0 ^ k)⁻¹ := by
  have hv : (volume : Measure (Vec 0)) univ = 1 := by
    rw [volume_pi, Measure.pi_univ]
    simp
  rw [mass, integral_unique, measureReal_def, hv, ENNReal.toReal_one, one_smul]
  exact congrArg (fun u => (r u ^ k)⁻¹) (Subsingleton.elim _ _)

/-- Integrating `d` coordinates lowers the exponent from `d+k` to `k`.
In the equality case every source point has a partner giving equality
in the original pointwise inequality. -/
theorem reciprocal_power (d : ℕ) {k : ℕ} (hk : 0 < k) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {r s t : Vec d → ℝ} (hr : Growth r) (hs : Growth s) (ht : Growth t)
    (hle : ∀ x y, t (a • x + b • y) ≤ a * r x + b * s y) :
    radius k (mass (d + k) t) ≤ a * radius k (mass (d + k) r) +
      b * radius k (mass (d + k) s) ∧
    (radius k (mass (d + k) t) = a * radius k (mass (d + k) r) +
      b * radius k (mass (d + k) s) → ∀ x, ∃ y, t (a • x + b • y) = a * r x + b * s y) := by
  induction d generalizing k with
  | zero =>
    rw [Nat.zero_add, mass_zero, mass_zero, mass_zero, radius_of_inv_pow hk (ht.pos 0),
      radius_of_inv_pow hk (hr.pos 0), radius_of_inv_pow hk (hs.pos 0)]
    refine ⟨by simpa using hle 0 0, fun he x => ⟨0, ?_⟩⟩
    rw [show x = 0 from Subsingleton.elim _ _]
    simpa using he
  | succ d ih =>
    -- Apply the induction hypothesis to each pair of parallel slices.
    have hslices (x y : ℝ) :=
      ih (Nat.succ_pos k) (hr.slice x) (hs.slice y) (ht.slice (a * x + b * y))
        (fun u v => by rw [joinVec_combo]; exact hle _ _)
    have hk' : 1 < k + 1 := by omega
    obtain ⟨pr, er⟩ := marginal_spec hr hk'
    obtain ⟨ps, es⟩ := marginal_spec hs hk'
    obtain ⟨pt, et⟩ := marginal_spec ht hk'
    -- Apply increasing rearrangement to the remaining one-dimensional problem.
    have h := oneDim hk ha hb pr ps pt (fun x y => (hslices x y).1)
    rw [er, es, et] at h
    rw [Nat.succ_add]
    refine ⟨h.1, fun he z => ?_⟩
    obtain ⟨x, u, rfl⟩ := joinVec_exists z
    obtain ⟨y, hy⟩ := h.2 he x
    obtain ⟨v, hv⟩ := (hslices x y).2 hy u
    rw [joinVec_combo] at hv
    exact ⟨joinVec y v, hv⟩

/-- Strict reciprocal power inequality, for any remaining exponent. -/
theorem reciprocal_power_lt {k : ℕ} (hk : 0 < k) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {r s t : Vec d → ℝ} (hr : Growth r) (hs : Growth s) (ht : Growth t)
    (hle : ∀ x y, t (a • x + b • y) ≤ a * r x + b * s y)
    (hlt : ∃ x, ∀ y, t (a • x + b • y) < a * r x + b * s y) :
    radius k (mass (d + k) t) < a * radius k (mass (d + k) r) +
      b * radius k (mass (d + k) s) := by
  obtain ⟨hle', he⟩ := reciprocal_power d hk ha hb hr hs ht hle
  obtain ⟨x, hx⟩ := hlt
  refine hle'.lt_of_ne fun h => ?_
  obtain ⟨y, hy⟩ := he h x
  exact (hx y).ne hy

end Polar

section

variable {m : ℕ} {α γ : ℝ} {r₀ r₁ rγ : Vec m → ℝ}

/-- Reciprocal polar integral inequality of Theorem 6.1. The pointwise
hypothesis already accounts for the weights, so their sum need not be one. -/
theorem polar_reciprocal_le (hα : 0 < α) (hγ : 0 < γ)
    (h₀ : Polar.Growth r₀) (h₁ : Polar.Growth r₁) (hmid : Polar.Growth rγ)
    (h : ∀ x y, rγ (α • x + γ • y) ≤ α * r₀ x + γ * r₁ y) :
    (∫ z, (rγ z ^ (m + 1))⁻¹)⁻¹ ≤
      α * (∫ z, (r₀ z ^ (m + 1))⁻¹)⁻¹ + γ * (∫ z, (r₁ z ^ (m + 1))⁻¹)⁻¹ := by
  simpa only [Polar.radius_one, Polar.mass] using
    (Polar.reciprocal_power m Nat.one_pos hα hγ h₀ h₁ hmid h).1

/-- Strict version of the reciprocal polar integral inequality. In particular,
one may choose any point in a nonempty open slab of strictness. -/
theorem polar_reciprocal_lt (hα : 0 < α) (hγ : 0 < γ)
    (h₀ : Polar.Growth r₀) (h₁ : Polar.Growth r₁) (hmid : Polar.Growth rγ)
    (h : ∀ x y, rγ (α • x + γ • y) ≤ α * r₀ x + γ * r₁ y)
    (hs : ∃ x, ∀ y, rγ (α • x + γ • y) < α * r₀ x + γ * r₁ y) :
    (∫ z, (rγ z ^ (m + 1))⁻¹)⁻¹ <
      α * (∫ z, (r₀ z ^ (m + 1))⁻¹)⁻¹ + γ * (∫ z, (r₁ z ^ (m + 1))⁻¹)⁻¹ := by
  simpa only [Polar.radius_one, Polar.mass] using
    Polar.reciprocal_power_lt Nat.one_pos hα hγ h₀ h₁ hmid h hs

end

end Zonotope
