-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

namespace Polar

/-- Cumulative mass of a density on the line. -/
def cumulative (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in Iic x, f t

theorem hasDerivAt_cumulative {f : ℝ → ℝ} (hc : Continuous f) (hi : Integrable f)
    (x : ℝ) : HasDerivAt (cumulative f) (f x) x := by
  have h : cumulative f = fun y => (∫ t in x..y, f t) + cumulative f x := by
    funext y
    exact sub_eq_iff_eq_add.mp
      (intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn)
  rw [h]
  exact (intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).add_const _

theorem cumulative_spec {f : ℝ → ℝ} (hc : Continuous f) (hp : ∀ x, 0 < f x)
    (hi : Integrable f) :
    StrictMono (cumulative f) ∧ range (cumulative f) = Ioo 0 (∫ t, f t) := by
  have hd := hasDerivAt_cumulative hc hi
  have hm : StrictMono (cumulative f) := strictMono_of_deriv_pos fun x => by
    rw [(hd x).deriv]
    exact hp x
  have h₀ : Tendsto (cumulative f) atBot (𝓝 0) :=
    tendsto_integral_Iic_zero (f := f) tendsto_id
  have h₁ : Tendsto (cumulative f) atTop (𝓝 (∫ t, f t)) := by
    have h : Tendsto (fun x : ℝ => ∫ t in Ioi x, f t) atTop (𝓝 0) :=
      tendsto_integral_Ioi_zero (f := f) tendsto_id
    have hs := h.const_sub (∫ t, f t)
    rw [sub_zero] at hs
    refine hs.congr fun x => ?_
    simpa [cumulative, sub_eq_iff_eq_add] using
      (integral_add_compl (s := Iic x) measurableSet_Iic hi).symm
  refine ⟨hm, Subset.antisymm (range_subset_iff.mpr fun x =>
    ⟨hm.lt_of_tendsto h₀ x, hm.gt_of_tendsto h₁ x⟩) ?_⟩
  have hcont : Continuous (cumulative f) := continuous_iff_continuousAt.mpr fun x =>
    (hd x).continuousAt
  rw [← image_univ]
  exact isPreconnected_univ.intermediate_value_Ioo (by simp) (by simp)
    hcont.continuousOn h₀ h₁

/-- Match the cumulative masses of two positive continuous densities of equal mass.
The resulting increasing transport has the density ratio as derivative. -/
theorem exists_transport {f g : ℝ → ℝ}
    (fc : Continuous f) (fp : ∀ x, 0 < f x) (fi : Integrable f)
    (gc : Continuous g) (gp : ∀ x, 0 < g x) (gi : Integrable g)
    (he : (∫ x, f x) = ∫ x, g x) :
    ∃ T : ℝ → ℝ, StrictMono T ∧ Function.Surjective T ∧ Continuous T ∧
      ∀ x, HasDerivAt T (f x / g (T x)) x := by
  obtain ⟨fm, fr⟩ := cumulative_spec fc fp fi
  obtain ⟨gm, gr⟩ := cumulative_spec gc gp gi
  have hr : range (cumulative f) = range (cumulative g) := by rw [fr, gr, he]
  have hex (x : ℝ) : ∃ y, cumulative g y = cumulative f x := by
    change cumulative f x ∈ range (cumulative g)
    rw [← hr]
    exact mem_range_self _
  choose T hT using hex
  have tm : StrictMono T := fun x y h => gm.lt_iff_lt.mp (by rw [hT, hT]; exact fm h)
  have ts : Function.Surjective T := by
    intro y
    have hy : cumulative g y ∈ range (cumulative f) := hr.symm ▸ mem_range_self y
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, gm.injective ((hT x).trans hx)⟩
  have tc := tm.monotone.continuous_of_surjective ts
  refine ⟨T, tm, ts, tc, fun x => ?_⟩
  exact HasDerivAt.of_comp_left tc.continuousAt (hasDerivAt_cumulative gc gi (T x))
    (hasDerivAt_cumulative fc fi x) (gp _).ne' (Eventually.of_forall hT)

/-- The perspective of the power function is convex.  This is the two-term
Hölder estimate needed for one substitution. -/
theorem perspective (m : ℕ) {a b A B r s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA : 0 < A) (hB : 0 < B) (hr : 0 < r) (hs : 0 < s) :
    (a * r + b * s) ^ (m + 1) / (a * A + b * B) ^ m ≤
      a * (r ^ (m + 1) / A ^ m) + b * (s ^ (m + 1) / B ^ m) := by
  let L := a * A + b * B
  have hL : 0 < L := by unfold L; positivity
  have hw : a * A / L + b * B / L = 1 := by rw [← add_div]; exact div_self hL.ne'
  have hj := (convexOn_pow (𝕜 := ℝ) (m + 1)).2
    (show r / A ∈ Ici (0 : ℝ) from (div_pos hr hA).le)
    (show s / B ∈ Ici (0 : ℝ) from (div_pos hs hB).le)
    (by positivity) (by positivity) hw
  simp only [smul_eq_mul] at hj
  rw [show a * A / L * (r / A) + b * B / L * (s / B) = (a * r + b * s) / L by
    field_simp] at hj
  have term (u X t : ℝ) (hX : 0 < X) :
      L * (u * X / L * (t / X) ^ (m + 1)) = u * (t ^ (m + 1) / X ^ m) := by
    rw [div_pow, pow_succ X]
    field_simp
  have h := mul_le_mul_of_nonneg_left hj hL.le
  rw [mul_add, term a A r hA, term b B s hB, div_pow, pow_succ L] at h
  calc
    _ = L * ((a * r + b * s) ^ (m + 1) / (L ^ m * L)) := by
      change _ / L ^ m = _
      field_simp
    _ ≤ _ := h

/-- Pointwise comparison after transport, including the necessary equality
condition in the original convexity step. -/
theorem transport_bound (m : ℕ) {a b A B r s t F G : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) (hB : 0 < B)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hf : F = A ^ m / r ^ (m + 1)) (hg : G = B ^ m / s ^ (m + 1))
    (hle : t ≤ a * r + b * s) :
    F ≤ (a + b * (F / G)) * ((a * A + b * B) ^ m / t ^ (m + 1)) ∧
    (F = (a + b * (F / G)) * ((a * A + b * B) ^ m / t ^ (m + 1)) →
      t = a * r + b * s) := by
  have hF : 0 < F := by rw [hf]; positivity
  have hG : 0 < G := by rw [hg]; positivity
  have h := perspective m ha hb hA hB hr hs
  rw [show r ^ (m + 1) / A ^ m = F⁻¹ by rw [hf, inv_div],
    show s ^ (m + 1) / B ^ m = G⁻¹ by rw [hg, inv_div]] at h
  have hmul := mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp h) hF.le
  rw [← mul_assoc, mul_add, show F * (a * F⁻¹) = a by field_simp,
    show F * (b * G⁻¹) = b * (F / G) by field_simp] at hmul
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), eq_div_iff (by positivity)]
  refine ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hle _) hF.le).trans hmul, ?_⟩
  intro he
  by_contra hne
  have hlt := pow_lt_pow_left₀ (hle.lt_of_ne hne) ht.le (Nat.succ_ne_zero m)
  exact ((mul_lt_mul_of_pos_left hlt hF).trans_le hmul).ne he

/-- Compare a density with a pullback by an increasing map. Equality of
masses forces pointwise equality, since both densities are continuous. -/
theorem substitution_bound {f g H D : ℝ → ℝ}
    (fc : Continuous f) (fi : Integrable f)
    (gc : Continuous g) (gp : ∀ x, 0 < g x) (gi : Integrable g)
    (hd : ∀ x, HasDerivAt H (D x) x) (dc : Continuous D) (dp : ∀ x, 0 < D x)
    (hle : ∀ x, f x ≤ D x * g (H x)) :
    (∫ x, f x) ≤ (∫ x, g x) ∧
    ((∫ x, f x) = (∫ x, g x) → ∀ x, f x = D x * g (H x)) := by
  have hc : Continuous H := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hm : StrictMono H := strictMono_of_deriv_pos fun x => by
    rw [(hd x).deriv]
    exact dp x
  have hdu : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt H (D x) univ x :=
    fun x _ => (hd x).hasDerivWithinAt
  have hu := hm.monotone.monotoneOn (s := univ)
  have hi : Integrable (fun x => D x * g (H x)) := by
    simpa only [smul_eq_mul, integrableOn_univ] using
      (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
        MeasurableSet.univ hdu hu g).mp gi.integrableOn
  have hsub : (∫ x, D x * g (H x)) ≤ ∫ x, g x := by
    have h := setIntegral_le_integral (s := H '' univ) gi
      (ae_of_all _ fun x => (gp x).le)
    rw [integral_image_eq_integral_deriv_smul_of_monotoneOn
      MeasurableSet.univ hdu hu, setIntegral_univ] at h
    exact h
  refine ⟨(integral_mono fi hi hle).trans hsub, fun he x => ?_⟩
  by_contra hne
  have hpos := integral_pos_of_integrable_nonneg_ne_zero
    ((dc.mul (gc.comp hc)).sub fc) (hi.sub fi) (fun y => sub_nonneg.mpr (hle y))
    (sub_ne_zero.mpr (Ne.symm hne))
  change 0 < ∫ y, D y * g (H y) - f y at hpos
  rw [integral_sub hi fi] at hpos
  exact (not_lt_of_ge (hsub.trans_eq he.symm)) (sub_pos.mp hpos)

/-- Radius associated to mass `I` when the remaining exponent is `k`. -/
def radius (k : ℕ) (I : ℝ) := I⁻¹ ^ (k : ℝ)⁻¹

theorem radius_pos {I : ℝ} (k : ℕ) (hI : 0 < I) : 0 < radius k I :=
  Real.rpow_pos_of_pos (inv_pos.mpr hI) _

theorem radius_pow {k : ℕ} {I : ℝ} (hk : 0 < k) (hI : 0 < I) :
    radius k I ^ k = I⁻¹ :=
  Real.rpow_inv_natCast_pow (inv_pos.mpr hI).le hk.ne'

theorem radius_of_inv_pow {k : ℕ} {r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    radius k (r ^ k)⁻¹ = r := by
  rw [radius, inv_inv, Real.pow_rpow_inv_natCast hr.le hk.ne']

@[simp] theorem radius_one (I : ℝ) : radius 1 I = I⁻¹ := by simp [radius]

theorem radius_le {k : ℕ} {I L : ℝ} (hk : 0 < k) (hI : 0 < I) (hL : 0 < L)
    (hle : 1 ≤ L ^ k * I) : radius k I ≤ L := by
  by_contra! hlt
  have hpow := pow_lt_pow_left₀ hlt hL.le hk.ne'
  rw [radius_pow hk hI] at hpow
  exact (not_lt_of_ge hle) (by simpa [hI.ne'] using mul_lt_mul_of_pos_right hpow hI)

section Mass

variable {E : Type*} [MeasureSpace E]

/-- Mass of the negative power of a positive function. -/
def mass (n : ℕ) (r : E → ℝ) : ℝ := ∫ x, (r x ^ n)⁻¹

/-- Scale the density so its integral is `A ^ k * mass (k+1) r`. -/
def scaled (k : ℕ) (A : ℝ) (r : E → ℝ) (x : E) : ℝ := A ^ k / r x ^ (k + 1)

theorem integral_scaled (k : ℕ) (A : ℝ) (r : E → ℝ) :
    (∫ x, scaled k A r x) = A ^ k * mass (k + 1) r := by
  simp only [scaled, div_eq_mul_inv, integral_const_mul, mass]

variable [TopologicalSpace E]

structure Profile (n : ℕ) (r : E → ℝ) : Prop where
  cont : Continuous r
  pos : ∀ x, 0 < r x
  integ : Integrable (fun x => (r x ^ n)⁻¹)

theorem Profile.cont_inv_pow {n : ℕ} {r : E → ℝ} (hr : Profile n r) :
    Continuous (fun x => (r x ^ n)⁻¹) :=
  (hr.cont.pow n).inv₀ fun x => (pow_pos (hr.pos x) _).ne'

theorem Profile.mass_pos [Nonempty E] [(volume : Measure E).IsOpenPosMeasure]
    {n : ℕ} {r : E → ℝ} (hr : Profile n r) : 0 < mass n r := by
  obtain ⟨x⟩ := ‹Nonempty E›
  exact integral_pos_of_integrable_nonneg_ne_zero hr.cont_inv_pow hr.integ
    (fun y => (inv_pos.mpr (pow_pos (hr.pos y) n)).le)
    (inv_pos.mpr (pow_pos (hr.pos x) n)).ne'

theorem Profile.scaled_spec {k : ℕ} {r : E → ℝ} (hr : Profile (k + 1) r)
    {A : ℝ} (hA : 0 < A) :
    Continuous (scaled k A r) ∧ (∀ x, 0 < scaled k A r x) ∧ Integrable (scaled k A r) := by
  refine ⟨continuous_const.div (hr.cont.pow _) (fun x => (pow_pos (hr.pos x) _).ne'),
    fun x => div_pos (pow_pos hA _) (pow_pos (hr.pos x) _), ?_⟩
  unfold scaled
  simpa only [div_eq_mul_inv] using hr.integ.const_mul (A ^ k)

omit [TopologicalSpace E] in
theorem integral_scaled_radius {k : ℕ} (hk : 0 < k) {r : E → ℝ}
    (h : 0 < mass (k + 1) r) :
    (∫ x, scaled k (radius k (mass (k + 1) r)) r x) = 1 := by
  rw [integral_scaled, radius_pow hk h, inv_mul_cancel₀ h.ne']

end Mass

/-- One-dimensional reciprocal power inequality. Integrating exponent `k+1`
leaves exponent `k`. Equality supplies a partner at every source point. -/
theorem oneDim {k : ℕ} (hk : 0 < k) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {r s t : ℝ → ℝ} (hr : Profile (k + 1) r) (hs : Profile (k + 1) s)
    (ht : Profile (k + 1) t) (hle : ∀ x y, t (a * x + b * y) ≤ a * r x + b * s y) :
    radius k (mass (k + 1) t) ≤ a * radius k (mass (k + 1) r) +
      b * radius k (mass (k + 1) s) ∧
    (radius k (mass (k + 1) t) = a * radius k (mass (k + 1) r) +
      b * radius k (mass (k + 1) s) → ∀ x, ∃ y, t (a * x + b * y) = a * r x + b * s y) := by
  let A := radius k (mass (k + 1) r)
  let B := radius k (mass (k + 1) s)
  let L := a * A + b * B
  have hA : 0 < A := radius_pos _ hr.mass_pos
  have hB : 0 < B := radius_pos _ hs.mass_pos
  have hL : 0 < L := add_pos (mul_pos ha hA) (mul_pos hb hB)
  let f := scaled k A r
  let g := scaled k B s
  let w := scaled k L t
  obtain ⟨fc, fp, fi⟩ := hr.scaled_spec hA
  obtain ⟨gc, gp, gi⟩ := hs.scaled_spec hB
  obtain ⟨wc, wp, wi⟩ := ht.scaled_spec hL
  have fm : (∫ x, f x) = 1 := integral_scaled_radius hk hr.mass_pos
  have gm : (∫ x, g x) = 1 := integral_scaled_radius hk hs.mass_pos
  obtain ⟨T, -, -, tc, td⟩ := exists_transport fc fp fi gc gp gi (fm.trans gm.symm)
  let H := fun x => a * x + b * T x
  let D := fun x => a + b * (f x / g (T x))
  have hd (x : ℝ) : HasDerivAt H (D x) x := by
    simpa only [mul_one] using!
      ((hasDerivAt_id' x).const_mul a).add ((td x).const_mul b)
  have dc : Continuous D :=
    continuous_const.add (continuous_const.mul (fc.div (gc.comp tc) (fun x => (gp _).ne')))
  have dp (x : ℝ) : 0 < D x := add_pos ha (mul_pos hb (div_pos (fp x) (gp _)))
  have hcmp (x : ℝ) : f x ≤ D x * w (H x) ∧
      (f x = D x * w (H x) → t (H x) = a * r x + b * s (T x)) :=
    transport_bound k ha hb hA hB (hr.pos x) (hs.pos (T x)) (ht.pos (H x))
      rfl rfl (hle x (T x))
  obtain ⟨hsub, heq⟩ := substitution_bound fc fi wc wp wi hd dc dp (fun x => (hcmp x).1)
  rw [show (∫ x, scaled k A r x) = 1 from fm, integral_scaled] at hsub heq
  refine ⟨radius_le hk ht.mass_pos hL hsub, fun h x => ⟨T x, (hcmp x).2 (heq ?_ x)⟩⟩
  change radius k (mass (k + 1) t) = L at h
  rw [← h, radius_pow hk ht.mass_pos, inv_mul_cancel₀ ht.mass_pos.ne']

/-- One source point with strict inequality against every partner suffices. -/
theorem oneDim_lt {k : ℕ} (hk : 0 < k) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {r s t : ℝ → ℝ} (hr : Profile (k + 1) r) (hs : Profile (k + 1) s)
    (ht : Profile (k + 1) t) (hle : ∀ x y, t (a * x + b * y) ≤ a * r x + b * s y)
    (hlt : ∃ x, ∀ y, t (a * x + b * y) < a * r x + b * s y) :
    radius k (mass (k + 1) t) < a * radius k (mass (k + 1) r) +
      b * radius k (mass (k + 1) s) := by
  obtain ⟨hle', he⟩ := oneDim hk ha hb hr hs ht hle
  obtain ⟨x, hx⟩ := hlt
  refine hle'.lt_of_ne fun h => ?_
  obtain ⟨y, hy⟩ := he h x
  exact (hx y).ne hy

end Polar
end Zonotope
