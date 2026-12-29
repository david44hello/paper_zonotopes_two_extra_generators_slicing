-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published

@[expose] public section
noncomputable section

/-!
# Parallel chords for a pair of generators

The main results are `Zonotope.exists_shear_pair` for a finset of linear
forms and `Zonotope.exists_shear_pair_indexed` for a finite indexed family.

First eliminate the vertical displacement by comparing interval bounds
in pairs. On the projected cylinder, solve the resulting slabs for the
horizontal parameter. Clamping zero to this interval gives the speed.
The radius estimate then identifies both fibers using the same parameter.
-/

open Set Filter
open scoped Topology
namespace Zonotope

variable {n : ℕ}

namespace Chords

/-- Normalizing a slab with nonzero slope gives a closed interval. -/
theorem slab_iff {x y z c : ℝ} (hy : y ≠ 0) :
    |x - z * y| ≤ c ↔ |x / y - z| ≤ c / |y| := by
  rw [div_sub' hy, mul_comm y z, abs_div, div_le_div_iff_of_pos_right (abs_pos.mpr hy)]

variable {ι : Type*}

/-- One-dimensional interval intersection, allowing an empty family. -/
theorem intervals_iff (a b : ι → ℝ) :
    (∃ z : ℝ, ∀ i, |a i - z| ≤ b i) ↔
    ∀ i j, |a i - a j| ≤ b i + b j := by
  constructor
  · rintro ⟨z, hz⟩ i j
    exact (abs_sub_le (a i) z (a j)).trans
      (add_le_add (hz i) (by rw [abs_sub_comm]; exact hz j))
  intro h
  rcases isEmpty_or_nonempty ι with he | hn
  · exact ⟨0, fun i => isEmptyElim i⟩
  obtain ⟨z, hz₁, hz₂⟩ := exists_between_of_forall_le
    (range_nonempty fun i => a i - b i) (range_nonempty fun i => a i + b i)
    (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      linarith only [(abs_le.mp (h i j)).2])
  refine ⟨z, fun i => abs_le.mpr ?_⟩
  have hlo : a i - b i ≤ z := hz₁ (mem_range_self i)
  have hhi : z ≤ a i + b i := hz₂ (mem_range_self i)
  constructor <;> linarith

/-- Add the extra interval of radius R around zero. -/
theorem intervals_bounded {a b : ι → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (h : ∃ z : ℝ, ∀ i, |a i - z| ≤ b i) (hr : ∀ i, |a i| ≤ b i + R) :
    ∃ z : ℝ, |z| ≤ R ∧ ∀ i, |a i - z| ≤ b i := by
  let A : Option ι → ℝ := (Option.elim · 0 a)
  let B : Option ι → ℝ := (Option.elim · R b)
  have hpair : ∀ i j, |A i - A j| ≤ B i + B j := by
    rintro (_ | i) (_ | j)
    · simpa [A, B] using add_nonneg hR hR
    · simpa [A, B, add_comm] using hr j
    · simpa [A, B] using hr i
    · exact (intervals_iff a b).mp h i j
  obtain ⟨z, hz⟩ := (intervals_iff A B).mpr hpair
  exact ⟨z, by simpa [A, B] using hz none, fun i => hz (some i)⟩

/-- The cylinder over the projection along d. -/
def cylinder (V : Set (Vec n)) (d : Vec n) : Set (Vec n) :=
  {x | ∃ z : ℝ, x - z • d ∈ V}

abbrev Form (n : ℕ) := Vec n →ₗ[ℝ] ℝ
variable {V : Set (Vec n)} {d x : Vec n} {f : ι → Form n} {c : ι → ℝ}

/-- At a fixed base point, solve each nonvertical slab for the fiber parameter. -/
theorem fiber_iff (hV : ∀ y, y ∈ V ↔ ∀ i, |f i y| ≤ c i) (z : ℝ) :
    x - z • d ∈ V ↔
      (∀ i : {i // f i d = 0}, |f i x| ≤ c i) ∧
      (∀ i : {i // f i d ≠ 0}, |f i x / f i d - z| ≤ c i / |f i d|) := by
  simp only [hV, map_sub, map_smul, smul_eq_mul]
  constructor
  · intro h
    exact ⟨fun i => by simpa [i.property] using h i,
      fun i => (slab_iff i.property).mp (h i)⟩
  rintro ⟨h₀, h₁⟩ i
  by_cases hi : f i d = 0
  · simpa [hi] using h₀ ⟨i, hi⟩
  exact (slab_iff hi).mpr (h₁ ⟨i, hi⟩)

/-- Each pair of nonzero slopes contributes one slab to the projection. -/
abbrev ProjectedIndex (f : ι → Form n) (d : Vec n) :=
  {i // f i d = 0} ⊕ ({i // f i d ≠ 0} × {i // f i d ≠ 0})

theorem cylinder_slabs (hV : ∀ y, y ∈ V ↔ ∀ i, |f i y| ≤ c i) (d : Vec n) :
    ∃ (g : ProjectedIndex f d → Form n) (b : ProjectedIndex f d → ℝ),
      (∀ i, g i d = 0) ∧ ∀ y, y ∈ cylinder V d ↔ ∀ i, |g i y| ≤ b i := by
  let A := {i // f i d ≠ 0}
  let G : A → Form n := fun i => (f i d)⁻¹ • f i
  let B : A → ℝ := fun i => c i / |f i d|
  let g : ProjectedIndex f d → Form n :=
    Sum.elim (fun i => f i) (fun p => G p.1 - G p.2)
  let b : ProjectedIndex f d → ℝ :=
    Sum.elim (fun i => c i) (fun p => B p.1 + B p.2)
  have hG (i : A) (y : Vec n) : G i y = f i y / f i d := by
    simp [G, div_eq_inv_mul]
  refine ⟨g, b, ?_, fun y => ?_⟩
  · rintro (i | ⟨i, j⟩)
    · exact i.property
    · change (G i - G j) d = 0
      rw [LinearMap.sub_apply, hG, hG, div_self i.property, div_self j.property, sub_self]
  have hpair := intervals_iff (fun i : A => f i y / f i d) B
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨h₀, h₁⟩ := (fiber_iff hV z).mp hz
    rintro (i | ⟨i, j⟩)
    · exact h₀ i
    · change |(G i - G j) y| ≤ B i + B j
      rw [LinearMap.sub_apply, hG, hG]
      exact hpair.mp ⟨z, h₁⟩ i j
  intro h
  obtain ⟨z, hz⟩ := hpair.mpr (by
    intro i j
    rw [← hG i, ← hG j, ← LinearMap.sub_apply]
    exact h (.inr (i, j)))
  exact ⟨z, (fiber_iff hV z).mpr ⟨fun i => h (.inl i), hz⟩⟩

/-- Exact membership in V thickened by a segment in direction d.
The cylinder condition handles all comparisons between old bounds.
The remaining inequalities compare those bounds with the new segment. -/
theorem thickened_iff (hV : ∀ y, y ∈ V ↔ ∀ i, |f i y| ≤ c i)
    {R : ℝ} (hR : 0 ≤ R) :
    (∃ z : ℝ, |z| ≤ R ∧ x - z • d ∈ V) ↔
      x ∈ cylinder V d ∧ ∀ i, |f i x| ≤ c i + R * |f i d| := by
  constructor
  · rintro ⟨z, hz, hx⟩
    refine ⟨⟨z, hx⟩, fun i => ?_⟩
    have h := (hV _).mp hx i
    rw [map_sub, map_smul, smul_eq_mul] at h
    calc
      |f i x| ≤ |f i x - z * f i d| + |z * f i d| := by
        simpa using abs_sub_le (f i x) (z * f i d) 0
      _ ≤ _ := add_le_add h (by rw [abs_mul]; gcongr)
  rintro ⟨⟨z, hz⟩, h⟩
  obtain ⟨h₀, h₁⟩ := (fiber_iff hV z).mp hz
  let A := {i // f i d ≠ 0}
  have hr (i : A) : |f i x / f i d| ≤ c i / |f i d| + R := by
    rw [abs_div, div_le_iff₀ (abs_pos.mpr i.property), add_mul,
      div_mul_cancel₀ _ (abs_ne_zero.mpr i.property)]
    exact h i
  obtain ⟨z', hR', hz'⟩ := intervals_bounded hR ⟨z, h₁⟩ hr
  exact ⟨z', hR', (fiber_iff hV z').mpr ⟨h₀, hz'⟩⟩

/-- Include the constant zero in a finite maximum. Subtract its reflection
to obtain a globally odd function, even outside the feasible projection. -/
theorem exists_envelope [Finite ι] (l : ι → Form n) (b : ι → ℝ) (hd : ∀ i, l i d = 0) :
    ∃ P : Vec n → ℝ,
      (∀ x z, P x ≤ z ↔ 0 ≤ z ∧ ∀ i, l i x - b i ≤ z) ∧
      Continuous P ∧
      (∀ x (s : ℝ), P (x + s • d) = P x) ∧
      ∃ a : Finset (Form n × ℝ), ∀ x, ∃ p ∈ a,
        p.1 d = 0 ∧ P x - P (-x) = p.1 x + p.2 := by
  classical
  let := Fintype.ofFinite ι
  let L : Option ι → Form n := (Option.elim · 0 l)
  let B : Option ι → ℝ := (Option.elim · 0 b)
  have hL (i : Option ι) : L i d = 0 := by
    cases i with
    | none => rfl
    | some j => exact hd j
  let T (i : Option ι) (x : Vec n) := L i x - B i
  let P (x : Vec n) := Finset.univ.sup' Finset.univ_nonempty (T · x)
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro x z
    simp [P, Finset.sup'_le_iff, Option.forall, T, L, B]
  · exact Continuous.finset_sup'_apply (f := T) Finset.univ_nonempty
      fun i _ => (L i).continuous_of_finiteDimensional.sub continuous_const
  · intro x s
    simp [P, T, map_add, map_smul, hL]
  let p (ij : Option ι × Option ι) := (L ij.1 + L ij.2, B ij.2 - B ij.1)
  refine ⟨Finset.univ.image p, fun x => ?_⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (T · x)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (T · (-x))
  refine ⟨p (i, j), Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩, ?_, ?_⟩
  · simp [p, hL]
  · unfold P
    rw [hi, hj]
    simp only [T, map_neg, p, LinearMap.add_apply]
    ring

/-- The lower endpoint clamped up to zero minus the reflected lower
endpoint clamped up to zero is the feasible point nearest zero. -/
theorem clamp_spec {κ : Type*} {A B : κ → ℝ} {P Q s : ℝ}
    (hP : ∀ z, P ≤ z ↔ 0 ≤ z ∧ ∀ i, A i ≤ z)
    (hQ : ∀ z, Q ≤ z ↔ 0 ≤ z ∧ ∀ i, B i ≤ z)
    (hA : ∀ i, A i ≤ s) (hB : ∀ i, B i ≤ -s) :
    (∀ i, A i ≤ P - Q) ∧ (∀ i, B i ≤ -(P - Q)) ∧
      |P - Q| + |s - (P - Q)| = |s| := by
  obtain ⟨hp, ha⟩ := (hP P).mp le_rfl
  obtain ⟨hq, hb⟩ := (hQ Q).mp le_rfl
  rcases le_total 0 s with hs | hs
  · have hps := (hP s).mpr ⟨hs, hA⟩
    have heq := le_antisymm ((hQ 0).mpr ⟨le_rfl,
      fun i => (hB i).trans (neg_nonpos.mpr hs)⟩) hq
    rw [heq, sub_zero]
    refine ⟨ha, fun i => (hB i).trans (neg_le_neg hps), ?_⟩
    rw [abs_of_nonneg hp, abs_of_nonneg (sub_nonneg.mpr hps), abs_of_nonneg hs]
    ring
  · have hqs := (hQ (-s)).mpr ⟨neg_nonneg.mpr hs, hB⟩
    have heq := le_antisymm ((hP 0).mpr ⟨le_rfl, fun i => (hA i).trans hs⟩) hp
    rw [heq, zero_sub, neg_neg]
    refine ⟨fun i => (hA i).trans (le_neg.mpr hqs), hb, ?_⟩
    rw [abs_neg, abs_of_nonneg hq, abs_of_nonpos (sub_nonpos.mpr (le_neg.mpr hqs)),
      abs_of_nonpos hs]
    ring

/-- A global extension of the nearest feasible horizontal parameter. -/
structure Selector (B : Set (Vec n)) (a d : Vec n) (β : Vec n → ℝ) : Prop where
  odd : ∀ x, β (-x) = -β x
  inv : ∀ x (s : ℝ), β (x + s • d) = β x
  cont : Continuous β
  pieces : ∃ t : Finset (Form n × ℝ), ∀ x, ∃ p ∈ t, p.1 d = 0 ∧ β x = p.1 x + p.2
  clamp : ∀ x (s : ℝ), x - s • a ∈ B →
    x - β x • a ∈ B ∧ |β x| + |s - β x| = |s|

theorem exists_selector [Finite ι] (hV : ∀ y, y ∈ V ↔ ∀ i, |f i y| ≤ c i)
    (hd : ∀ i, f i d = 0) (a : Vec n) :
    ∃ β, Selector V a d β := by
  let A := {i // f i a ≠ 0}
  let l : A → Form n := fun i => (f i a)⁻¹ • f i
  let b : A → ℝ := fun i => c i / |f i a|
  have hl (i : A) (y : Vec n) : l i y = f i y / f i a := by
    simp [l, div_eq_inv_mul]
  obtain ⟨P, hp, hpc, hpi, hpieces⟩ :=
    exists_envelope l b (d := d) (fun i => by rw [hl, hd]; simp)
  refine ⟨fun x => P x - P (-x), ?_, ?_, ?_, hpieces, ?_⟩
  · intro y
    simp
  · intro y s
    rw [hpi, neg_add, ← neg_smul, hpi]
  · exact hpc.sub (hpc.comp continuous_neg)
  intro y s hs
  obtain ⟨h₀, h₁⟩ := (fiber_iff hV s).mp hs
  have hA (i : A) : l i y - b i ≤ s := by
    rw [hl]
    exact sub_le_comm.mp (abs_le.mp (h₁ i)).2
  have hB (i : A) : l i (-y) - b i ≤ -s := by
    rw [map_neg, hl]
    unfold b
    linarith only [(abs_le.mp (h₁ i)).1]
  obtain ⟨ha, hb, heq⟩ := clamp_spec (hp y) (hp (-y)) hA hB
  refine ⟨(fiber_iff hV _).mpr ⟨h₀, ?_⟩, heq⟩
  intro i
  have ha' := ha i
  have hb' := hb i
  rw [hl] at ha'
  rw [map_neg, hl] at hb'
  unfold b at ha' hb'
  apply abs_le.mpr
  constructor <;> linarith only [ha', hb']

/-- The square of coefficients becomes a diamond in the sum and
half-difference coordinates. -/
theorem mem_pair_iff (V : Set (Vec n)) (u v x : Vec n) :
    x ∈ pair V u v ↔ ∃ s z : ℝ, |z| ≤ 1 - |s| / 2 ∧
      x - s • ((1 / 2 : ℝ) • (u + v)) - z • (u - v) ∈ V := by
  constructor
  · rintro ⟨w, hw, r, ⟨hr₁, hr₂⟩, q, ⟨hq₁, hq₂⟩, rfl⟩
    refine ⟨r + q, (r - q) / 2, ?_, ?_⟩
    · rcases le_total 0 (r + q) with h | h
      · rw [abs_of_nonneg h]
        apply abs_le.mpr
        constructor <;> linarith
      · rw [abs_of_nonpos h]
        apply abs_le.mpr
        constructor <;> linarith
    · convert hw using 1
      module
  rintro ⟨s, z, hz, hw⟩
  obtain ⟨hz₁, hz₂⟩ := abs_le.mp hz
  have hs₁ := le_abs_self s
  have hs₂ := neg_le_abs s
  refine ⟨_, hw, s / 2 + z, ?_, s / 2 - z, ?_, ?_⟩
  · constructor <;> linarith
  · constructor <;> linarith
  · module

variable {a u v : Vec n} {β : Vec n → ℝ}

theorem mem_cylinder_shift_iff (V : Set (Vec n)) (d x : Vec n) (r : ℝ) :
    x + r • d ∈ cylinder V d ↔ x ∈ cylinder V d := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z - r, ?_⟩
    convert hz using 1
    module
  rintro ⟨z, hz⟩
  refine ⟨z + r, ?_⟩
  convert hz using 1
  module

theorem Selector.shift (hβ : Selector (cylinder V d) a d β) (t : ℝ) :
    Selector (cylinder V d) (a + t • d) d β := by
  refine ⟨hβ.odd, hβ.inv, hβ.cont, hβ.pieces, ?_⟩
  intro y s hs
  have mem (r : ℝ) : y - r • (a + t • d) ∈ cylinder V d ↔ y - r • a ∈ cylinder V d := by
    rw [show y - r • (a + t • d) = y - r • a + (-(r * t)) • d by module,
      mem_cylinder_shift_iff]
  obtain ⟨hmem, heq⟩ := hβ.clamp y s ((mem s).mp hs)
  exact ⟨(mem _).mpr hmem, heq⟩

/-- Moving from a feasible parameter s toward zero increases the radius
by exactly half the displacement. Each nonvertical slab costs at most that much. -/
theorem radius_estimate {F A D C s r : ℝ} (hs : |r| + |s - r| = |s|)
    (ha : |A| ≤ |D| / 2) (hx : |F - s * A| ≤ C + (1 - |s| / 2) * |D|) :
    |F - r * A| ≤ C + (1 - |r| / 2) * |D| := by
  calc
    |F - r * A| = |F - s * A + (s - r) * A| := by congr 1; ring
    _ ≤ |F - s * A| + |(s - r) * A| := abs_add_le _ _
    _ ≤ C + (1 - |s| / 2) * |D| + |s - r| * (|D| / 2) := by
      rw [abs_mul]
      exact add_le_add hx (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
    _ = _ := by rw [← hs]; ring

/-- Whenever one value of s works, the selected value works as well. -/
theorem Selector.reduce (hβ : Selector (cylinder V d) a d β)
    (hV : ∀ y, y ∈ V ↔ ∀ i, |f i y| ≤ c i)
    (ha : ∀ i, f i d ≠ 0 → |f i a| ≤ |f i d| / 2)
    {s z : ℝ} (hz : |z| ≤ 1 - |s| / 2) (hx : x - s • a - z • d ∈ V) :
    ∃ r : ℝ, |r| ≤ 1 - |β x| / 2 ∧ x - β x • a - r • d ∈ V := by
  have hs := (abs_nonneg z).trans hz
  obtain ⟨hproj, hbound⟩ := (thickened_iff hV hs).mp ⟨z, hz, hx⟩
  obtain ⟨hmem, heq⟩ := hβ.clamp x s hproj
  have hr : 0 ≤ 1 - |β x| / 2 := by linarith only [hs, heq, abs_nonneg (s - β x)]
  refine (thickened_iff hV hr).mpr ⟨hmem, fun i => ?_⟩
  by_cases hi : f i d = 0
  · obtain ⟨w, hw⟩ := hmem
    simpa [map_sub, hi] using (hV _).mp hw i
  have h := hbound i
  rw [map_sub, map_smul, smul_eq_mul] at h ⊢
  exact radius_estimate heq (ha i hi) h

/-- An exact description of every fiber of the moved pair. -/
theorem Selector.mem_pair_iff (hβ : Selector (cylinder V d) a d β)
    (hV : ∀ y, y ∈ V ↔ ∀ i, |f i y| ≤ c i)
    (ha : ∀ i, f i d ≠ 0 → |f i a| ≤ |f i d| / 2)
    (hm : (1 / 2 : ℝ) • (u + v) = a) (hd : u - v = d) (x : Vec n) :
    x ∈ pair V u v ↔ ∃ r : ℝ, |r| ≤ 1 - |β x| / 2 ∧ x - β x • a - r • d ∈ V := by
  rw [Chords.mem_pair_iff, hm, hd]
  constructor
  · rintro ⟨s, z, hz, hx⟩
    exact hβ.reduce hV ha hz hx
  · exact fun h => ⟨β x, h⟩

/-- Both descriptions use the same selected parameter and the same
vertical remainder. This gives equality of sets, including at ties. -/
theorem Selector.shear_pair (hβ : Selector (cylinder V d) a d β)
    (hV : ∀ y, y ∈ V ↔ ∀ i, |f i y| ≤ c i)
    (hm : (1 / 2 : ℝ) • (u + v) = a) (hd : u - v = d)
    (ha : ∀ i, f i d ≠ 0 → |f i a| ≤ |f i d| / 2)
    (t : ℝ) (ht : ∀ i, f i d ≠ 0 → |f i (a + t • d)| ≤ |f i d| / 2) :
    shear d β t '' pair V u v = pair V (u + t • d) (v + t • d) := by
  have hm' : (1 / 2 : ℝ) • (u + t • d + (v + t • d)) = a + t • d := by
    rw [← hm]
    module
  have hd' : u + t • d - (v + t • d) = d := by rw [add_sub_add_right_eq_sub, hd]
  have mem (y : Vec n) :
      shear d β t y ∈ pair V (u + t • d) (v + t • d) ↔ y ∈ pair V u v := by
    rw [(hβ.shift t).mem_pair_iff hV ht hm' hd', hβ.mem_pair_iff hV ha hm hd]
    unfold shear
    rw [hβ.inv, show y + (t * β y) • d - β y • (a + t • d) = y - β y • a by module]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem x).mpr hx
  intro hy
  have heq : shear d β t (shear d β (-t) y) = y := by
    unfold shear
    rw [hβ.inv]
    module
  refine ⟨_, (mem _).mp ?_, heq⟩
  rwa [heq]

/-- A symmetric slab intersection with interior contains a neighborhood
of the origin, including when some input bounds are zero. -/
theorem zero_mem_interior (hV : ∀ y, y ∈ V ↔ ∀ i, |f i y| ≤ c i)
    (hint : (interior V).Nonempty) : (0 : Vec n) ∈ interior V := by
  obtain ⟨y, hy⟩ := hint
  have hp : Tendsto (fun z : Vec n => y + z) (𝓝 0) (𝓝 y) := by
    have h : Continuous (fun z : Vec n => y + z) := by fun_prop
    exact h.tendsto' 0 y (add_zero y)
  have hm : Tendsto (fun z : Vec n => y - z) (𝓝 0) (𝓝 y) := by
    have h : Continuous (fun z : Vec n => y - z) := by fun_prop
    exact h.tendsto' 0 y (sub_zero y)
  apply mem_interior_iff_mem_nhds.mpr
  rw [mem_interior_iff_mem_nhds] at hy
  filter_upwards [hp.eventually_mem hy, hm.eventually_mem hy] with z hz₁ hz₂
  apply (hV z).mpr
  intro i
  have h₁ := (hV _).mp hz₁ i
  have h₂ := (hV _).mp hz₂ i
  rw [map_add, abs_le] at h₁
  rw [map_sub, abs_le] at h₂
  rw [abs_le]
  constructor <;> linarith

theorem Selector.zero (hβ : Selector V a d β) (hint : (0 : Vec n) ∈ interior V) :
    ∀ᶠ y in 𝓝 (0 : Vec n), β y = 0 := by
  filter_upwards [mem_interior_iff_mem_nhds.mp hint] with y hy
  have h := (hβ.clamp y 0 (by simpa)).2
  rw [abs_zero] at h
  exact abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (0 - β y)]) (abs_nonneg _))

/-- With the vertical segment already available in the pair, interior
of the projected cylinder suffices. -/
theorem pair_interior [Finite ι] (hV : ∀ y, y ∈ V ↔ ∀ i, |f i y| ≤ c i)
    (hB : (0 : Vec n) ∈ interior (cylinder V (u - v))) :
    (0 : Vec n) ∈ interior (pair V u v) := by
  let d := u - v
  obtain ⟨z, hz⟩ := interior_subset hB
  have hev : ∀ᶠ y in 𝓝 (0 : Vec n), ∀ i, f i d ≠ 0 → |f i y| ≤ c i + 1 * |f i d| := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : f i d = 0
    · simp [hi]
    have hc := (abs_nonneg _).trans ((hV _).mp hz i)
    have ht : |f i 0| < c i + 1 * |f i d| := by
      rw [map_zero, abs_zero, one_mul]
      exact add_pos_of_nonneg_of_pos hc (abs_pos.mpr hi)
    filter_upwards [((f i).continuous_of_finiteDimensional.abs.tendsto 0).eventually
      (gt_mem_nhds ht)] with y hy
    exact fun _ => le_of_lt hy
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [mem_interior_iff_mem_nhds.mp hB, hev] with y hy h
  have hb : ∀ i, |f i y| ≤ c i + 1 * |f i d| := by
    intro i
    by_cases hi : f i d = 0
    · obtain ⟨w, hw⟩ := (show y ∈ cylinder V d from hy)
      simpa [map_sub, hi] using (hV _).mp hw i
    exact h i hi
  obtain ⟨r, hr, hw⟩ := (thickened_iff hV zero_le_one).mpr ⟨hy, hb⟩
  exact (mem_pair_iff V u v y).mpr ⟨0, r, by simpa using hr, by simpa using hw⟩

theorem convex_pair (hcv : Convex ℝ V) (u v : Vec n) : Convex ℝ (pair V u v) := by
  have hi : Convex ℝ (Icc (-1 : ℝ) 1) := convex_Icc _ _
  rintro _ ⟨w, hw, r, hr, s, hs, rfl⟩ _ ⟨z, hz, p, hp, q, hq, rfl⟩ a b ha hb hab
  refine ⟨_, hcv hw hz ha hb hab, _, hi hr hp ha hb hab, _, hi hs hq ha hb hab, ?_⟩
  simp only [smul_eq_mul]
  module

/-- A linear functional equal to one on both generators is constant
along d. The outer corner over its maximum cannot project into V. -/
theorem exists_outside (hcompact : IsCompact V) (hne : V.Nonempty)
    (huv : LinearIndependent ℝ ![u, v]) :
    ∃ y ∈ pair V u v, y ∉ cylinder V (u - v) := by
  obtain ⟨g, hg⟩ := Module.exists_dual_forall_apply_eq_one huv.linearIndepOn_univ
  have hu : g u = 1 := hg 0 (mem_univ _)
  have hv : g v = 1 := hg 1 (mem_univ _)
  obtain ⟨w, hw, hmax⟩ := hcompact.exists_isMaxOn hne
    g.continuous_of_finiteDimensional.continuousOn
  have hi : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨w + u + v, ⟨w, hw, 1, hi, 1, hi, by simp⟩, ?_⟩
  rintro ⟨z, hz⟩
  have h : g (w + u + v - z • (u - v)) ≤ g w := hmax hz
  simp [map_add, map_sub, hu, hv] at h
  linarith

/-- Nontriviality persists into the interior by continuity and convexity. -/
theorem Selector.moves (hβ : Selector (cylinder V (u - v)) ((1 / 2 : ℝ) • (u + v)) (u - v) β)
    (hcompact : IsCompact V) (hcv : Convex ℝ V) (hne : V.Nonempty)
    (huv : LinearIndependent ℝ ![u, v]) (hint : (interior (pair V u v)).Nonempty) :
    ∃ y ∈ interior (pair V u v), β y ≠ 0 := by
  obtain ⟨y, hy, hout⟩ := exists_outside hcompact hne huv
  obtain ⟨s, z, _, hw⟩ := (Chords.mem_pair_iff V u v y).mp hy
  have hne' : β y ≠ 0 := by
    intro heq
    have h := (hβ.clamp y s ⟨z, hw⟩).1
    rw [heq, zero_smul, sub_zero] at h
    exact hout h
  by_contra! h
  have hsub : interior (pair V u v) ⊆ {x | β x = 0} := h
  have hcl := closure_minimal hsub (isClosed_eq hβ.cont continuous_const)
  rw [(convex_pair hcv u v).closure_interior_eq_closure_of_nonempty_interior hint] at hcl
  exact hne' (hcl (subset_closure hy))

theorem slope_at_zero {f : Form n} (h : f u * f v < 0) :
    |f ((1 / 2 : ℝ) • (u + v))| ≤ |f (u - v)| / 2 := by
  rw [map_smul, smul_eq_mul, map_add, map_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hs : |f u + f v| ≤ |f u - f v| := by
    rw [← sq_le_sq]
    nlinarith
  linarith

open scoped Pointwise

theorem cylinder_eq_add_span (V : Set (Vec n)) (d : Vec n) :
    cylinder V d = V + (Submodule.span ℝ {d} : Set (Vec n)) := by
  ext y
  rw [Set.mem_add]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, z • d, Submodule.mem_span_singleton.mpr ⟨z, rfl⟩, sub_add_cancel _ _⟩
  rintro ⟨x, hx, w, hw, rfl⟩
  obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨z, by simpa using hx⟩

/-- In particular, a hyperplane spanned by V and transverse to d
satisfies the interior hypothesis of the shear theorem. -/
theorem interior_add_span_of_span_eq_top (hcv : Convex ℝ V) (h₀ : (0 : Vec n) ∈ V)
    (hspan : Submodule.span ℝ V ⊔ Submodule.span ℝ {d} = ⊤) :
    (interior (V + (Submodule.span ℝ {d} : Set (Vec n)))).Nonempty := by
  let D := Submodule.span ℝ {d}
  have hV : V ⊆ V + (D : Set (Vec n)) := Set.subset_add_left V D.zero_mem
  have hD : (D : Set (Vec n)) ⊆ V + (D : Set (Vec n)) := Set.subset_add_right _ h₀
  rw [(hcv.add D.convex).interior_nonempty_iff_affineSpan_eq_top,
    affineSpan_eq_span_of_zero_mem (subset_affineSpan ℝ _ (hV h₀)), Submodule.toAffineSubspace_eq_top]
  apply top_unique
  rw [← hspan]
  exact sup_le (Submodule.span_mono hV) (fun _ hx => Submodule.subset_span (hD hx))

end Chords

open scoped Pointwise

/-- The geometric part of Lemma 2.1. The presentation can include
zero-width slabs. Symmetry follows from the absolute values. Interior
is required only after projecting along the chord direction. -/
theorem exists_shear_pair_indexed {ι : Type*} [Finite ι]
    {V : Set (Vec n)} {u v : Vec n} {f : ι → Vec n →ₗ[ℝ] ℝ} {c : ι → ℝ}
    (hcompact : IsCompact V) (hcv : Convex ℝ V)
    (hV : ∀ y, y ∈ V ↔ ∀ i, |f i y| ≤ c i)
    (huv : LinearIndependent ℝ ![u, v])
    (hint : (interior (V + (Submodule.span ℝ {u - v} : Set (Vec n)))).Nonempty)
    (hsign : ∀ i, f i (u - v) ≠ 0 → f i u * f i v < 0) :
    ∃ β, Speed (pair V u v) (u - v) β ∧
      ∀ t : ℝ, (∀ i, f i (u - v) ≠ 0 →
        |f i ((1 / 2 : ℝ) • (u + v) + t • (u - v))| ≤ |f i (u - v)| / 2) →
      shear (u - v) β t '' pair V u v =
        pair V (u + t • (u - v)) (v + t • (u - v)) := by
  rw [← Chords.cylinder_eq_add_span] at hint
  obtain ⟨g, b, hgd, hg⟩ := Chords.cylinder_slabs hV (u - v)
  obtain ⟨β, hβ⟩ := Chords.exists_selector hg hgd ((1 / 2 : ℝ) • (u + v))
  have h₀ := Chords.zero_mem_interior hg hint
  have hfull := Chords.pair_interior hV h₀
  have hne : V.Nonempty := by
    obtain ⟨z, hz⟩ := interior_subset h₀
    exact ⟨_, hz⟩
  have hd : u - v ≠ 0 := sub_ne_zero.mpr (by
    intro heq
    have h : (0 : Fin 2) = 1 := huv.injective (show ![u, v] 0 = ![u, v] 1 from heq)
    exact zero_ne_one h)
  refine ⟨β, ⟨hd, hβ.odd, hβ.inv, hβ.cont, hβ.pieces, hβ.zero h₀,
    hβ.moves hcompact hcv hne huv ⟨0, hfull⟩⟩, ?_⟩
  exact hβ.shear_pair hV rfl rfl fun i hi => Chords.slope_at_zero (hsign i hi)

/-- Finset version of the geometric shear. Only constraints with nonzero
evaluation on the chord direction restrict t. -/
theorem exists_shear_pair {V : Set (Vec n)} {u v : Vec n}
    {F : Finset (Vec n →ₗ[ℝ] ℝ)} {c : (Vec n →ₗ[ℝ] ℝ) → ℝ}
    (hcompact : IsCompact V) (hcv : Convex ℝ V)
    (hV : ∀ y, y ∈ V ↔ ∀ f ∈ F, |f y| ≤ c f)
    (huv : LinearIndependent ℝ ![u, v])
    (hint : (interior (V + (Submodule.span ℝ {u - v} : Set (Vec n)))).Nonempty)
    (hsign : ∀ f ∈ F, f (u - v) ≠ 0 → f u * f v < 0) :
    ∃ β, Speed (pair V u v) (u - v) β ∧
      ∀ t : ℝ, (∀ f ∈ F, f (u - v) ≠ 0 →
        |f ((1 / 2 : ℝ) • (u + v) + t • (u - v))| ≤ |f (u - v)| / 2) →
      shear (u - v) β t '' pair V u v =
        pair V (u + t • (u - v)) (v + t • (u - v)) := by
  obtain ⟨β, hβ, hmove⟩ := exists_shear_pair_indexed
    (f := fun i : F => i.val) (c := fun i : F => c i) hcompact hcv
    (fun y => by rw [hV]; exact ⟨fun h i => h i i.property, fun h f hf => h ⟨f, hf⟩⟩)
    huv hint (fun i => hsign i i.property)
  exact ⟨β, hβ, fun t ht => hmove t fun i => ht i i.property⟩

end Zonotope
