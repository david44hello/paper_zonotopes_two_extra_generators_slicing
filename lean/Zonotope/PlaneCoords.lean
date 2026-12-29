-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.PairSlide
public import Zonotope.Paths

@[expose] public section
noncomputable section

open Set
open scoped Pointwise
namespace Zonotope

namespace Plane

variable {n m : ℕ} {P : Set (Vec n)} {e g x : Vec n} {f : Vec n →ₗ[ℝ] ℝ}
  {U : Submodule ℝ (Vec n)} {a : Fin m → Vec n}

/-- An affine coordinate on the directions of the plane other than the attaching line. -/
def ray (e g : Vec n) (s : ℝ) := g + s • e

structure Coords (P : Set (Vec n)) (e g : Vec n) (f : Vec n →ₗ[ℝ] ℝ) : Prop where
  base : BasePoly P
  ne : e ≠ 0
  ker : ambient P = LinearMap.ker f
  fe : f e = 0
  fg : f g ≠ 0

theorem coordinates (h : Attached P e 1 U a) :
    ∃ g f, Coords P e g f ∧ U = line g ⊔ line e := by
  have hE : line e ≤ U := h.meet ▸ inf_le_left
  have hW : line e ≤ ambient P := h.meet ▸ inf_le_right
  have h₁ : Module.finrank ℝ (line e) = 1 := finrank_span_singleton h.ne
  have h₂ := h.dim
  obtain ⟨g, hg, hge⟩ : ∃ g ∈ U, g ∉ line e := by
    by_contra! hn
    have heq : U = line e := le_antisymm (fun _ hx => hn _ hx) hE
    rw [heq, h₁] at h₂
    omega
  have hug : line g ≤ U := (Submodule.span_singleton_le_iff_mem _ _).mpr hg
  have hu : U = line g ⊔ line e := by
    have hlt : line e < line g ⊔ line e := by
      refine lt_of_le_not_ge le_sup_right fun hle => hge ?_
      exact (Submodule.span_singleton_le_iff_mem _ _).mp (le_trans le_sup_left hle)
    have hdim := Submodule.finrank_lt_finrank_of_lt hlt
    have hle := sup_le hug hE
    by_contra hn
    have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle (Ne.symm hn))
    omega
  have hgw : g ∉ ambient P := fun hw => hge (h.meet ▸ (show g ∈ U ⊓ ambient P from ⟨hg, hw⟩))
  obtain ⟨f, hfg, hzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hgw inferInstance
  have hle : ambient P ≤ LinearMap.ker f := by
    intro y hy
    have hy' : f y ∈ (ambient P).map f := ⟨y, hy, rfl⟩
    rw [hzero, Submodule.mem_bot] at hy'
    exact LinearMap.mem_ker.mpr hy'
  have ht : line g ⊔ ambient P = ⊤ := by
    simpa only [hu, sup_assoc, sup_eq_right.mpr hW] using h.total
  have heq : ambient P = LinearMap.ker f := by
    refine le_antisymm hle fun y hy => ?_
    obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp (show y ∈ line g ⊔ ambient P by simp [ht])
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [LinearMap.mem_ker, map_add, map_smul, smul_eq_mul, LinearMap.mem_ker.mp (hle hw),
      add_zero] at hy
    rw [(mul_eq_zero.mp hy).resolve_right hfg, zero_smul, zero_add]
    exact hw
  exact ⟨g, f, ⟨h.base, h.ne, heq,
    LinearMap.mem_ker.mp (hle (hW (Submodule.mem_span_singleton_self e))), hfg⟩, hu⟩

theorem ray_mem (e g : Vec n) (s : ℝ) : ray e g s ∈ line g ⊔ line e :=
  Submodule.mem_sup.mpr ⟨g, Submodule.mem_span_singleton_self g,
    s • e, Submodule.mem_span_singleton.mpr ⟨s, rfl⟩, rfl⟩

theorem decompose (hx : x ∈ line g ⊔ line e) :
    (∃ c : ℝ, x = c • e) ∨ ∃ (s c : ℝ), c ≠ 0 ∧ x = c • ray e g s := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hz
  by_cases ha : a = 0
  · exact Or.inl ⟨b, by simp [ha]⟩
  exact Or.inr ⟨b / a, a, ha, by rw [ray, smul_add, smul_smul, mul_div_cancel₀ _ ha]⟩

theorem Coords.eval (h : Coords P e g f) (s : ℝ) : f (ray e g s) = f g := by
  simp [ray, h.fe]

theorem Coords.ray_ne (h : Coords P e g f) (s : ℝ) : ray e g s ≠ 0 :=
  fun hz => h.fg (by rw [← h.eval s, hz, map_zero])

theorem Coords.out (h : Coords P e g f) (s : ℝ) : line (ray e g s) ≠ line e := by
  intro heq
  have hm : ray e g s ∈ line e := heq ▸ Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
  exact h.fg (by rw [← h.eval s, ← hc, map_smul, h.fe, smul_zero])

theorem Coords.inj (h : Coords P e g f) : Function.Injective (fun s => line (ray e g s)) := by
  intro s t heq
  change line (ray e g s) = line (ray e g t) at heq
  have hm : ray e g s ∈ line (ray e g t) := heq ▸ Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
  have he := congrArg f hc
  rw [map_smul, smul_eq_mul, h.eval, h.eval] at he
  have hc1 : c = 1 := mul_right_cancel₀ h.fg (he.trans (one_mul _).symm)
  rw [hc1, one_smul, ray, ray] at hc
  exact smul_left_injective ℝ h.ne (add_left_cancel hc.symm)

end Plane
end Zonotope
