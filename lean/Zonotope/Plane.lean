-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.PlaneSlide

@[expose] public section
noncomputable section

open Set
open scoped Pointwise
namespace Zonotope

namespace Plane

variable {n : ℕ} {P K : Set (Vec n)} {e g : Vec n} {f : Vec n →ₗ[ℝ] ℝ}
  {S : Finset ℝ}

/-- Induct on the available slide depth. Each child replaces two slopes by at
most one. The slide supplies interior again, so no rank hypothesis on the
new list of generators is needed. -/
theorem reduce (hc : Coords P e g f) (D : ℕ) (hb : Body K) (hp : Packed P e g S K)
    (hsize : S.card ≤ D + 1) : Tree (Returns P e 1) D K := by
  induction D generalizing K S with
  | zero => exact Tree.leaf hb (hp.terminal hsize)
  | succ D ih =>
    by_cases hsmall : S.card ≤ 1
    · exact Tree.leaf hb (hp.terminal hsmall)
    obtain ⟨t, w, hw, rfl⟩ := hp
    obtain ⟨T, u, v, hcard, hwT, ho, heq⟩ := choose_pair P e g t hw (lt_of_not_ge hsmall)
    rw [heq]
    obtain ⟨β, l, r, hs, hm, hend⟩ := ho.slide hc hwT t
    have hpT : Packed P e g T (pile P e g t w T) := ⟨t, w, hwT, rfl⟩
    have edge (z : ℝ) (hz : z ∈ Icc l r) (he : z ∈ ({l, r} : Set ℝ)) :
        Tree (Returns P e 1) D (shear (u - v) β z '' pair (pile P e g t w T) u v) := by
      obtain ⟨F, hF, hd, hzero⟩ := hend z he
      obtain ⟨R, hpR, hR⟩ := ho.endpoint hpT hF hd z hzero
      have hbody := hs.body z hz
      rw [hm z hz] at hbody ⊢
      exact ih hbody hpR (by omega)
    have hlr := (hs.left.trans hs.right).le
    exact Tree.node hs (edge l ⟨le_rfl, hlr⟩ (by simp)) (edge r ⟨hlr, le_rfl⟩ (by simp))

end Plane

/-- Proposition 3.1 for a plane attached along a line, with no bound on the
number of generators. Each branch uses at most `outside e a - 1` slides. -/
theorem plane_claim (n : ℕ) : PlaneClaim n := by
  intro m P e U a h
  obtain ⟨g, f, hc, hu⟩ := Plane.coordinates h
  have ha (i : Fin m) : a i ∈ line g ⊔ line e := by
    rw [← hu, ← h.cover]
    exact (show ambient (range a) ≤ line e ⊔ ambient (range a) from le_sup_right)
      (Submodule.subset_span (Set.mem_range_self i))
  obtain ⟨S, hp, hcard⟩ := Plane.packed_count hc a ha
  exact Plane.reduce hc _ (Plane.initial_body h hp) hp (by omega)

end Zonotope
