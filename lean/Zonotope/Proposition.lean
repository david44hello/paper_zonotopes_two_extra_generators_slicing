-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Plane
public import Zonotope.Distinguished
public import Zonotope.Attachment

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

/-- The full two-extra-generator induction with a specified attachment line. -/
theorem attachment (n : ℕ) : ∀ p : ℕ, AttachClaim n p :=
  assemble_attachment (plane_claim n) (fun _ hp => distinguished_claim hp)

/-- Proposition 3.1. Attach a space U of dimension p+1 to the span of a compact
origin-symmetric base polytope along a line. Together they span the ambient space.
The line and the attached generators span U. With at most p+2 directions outside
the line the depth bound is 2p. For p=1 any finite number m of outside directions
is allowed with bound m−1. -/
theorem proposition_3_1 (n p : ℕ) : AttachClaim n p ∧ PlaneClaim n := by
  exact ⟨attachment n p,plane_claim n⟩

end Zonotope
