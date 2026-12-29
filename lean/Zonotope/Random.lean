-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.Basic
public import Zonotope.Sharp
public import Zonotope.RankTuple
public import Zonotope.Paths
public import Zonotope.Maps
public import Zonotope.Shadow
public import Zonotope.Witness
public import Zonotope.Volumes
public import Zonotope.Reciprocal
public import Zonotope.RandomJoint
public import Zonotope.RandomScalar

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

variable {n D : ℕ} {K : Set (Vec n)}

/-- Theorem 5.1 under finite reduction. The same sample determines all minors,
direct volumes and reciprocal polar volumes. -/
theorem random_of_tree (hMR : Published.MeyerReisner) (hn : 1 ≤ n) (h : Reduces D K) :
    JointComparison K ∧ ScalarComparison K volume.real ∧ ScalarComparison K reciprocal :=
  ⟨joint_of_tree hMR hn h, volume_rigidity_of_tree hn h,
    (Random.reciprocal_factor hMR hn).scalar hn h⟩

end Zonotope
