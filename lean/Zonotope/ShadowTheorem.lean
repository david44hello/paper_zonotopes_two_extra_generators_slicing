-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Meyer
public import Zonotope.Balance
public import Zonotope.HalfBasic
public import Zonotope.HalfEnd
public import Zonotope.HalfRatio
public import Zonotope.HalfSlice
public import Zonotope.ShadowGraph

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

/-- The polar volume theorem of Meyer and Reisner for bounded starting points
and bounded speeds in a unit direction, with interior at every time.
Along a chord parallel to the motion and passing through an interior point,
the forward fraction of polar volume extends continuously to the chord
endpoints with values zero and one. Match the fractions at the two endpoint
times before adding the estimates for the two halves. -/
theorem meyer_reisner : Published.MeyerReisner := by
  refine Cap.assemble Cap.half_facts Cap.half_comparison (@Cap.add_halves) ?_ Cap.shadow_geometry
  intro n K L x y d a b hK hL hx hy hd ha hb
  exact Cap.balance
    (Cap.bracket_of_growth (Cap.half_facts n) (Cap.growth_at_end n) hK hx hd)
    (Cap.bracket_of_growth (Cap.half_facts n) (Cap.growth_at_end n) hL hy hd) ha hb

end Zonotope
