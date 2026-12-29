-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

variable {n : ℕ}

/-- Support norm of the centroid body. -/
def supp (E : LawNorm) (K : Set (Vec n)) (u : Vec n) :=
  evalNorm E K (fun x => dotProduct u x)

def DirectConvex (E : LawNorm) (K : Set (Vec n)) (d : Vec n) (β : Vec n → ℝ) (l r : ℝ) : Prop :=
  ConvexOn ℝ (Icc l r) (fun t => volume.real (centroid E (shear d β t '' K)))

def DirectStrict (E : LawNorm) (K : Set (Vec n)) (d : Vec n) (β : Vec n → ℝ) (l r : ℝ) : Prop :=
  StrictConvexOn ℝ (Icc l r) (fun t => volume.real (centroid E (shear d β t '' K)))

def DualConvex (E : LawNorm) (K : Set (Vec n)) (d : Vec n) (β : Vec n → ℝ) (l r : ℝ) : Prop :=
  ConvexOn ℝ (Icc l r) (fun t => (volume.real (polarAt (centroid E (shear d β t '' K)) 0))⁻¹)

def DualStrict (E : LawNorm) (K : Set (Vec n)) (d : Vec n) (β : Vec n → ℝ) (l r : ℝ) : Prop :=
  StrictConvexOn ℝ (Icc l r) (fun t => (volume.real (polarAt (centroid E (shear d β t '' K)) 0))⁻¹)

end Zonotope
