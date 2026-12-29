-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

abbrev Frame (n : ℕ) := Module.Basis (Fin n) ℝ (Vec n)

variable {n : ℕ}

def core (b : Frame n) (u v : Vec n) := pair (zone b) u v

/-- Preserve padding zeros in the first movement. -/
def First (b : Frame n) (u v : Vec n) : Prop :=
  Parallel (core b u v) ∨
    ∃ (d : Vec n) (β : Vec n → ℝ) (l r : ℝ)
      (B : ℝ → Fin n → Vec n) (U V : ℝ → Vec n),
      Slide (core b u v) d β l r ∧
      ContinuousAt B 0 ∧ ContinuousAt U 0 ∧ ContinuousAt V 0 ∧
      B 0 = b ∧ U 0 = u ∧ V 0 = v ∧
      ∀ t ∈ Icc l r, (u = 0 → U t = 0) ∧ (v = 0 → V t = 0) ∧
        pair (zone (B t)) (U t) (V t) = shear d β t '' core b u v

def active (b : Frame n) (u v : Vec n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => b.coord i u ≠ 0 ∨ b.coord i v ≠ 0)

def Cost (b : Frame n) (u v : Vec n) (D : ℕ) : Prop :=
  Reduces D (core b u v) ∧ First b u v

end Zonotope
