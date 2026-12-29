-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

namespace Goals

def main : Prop :=
  ∀ {n m : ℕ}, 1 ≤ n → m ≤ n+2 → ∀ a : Fin m → Vec n, Spanning a → MainClaim a

def transport : Prop :=
  ∀ {n m : ℕ}, 1 ≤ n → m ≤ n+2 → ∀ a : Fin m → Vec n, Spanning a →
  cov (zone a) = 1 → ∀ {ι : Type} [Fintype ι] {w : ι → ℝ} {T : ι → Vec n ≃ₜ Vec n},
  Maps (zone a) w T → CouplingBound (zone a) T

def reduction : Prop :=
  ∀ {n m : ℕ}, 1 ≤ n → m ≤ n+2 → ∀ a : Fin m → Vec n, Spanning a →
    Reduces (2*(n-1)) (zone a) ∧ Lift a

def trees : Prop :=
  ∀ {n k : ℕ}, 1 ≤ n → ∀ J : Joined n k, J.valid →
    (∀ i, J.counted i ∨ Module.finrank ℝ (J.space i) = 2) →
    (∃ D, Reduces D J.total) ∧ ((∀ i, J.counted i) → Reduces (2*(n-1)) J.total)

end Goals

end Zonotope
