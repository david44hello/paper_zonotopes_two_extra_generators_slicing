-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.PairSlide
public import Zonotope.Paths
public import Zonotope.Initial
public import Zonotope.Pivot

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

open scoped Pointwise
variable {n p : ℕ}

def axis {m : ℕ} (i : Fin m) : Vec m := Pi.single i 1

/-- Coordinates on the attached space, with the shared direction at index zero. -/
structure Chart (P : Set (Vec n)) (e : Vec n) (A : Vec (p+1) →ₗ[ℝ] Vec n) : Prop where
  base : BasePoly P
  injective : Function.Injective A
  first : A (axis 0) = e
  meet : LinearMap.range A ⊓ ambient P = line e
  total : LinearMap.range A ⊔ ambient P = ⊤

def ordinary (A : Vec (p+1) →ₗ[ℝ] Vec n) (i : Fin p) := A (axis i.succ)

def block (P : Set (Vec n)) (A : Vec (p+1) →ₗ[ℝ] Vec n) (u v : Vec (p+1)) :=
  pair (P + zone (ordinary A)) (A u) (A v)

/-- A possible empty slot is represented by zero, before any slide. -/
def BlockClaim (n p : ℕ) : Prop :=
  ∀ {P : Set (Vec n)} {e : Vec n} {A : Vec (p+1) →ₗ[ℝ] Vec n}, Chart P e A →
    ∀ u v : Vec (p+1), Tree (Returns P e p) (2*p) (block P A u v)

def OrdinaryClaim (n p : ℕ) : Prop :=
  ∀ {P : Set (Vec n)} {e : Vec n} {A : Vec (p+1) →ₗ[ℝ] Vec n}, Chart P e A →
    ∀ u v : Vec (p+1), (∃ i : Fin p, u i.succ = 0) →
      Tree (Returns P e p) (2*(p-1)+1) (block P A u v)

def DistinguishedClaim (n p : ℕ) : Prop :=
  ∀ {P : Set (Vec n)} {e : Vec n} {A : Vec (p+1) →ₗ[ℝ] Vec n}, Chart P e A →
    ∀ u v : Vec (p+1), u 0 = 0 →
      Tree (Returns P e p) (2*(p-1)+1) (block P A u v)

def CompressClaim (n : ℕ) : Prop :=
  ∀ {m : ℕ} (a : Fin m → Vec n), ∃ k, ∃ b : Fin k → Vec n,
    k = (linesOf a).ncard ∧ zone a = zone b ∧ linesOf a = linesOf b

def StripClaim (n : ℕ) : Prop :=
  ∀ {m : ℕ} (a : Fin m → Vec n) (e : Vec n), e ≠ 0 →
    ∃ t : ℝ, 0 ≤ t ∧ ∃ k, ∃ b : Fin k → Vec n, k = outside e a ∧
      zone a = seg (t • e) + zone b ∧ linesOf b = linesOf a \ {line e}

end Zonotope
