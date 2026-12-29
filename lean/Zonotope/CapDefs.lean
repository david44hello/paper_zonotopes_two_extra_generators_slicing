-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

namespace Cap
variable {n : ℕ}

def half (K : Set (Vec n)) (z d : Vec n) : ℝ :=
  volume.real (polarAt K z ∩ {u | 0 ≤ dotProduct u d})

def support (K : Set (Vec n)) (z u : Vec n) : ℝ :=
  sSup ((fun x => dotProduct u (x-z)) '' K)

def fraction (K : Set (Vec n)) (z d : Vec n) : ℝ :=
  half K z d / (half K z d + half K z (-d))

def linePoint (z d : Vec n) (t : ℝ) := z + t • d

/-- The half-volume fraction at the two ends of a chord is defined by its limits. -/
def Bracket (K : Set (Vec n)) (z d : Vec n) : Prop :=
  ∃ l r : ℝ, ∃ F : ℝ → ℝ, l < 0 ∧ 0 < r ∧ ContinuousOn F (Icc l r) ∧
    F l = 0 ∧ F r = 1 ∧
    ∀ t ∈ Ioo l r, linePoint z d t ∈ interior K ∧
      F t = fraction K (linePoint z d t) d ∧ 0 < F t ∧ F t < 1

def Regular (K : Set (Vec n)) : Prop := IsCompact K ∧ Convex ℝ K

def HalfFacts (n : ℕ) : Prop :=
  ∀ {K : Set (Vec n)} {z d : Vec n}, Regular K → z ∈ interior K → d ≠ 0 →
    0 < half K z d ∧ volume.real (polarAt K z) = half K z d + half K z (-d) ∧
    ContinuousAt (fun y => half K y d) z

def GrowthAtEnd (n : ℕ) : Prop :=
  ∀ {K : Set (Vec n)} {z d : Vec n} {r : ℝ}, Regular K → z ∈ interior K → d ≠ 0 →
    0 < r → (∀ t ∈ Ioo 0 r, linePoint z d t ∈ interior K) →
    linePoint z d r ∈ K → linePoint z d r ∉ interior K →
    Tendsto (fun t => half K (linePoint z d t) d) (𝓝[<] r) atTop

def HalfComparison (n : ℕ) : Prop :=
  ∀ {K L M : Set (Vec n)} {x y z d : Vec n} {a b : ℝ},
    Regular K → Regular L → Regular M → x ∈ interior K → y ∈ interior L →
    z ∈ interior M → d ≠ 0 → 0 < a → 0 < b → a+b = 1 →
    (∀ u v, dotProduct u d = 1 → dotProduct v d = 1 →
      support M z (a • u + b • v) ≤ a * support K x u + b * support L y v) →
    (half M z d)⁻¹ ≤ a * (half K x d)⁻¹ + b * (half L y d)⁻¹

def ShadowGeometry (n : ℕ) : Prop :=
  ∀ {S : Set (Vec n)} {α : Vec n → ℝ} {d : Vec n} {s t a b : ℝ},
    Bornology.IsBounded S → Bornology.IsBounded (α '' S) → d ≠ 0 →
    0 < a → 0 < b → a+b = 1 →
    let K := shadow S α d s
    let L := shadow S α d t
    let M := shadow S α d (a*s+b*t)
    (interior K).Nonempty → (interior L).Nonempty → (interior M).Nonempty →
    Regular K ∧ Regular L ∧ Regular M ∧
    ∀ z ∈ interior M, ∃ x ∈ interior K, ∃ y ∈ interior L,
      ∀ r q : ℝ, a*r+b*q = 0 → ∀ u v, dotProduct u d = dotProduct v d →
        support M z (a • u + b • v) ≤
        a * support K (linePoint x d r) u + b * support L (linePoint y d q) v

end Cap

end Zonotope
