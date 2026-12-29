-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {n m : ℕ}

def cube (n : ℕ) : Set (Vec n) := Icc (fun _ => -(1/2)) (fun _ => 1/2)
def box (n : ℕ) : Set (Vec n) := Icc (fun _ => -1) (fun _ => 1)
def zone (a : Fin m → Vec n) : Set (Vec n) :=
  (fun c : Vec m => ∑ i, c i • a i) '' box m
def Spanning (a : Fin m → Vec n) : Prop := Submodule.span ℝ (range a) = ⊤
def Parallel (K : Set (Vec n)) : Prop := ∃ A : Vec n ≃ₗ[ℝ] Vec n, K = A '' cube n
structure Body (K : Set (Vec n)) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  symm : ∀ x, x ∈ K ↔ -x ∈ K
  full : (0 : Vec n) ∈ interior K

def uniform (K : Set (Vec n)) : Measure (Vec n) :=
  (volume K)⁻¹ • volume.restrict K

def cross {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F X : Ω → Vec n) : Mat n :=
  Matrix.of fun i j => ∫ x, F x i * X x j ∂μ

/-- Second moments equal covariances for the centered symmetric bodies used here. -/
def cov (K : Set (Vec n)) : Mat n := cross (uniform K) id id
def iso (K : Set (Vec n)) : ℝ := 12 ^ n * (cov K).det / volume.real K ^ 2
def deficit (K : Set (Vec n)) : ℝ := - Real.log (iso K)
def detCols (X : Fin n → Vec n) : ℝ := (Matrix.of fun i j => X j i).det
def shear (d : Vec n) (β : Vec n → ℝ) (t : ℝ) (x : Vec n) : Vec n :=
  x + (t * β x) • d

def pair (V : Set (Vec n)) (u v : Vec n) : Set (Vec n) :=
  {x | ∃ w ∈ V, ∃ r ∈ Icc (-1 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1, x = w + r • u + s • v}

/-- Continuous selection from finitely many affine forms, constant along d. -/
structure Speed (K : Set (Vec n)) (d : Vec n) (β : Vec n → ℝ) : Prop where
  ne : d ≠ 0
  odd : ∀ x, β (-x) = -β x
  inv : ∀ x (s : ℝ), β (x + s • d) = β x
  cont : Continuous β
  pieces : ∃ a : Finset ((Vec n →ₗ[ℝ] ℝ) × ℝ), ∀ x, ∃ p ∈ a, p.1 d = 0 ∧ β x = p.1 x + p.2
  zero : ∀ᶠ x in 𝓝 (0 : Vec n), β x = 0
  moves : ∃ x ∈ interior K, β x ≠ 0

end Zonotope

namespace Zonotope

variable {n m : ℕ}

/-- A finite affine cover, with a common determinant on all the selected pieces. -/
def AffinePieces (T : Vec n → Vec n) (δ : ℝ) : Prop :=
  ∃ a : Finset ((Vec n →ₗ[ℝ] Vec n) × Vec n),
    ∀ x, ∃ p ∈ a, LinearMap.det p.1 = δ ∧ T x = p.1 x + p.2

/-- The maps extend to the ambient space. The Jacobian is specified on each affine piece. -/
structure Transport (K L : Set (Vec n)) (δ : ℝ) (T : Vec n ≃ₜ Vec n) : Prop where
  onto : T '' K = L
  odd : ∀ x, T (-x) = -T x
  lip : ∃ C, LipschitzWith C T
  invLip : ∃ C, LipschitzWith C T.symm
  law : MeasurePreserving T (uniform K) (uniform L)
  pieces : AffinePieces T δ

/-- A single family and one distribution work for all input tuples. -/
structure Maps (K : Set (Vec n)) {ι : Type} [Fintype ι]
    (w : ι → ℝ) (T : ι → Vec n ≃ₜ Vec n) : Prop where
  pos : ∀ i, 0 < w i
  mass : ∑ i, w i = 1
  transport : ∀ i, Transport K (cube n) (volume.real K)⁻¹ (T i)
  signed : ∀ X : Fin n → Vec n, (∀ i, X i ∈ K) →
    detCols X / volume.real K = ∑ j, w j * detCols (fun i => T j (X i))

def HasMaps (K : Set (Vec n)) (N : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (T : ι → Vec n ≃ₜ Vec n),
    Fintype.card ι ≤ N ∧ Maps K w T

/-- The full interval of a slide, including both endpoints. -/
structure Slide (K : Set (Vec n)) (d : Vec n) (β : Vec n → ℝ) (l r : ℝ) : Prop where
  base : Body K
  left : l < 0
  right : 0 < r
  speed : Speed K d β
  body : ∀ t ∈ Icc l r, Body (shear d β t '' K)

/-- Every branch uses at most the indicated number of slides. -/
inductive Tree (P : Set (Vec n) → Prop) : ℕ → Set (Vec n) → Prop
  | leaf {K D} (hK : Body K) (h : P K) : Tree P D K
  | node {K D d β l r} (s : Slide K d β l r)
      (left : Tree P D (shear d β l '' K)) (right : Tree P D (shear d β r '' K)) :
      Tree P (D+1) K

abbrev Reduces (D : ℕ) (K : Set (Vec n)) := Tree Parallel D K

/-- If a first slide is needed, its generator list starts at `a` and is continuous at `t = 0`. -/
def Lift (a : Fin m → Vec n) : Prop :=
  Parallel (zone a) ∨
    ∃ (d : Vec n) (β : Vec n → ℝ) (l r : ℝ) (b : ℝ → Fin m → Vec n),
      Slide (zone a) d β l r ∧ ContinuousAt b 0 ∧ b 0 = a ∧
      ∀ t ∈ Icc l r, Spanning (b t) ∧ zone (b t) = shear d β t '' zone a

def Improves (a : Fin m → Vec n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ b, Spanning b ∧ dist b a < ε ∧ iso (zone a) < iso (zone b)

def Sharp (K : Set (Vec n)) : Prop := iso K ≤ 1 ∧ (iso K = 1 ↔ Parallel K)

def MainClaim (a : Fin m → Vec n) : Prop :=
  Sharp (zone a) ∧ (¬ Parallel (zone a) → Improves a) ∧ HasMaps (zone a) (4^(n-1))

def rot (O : Mat n) (T : Vec n → Vec n) (x : Vec n) : Vec n :=
  Real.sqrt 12 • O.mulVec (T x)

def cost (K : Set (Vec n)) (Y : Vec n → Vec n) : ℝ :=
  ∫ x, dotProduct (x - Y x) (x - Y x) ∂uniform K

def CouplingBound (K : Set (Vec n)) {ι : Type} (T : ι → Vec n ≃ₜ Vec n) : Prop :=
  ∃ j, ∃ O : Mat n, O.transpose * O = 1 ∧
    Real.exp (-deficit K / 2) ≤ (cross (uniform K) id (rot O (T j))).det ∧
    cost K (rot O (T j)) ≤ 2*n*(1 - Real.exp (-deficit K/(2*n))) ∧
    2*n*(1 - Real.exp (-deficit K/(2*n))) ≤ deficit K

/-- Data of a sequence of spaces joined along lines. The root is at index zero.
The sets of directions below count lines as submodules, ignoring zero vectors. -/
def linesOf (a : Fin m → Vec n) : Set (Submodule ℝ (Vec n)) :=
  {L | ∃ i, a i ≠ 0 ∧ L = Submodule.span ℝ {a i}}

structure Joined (n k : ℕ) where
  arity : Fin k → ℕ
  generators : ∀ i, Fin (arity i) → Vec n
  parent : Fin k → Fin k
  edge : Fin k → Submodule ℝ (Vec n)

namespace Joined
variable {k : ℕ} (J : Joined n k)
def space (i : Fin k) := Submodule.span ℝ (range (J.generators i))
def directions (i : Fin k) :=
  (linesOf (J.generators i) ∪ {L | ∃ j, i < j ∧ J.parent j = i ∧ L = J.edge j}) \
    {L | 0 < i.val ∧ L = J.edge i}
def valid : Prop :=
  0 < k ∧ (⨆ i, J.space i) = ⊤ ∧ (∀ i, 1 ≤ Module.finrank ℝ (J.space i)) ∧
  ∀ i, 0 < i.val → J.parent i < i ∧ Module.finrank ℝ (J.edge i) = 1 ∧
    J.edge i ≤ J.space (J.parent i) ∧
    J.space i ⊓ (⨆ j, ⨆ (_ : j < i), J.space j) = J.edge i
def counted (i : Fin k) : Prop :=
  (J.directions i).ncard ≤ Module.finrank ℝ (J.space i) + (if i.val = 0 then 2 else 1)
def total : Set (Vec n) :=
  {x | ∃ y : Fin k → Vec n, (∀ i, y i ∈ zone (J.generators i)) ∧ ∑ i, y i = x}
end Joined

def Original (K : Set (Vec n)) : Prop :=
  (∃ m, ∃ a : Fin m → Vec n, m ≤ n+2 ∧ Spanning a ∧ K = zone a) ∨
  (∃ k, ∃ J : Joined n k, J.valid ∧
    (∀ i, J.counted i ∨ Module.finrank ℝ (J.space i) = 2) ∧ K = J.total)

end Zonotope

namespace Zonotope

variable {n : ℕ}

def polarAt (D : Set (Vec n)) (z : Vec n) : Set (Vec n) :=
  {u | ∀ x ∈ D, dotProduct u (x-z) ≤ 1}

/-- Reciprocal volume of the polar at the Santaló point, zero in lower dimension. -/
def reciprocal (D : Set (Vec n)) : ℝ := by
  classical
  exact if (interior D).Nonempty then
    (⨅ z : interior D, volume.real (polarAt D z.val))⁻¹ else 0

def shadow (M : Set (Vec n)) (a : Vec n → ℝ) (d : Vec n) (t : ℝ) : Set (Vec n) :=
  closure (convexHull ℝ ((fun x => x + (t*a x) • d) '' M))

/-- Meyer and Reisner, Shadow systems and volumes of polar convex bodies, Theorem 1.
The parameter interval is closed, starting points and single-valued speeds are bounded,
the direction has Euclidean length one, and every member has interior. -/
def Published.MeyerReisner : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (M : Set (Vec n)) (a : Vec n → ℝ) (d : Vec n) (l r : ℝ),
    l < r → Bornology.IsBounded M → Bornology.IsBounded (a '' M) →
    dotProduct d d = 1 → (∀ t ∈ Icc l r, (interior (shadow M a d t)).Nonempty) →
    ConvexOn ℝ (Icc l r) (fun t => reciprocal (shadow M a d t))

end Zonotope

namespace Zonotope

variable {n N m : ℕ}

def imageBody (X : Fin N → Vec n) (C : Set (Vec N)) :=
  (fun c => ∑ i, c i • X i) '' C

def Samples (K : Set (Vec n)) (N : ℕ) := Measure.pi (fun _ : Fin N => uniform K)

def TestSet (n : ℕ) (C : Set (Vec N)) : Prop :=
  IsCompact C ∧ Convex ℝ C ∧ n ≤ Module.finrank ℝ (vectorSpan ℝ C)

abbrev MinorVec (n N : ℕ) := (Fin n ↪o Fin N) → ℝ
abbrev Values (n N m : ℕ) := MinorVec n N × (Fin m → ℝ) × (Fin m → ℝ)

def values (K : Set (Vec n)) (C : Fin m → Set (Vec N)) (X : Fin N → Vec n) :
    Values n N m :=
  (fun e => detCols (X ∘ e) / volume.real K,
   fun i => volume.real (imageBody X (C i)) / volume.real K,
   fun i => reciprocal (imageBody X (C i)) / volume.real K)

def orthant (n N m : ℕ) : Set (Values n N m) :=
  {p | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2}

def JointComparison (K : Set (Vec n)) : Prop :=
  ∀ {N m : ℕ}, n ≤ N → ∀ C : Fin m → Set (Vec N), (∀ i, TestSet n (C i)) →
    ∀ Φ : Values n N m → ℝ, ContinuousOn Φ (orthant n N m) →
    ConvexOn ℝ (orthant n N m) Φ →
    (∀ p ∈ orthant n N m, ∀ q ∈ orthant n N m, p.1 = q.1 → p.2 ≤ q.2 → Φ p ≤ Φ q) →
    (∫ X, Φ (values K C X) ∂Samples K N) ≤
    (∫ X, Φ (values (cube n) C X) ∂Samples (cube n) N)

def ScalarComparison (K : Set (Vec n)) (f : Set (Vec n) → ℝ) : Prop :=
  ∀ {N : ℕ}, n ≤ N → ∀ C : Set (Vec N), TestSet n C →
    ∀ φ : ℝ → ℝ, ConvexOn ℝ (Ici 0) φ → StrictMonoOn φ (Ici 0) →
    ((∫ X, φ (f (imageBody X C) / volume.real K) ∂Samples K N) =
      (∫ X, φ (f (imageBody X C)) ∂Samples (cube n) N) ↔ Parallel K)

/-- A scalar norm of a bounded variable is evaluated from the law of its absolute value. -/
abbrev LawNorm := Measure ℝ → ℝ
def evalNorm (E : LawNorm) (K : Set (Vec n)) (f : Vec n → ℝ) :=
  E ((uniform K).map (fun x => |f x|))

/-- Only continuous random variables on compact symmetric bodies are used.
The assumptions are the norm laws on this restriction. -/
structure Admissible (E : LawNorm) : Prop where
  nonneg : ∀ {n} {K : Set (Vec n)}, Body K → ∀ f : Vec n → ℝ,
    Continuous f → 0 ≤ evalNorm E K f
  sep : ∀ {n} {K : Set (Vec n)}, Body K → ∀ f : Vec n → ℝ,
    Continuous f → (evalNorm E K f = 0 ↔ ∀ x ∈ K, f x = 0)
  hom : ∀ {n} {K : Set (Vec n)}, Body K → ∀ f : Vec n → ℝ,
    Continuous f → ∀ a : ℝ, evalNorm E K (a • f) = |a| * evalNorm E K f
  triangle : ∀ {n} {K : Set (Vec n)}, Body K → ∀ f g : Vec n → ℝ,
    Continuous f → Continuous g → evalNorm E K (f + g) ≤ evalNorm E K f + evalNorm E K g

def StrictNorm (E : LawNorm) : Prop :=
  ∀ {n} {K : Set (Vec n)}, Body K → ∀ f g : Vec n → ℝ,
    Continuous f → Continuous g → evalNorm E K f = 1 → evalNorm E K g = 1 →
    ¬ EqOn f g K → evalNorm E K (f+g) < 2

def powerNorm (p : ℝ) : LawNorm :=
  fun μ => (∫ t, t ^ p ∂μ) ^ p⁻¹
def maxNorm : LawNorm :=
  fun μ => sInf {a : ℝ | ∀ᵐ x ∂μ, x ≤ a}

def centroid (E : LawNorm) (K : Set (Vec n)) : Set (Vec n) :=
  {y | ∀ u, dotProduct u y ≤ evalNorm E K (fun x => dotProduct u x)}

def ratio (E : LawNorm) (K : Set (Vec n)) :=
  volume.real (centroid E K) / volume.real K
def productRatio (E : LawNorm) (K : Set (Vec n)) :=
  volume.real K * volume.real (polarAt (centroid E K) 0)

def CentroidComparison (K : Set (Vec n)) (E : LawNorm) : Prop :=
  ratio E K ≤ ratio E (cube n) ∧ productRatio E (cube n) ≤ productRatio E K

def CentroidEquality (K : Set (Vec n)) (E : LawNorm) : Prop :=
  (ratio E K = ratio E (cube n) ↔ Parallel K) ∧
  (productRatio E K = productRatio E (cube n) ↔ Parallel K)

end Zonotope

open scoped Pointwise
namespace Zonotope
variable {n : ℕ}

/-- Finitely many absolute linear bounds. A zero bound gives an equation and a negative bound forces the empty set. -/
def HPoly (V : Set (Vec n)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (f : ι → Vec n →ₗ[ℝ] ℝ) (c : ι → ℝ),
    ∀ y, y ∈ V ↔ ∀ i, |f i y| ≤ c i

end Zonotope

namespace Zonotope

open scoped Pointwise

variable {n m p : ℕ}

abbrev ambient (P : Set (Vec n)) := Submodule.span ℝ P
abbrev line (x : Vec n) := Submodule.span ℝ ({x} : Set (Vec n))
abbrev seg (x : Vec n) := segment ℝ (-x) x

/-- A symmetric base may have empty interior in the ambient space. -/
structure BasePoly (P : Set (Vec n)) : Prop where
  slabs : HPoly P
  compact : IsCompact P
  convex : Convex ℝ P
  zero : (0 : Vec n) ∈ P

/-- An attachment along the distinguished line with p new dimensions. -/
structure Attached (P : Set (Vec n)) (e : Vec n) (p : ℕ)
    (U : Submodule ℝ (Vec n)) (a : Fin m → Vec n) : Prop where
  base : BasePoly P
  ne : e ≠ 0
  dim : Module.finrank ℝ U = p+1
  meet : U ⊓ ambient P = line e
  total : U ⊔ ambient P = ⊤
  cover : line e ⊔ ambient (range a) = U

def outside (e : Vec n) (a : Fin m → Vec n) : ℕ :=
  (linesOf a \ {line e}).ncard

/-- The p intervals are necessarily independent modulo the base, since the
terminal node has interior and the base has codimension p. -/
def Returns (P : Set (Vec n)) (e : Vec n) (p : ℕ) (K : Set (Vec n)) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ ∃ b : Fin p → Vec n, K = P + seg (t • e) + zone b

def AttachClaim (n p : ℕ) : Prop :=
  ∀ {m : ℕ} {P : Set (Vec n)} {e : Vec n} {U : Submodule ℝ (Vec n)} {a : Fin m → Vec n},
    Attached P e p U a → outside e a ≤ p+2 →
    Tree (Returns P e p) (2*p) (P + zone a)

def PlaneClaim (n : ℕ) : Prop :=
  ∀ {m : ℕ} {P : Set (Vec n)} {e : Vec n} {U : Submodule ℝ (Vec n)} {a : Fin m → Vec n},
    Attached P e 1 U a → Tree (Returns P e 1) (outside e a - 1) (P + zone a)

end Zonotope

namespace Zonotope
variable {n : ℕ}

/-- Close the generator and joined-space classes under products in arbitrary
linear coordinates and under invertible linear maps. -/
inductive Covered : {k : ℕ} → Set (Vec k) → Prop
  | original {n : ℕ} {K : Set (Vec n)} (hn : 1 ≤ n) (hK : Original K) : Covered K
  | image {n : ℕ} {K : Set (Vec n)} (A : Vec n ≃ₗ[ℝ] Vec n) (hK : Covered K) :
    Covered (A '' K)
  | product {n m k : ℕ} {K : Set (Vec n)} {L : Set (Vec m)}
      (A : (Vec n × Vec m) ≃ₗ[ℝ] Vec k) (hK : Covered K) (hL : Covered L) :
    Covered (A '' (K ×ˢ L))

/-- Squared Euclidean distance on pairs. The default norm on `Vec n` is the sup norm. -/
def sqEuclidean (p : Vec n × Vec n) : ℝ :=
  dotProduct (p.1 - p.2) (p.1 - p.2)

/-- A probability coupling with finite quadratic transport cost. -/
structure IsQuadraticCoupling (μ ν : Measure (Vec n)) (π : Measure (Vec n × Vec n)) : Prop where
  prob : IsProbabilityMeasure π
  fst : π.map Prod.fst = μ
  snd : π.map Prod.snd = ν
  integrable : Integrable sqEuclidean π

/-- Only integrable costs enter this set of expectations. -/
def quadraticCosts (μ ν : Measure (Vec n)) : Set ℝ :=
  {c | ∃ π, IsQuadraticCoupling μ ν π ∧ (∫ p, sqEuclidean p ∂π) = c}

/-- Squared quadratic Wasserstein distance, real-valued on laws admitting a finite-cost
coupling. We exhibit such a coupling for the laws in Corollary 1.2. -/
def wassersteinSq (μ ν : Measure (Vec n)) : ℝ :=
  sInf (quadraticCosts μ ν)

/-- The pushforward of the uniform unit cube by the rescaled matrix. For orthogonal
`O` this is the suitably oriented isotropic cube in Corollary 1.2. -/
def orientedCubeLaw (O : Mat n) : Measure (Vec n) :=
  (uniform (cube n)).map (fun x => Real.sqrt 12 • O.mulVec x)

/-- Coupling with an isotropic cube, including a finite cost in the
set defining the squared Wasserstein distance. -/
def CubeCoupling (K : Set (Vec n)) {ι : Type} (T : ι → Vec n ≃ₜ Vec n) : Prop :=
  ∃ j, ∃ O : Mat n, O.transpose * O = 1 ∧
    Real.exp (-deficit K / 2) ≤ (cross (uniform K) id (rot O (T j))).det ∧
    cost K (rot O (T j)) ≤ 2*n*(1 - Real.exp (-deficit K/(2*n))) ∧
    2*n*(1 - Real.exp (-deficit K/(2*n))) ≤ deficit K ∧
    0 ≤ wassersteinSq (uniform K) (orientedCubeLaw O) ∧
    wassersteinSq (uniform K) (orientedCubeLaw O) ≤ 2*n*(1 - Real.exp (-deficit K/(2*n))) ∧
    cost K (rot O (T j)) ∈ quadraticCosts (uniform K) (orientedCubeLaw O) ∧
    IsProbabilityMeasure (orientedCubeLaw O) ∧ (∫ y, y ∂orientedCubeLaw O) = 0 ∧
    cross (orientedCubeLaw O) id id = 1

def ProductRule : Prop :=
  ∀ {n m k D E : ℕ} (A : (Vec n × Vec m) ≃ₗ[ℝ] Vec k)
    {K : Set (Vec n)} {L : Set (Vec m)}, Reduces D K → Reduces E L →
    Reduces (D+E) (A '' (K ×ˢ L))

def ImageRule : Prop :=
  ∀ {n D : ℕ} (A : Vec n ≃ₗ[ℝ] Vec n) {K : Set (Vec n)},
    Reduces D K → Reduces D (A '' K)

end Zonotope

namespace Zonotope

/-- Theorem 1.1 and Corollary 1.2. In dimension n ≥ 1 take at most n+2
spanning generators. The cube bound is sharp with equality precisely for
parallelepipeds. Every other list admits strict local improvements at fixed
length. One family of maps works for all n-tuples in the zonotope. Identity
covariance gives the determinant, coupling cost and squared Wasserstein bounds. -/
theorem theorem_1_1 {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n+2)
    (a : Fin m → Vec n) (ha : Spanning a) :
    Sharp (zone a) ∧ (¬ Parallel (zone a) → Improves a) ∧
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (T : ι → Vec n ≃ₜ Vec n),
      Fintype.card ι ≤ 4^(n-1) ∧ Maps (zone a) w T ∧
      (cov (zone a) = 1 → CubeCoupling (zone a) T) := by
  sorry

/-- Proposition 3.1. Attach a space U of dimension p+1 to the span of a compact
origin-symmetric base polytope along a line. Together they span the ambient space.
The line and the attached generators span U. With at most p+2 directions outside
the line the depth bound is 2p. For p=1 any finite number m of outside directions
is allowed with bound m−1. -/
theorem proposition_3_1 (n p : ℕ) : AttachClaim n p ∧ PlaneClaim n := by
  sorry

/-- Corollary 3.2 and Section 4. Use a full-dimensional sum in dimension n ≥ 1
along a finite rooted tree of positive-dimensional spaces. Each new space meets
the preceding span in its parent line. Count child lines. The root allows d+2
directions in dimension d and other vertices allow d+1 outside the parent line.
This gives depth at most 2(n−1). Exempting planar vertices still gives finite
depth. Depth D gives at most 2^D maps. Products add depths. Invertible linear
maps preserve depth bounds. -/
theorem corollary_3_2 : ProductRule ∧ ImageRule ∧
    ∀ {n k : ℕ}, 1 ≤ n → ∀ J : Joined n k, J.valid →
    (∀ i, J.counted i ∨ Module.finrank ℝ (J.space i) = 2) →
    ∃ D, Reduces D J.total ∧ ((∀ i, J.counted i) → D ≤ 2*(n-1)) ∧
      Sharp J.total ∧ HasMaps J.total (2^D) := by
  sorry

/-- Theorem 5.1. For a covered zonotope in dimension n ≥ 1, take N ≥ n
independent uniform columns and any finite list of compact convex test sets in
N-space of affine dimension at least n. Joint tests on the normalized minors
and both kinds of volume are finite, continuous, convex and nondecreasing in the
volume coordinates. Strictly increasing convex tests of one volume have equality
exactly for parallelepipeds. The proof includes Meyer and Reisner's Theorem 1. -/
theorem theorem_5_1 {n : ℕ} (hn : 1 ≤ n)
    (K : Set (Vec n)) (hK : Covered K) :
    JointComparison K ∧ ScalarComparison K volume.real ∧ ScalarComparison K reciprocal := by
  sorry

/-- Theorem 6.1. For a covered zonotope in dimension n ≥ 1, compare the direct
and polar centroid volumes. The law of the absolute value determines the norm,
subject to the norm laws on continuous functions on every compact origin-symmetric
convex body with interior. Either equality characterizes parallelepipeds under
strict convexity or for the power norms with finite p ≥ 1. The maximum norm
has direct ratio one. -/
theorem theorem_6_1 {n : ℕ} (hn : 1 ≤ n) (K : Set (Vec n)) (hK : Covered K) :
    (∀ E, Admissible E → CentroidComparison K E ∧ (StrictNorm E → CentroidEquality K E)) ∧
    (∀ p : ℝ, 1 ≤ p → CentroidComparison K (powerNorm p) ∧ CentroidEquality K (powerNorm p)) ∧
    (CentroidComparison K maxNorm ∧ ratio maxNorm K = 1) := by
  sorry

end Zonotope
