-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.RandomSamples

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

namespace Random

variable {n N D : ℕ} {K : Set (Vec n)} {d : Vec n} {β : Vec n → ℝ} {l r : ℝ}

/-- A test evaluated on the same columns before and after a slide. -/
structure Test (F : Set (Vec n) → (Fin N → Vec n) → ℝ) : Prop where
  cont : ∀ K, Continuous (F K)
  linear : ∀ {K}, Body K → ∀ A : Vec n ≃ₗ[ℝ] Vec n, 0 < LinearMap.det A.toLinearMap →
    ∀ X, F (A '' K) (A ∘ X) = F K X
  step : ∀ {K d β l r}, Slide K d β l r → ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
    a + b = 1 → a*l + b*r = 0 → ∀ X, F K X ≤
      a * F (shear d β l '' K) (shear d β l ∘ X) +
      b * F (shear d β r '' K) (shear d β r ∘ X)

/-- Both endpoints have larger values at one interior configuration. -/
def Gain (F : Set (Vec n) → (Fin N → Vec n) → ℝ) : Prop :=
  ∀ {K d β l r}, Slide K d β l r → ∃ X, (∀ i, X i ∈ interior K) ∧
    F K X < F (shear d β l '' K) (shear d β l ∘ X) ∧
    F K X < F (shear d β r '' K) (shear d β r ∘ X)

def expectation (F : Set (Vec n) → (Fin N → Vec n) → ℝ) (K : Set (Vec n)) :=
  ∫ X, F K X ∂Samples K N

variable {F : Set (Vec n) → (Fin N → Vec n) → ℝ}

lemma Test.parallel (hF : Test F) (hn : 1 ≤ n) (hK : Body K) (hp : Parallel K) :
    expectation F K = expectation F (cube n) := by
  obtain ⟨A, he, ha⟩ := orient_cube hn hp
  have hm := uniform_linear A K
  rw [he] at hm
  unfold expectation
  rw [← integral_columns (cube_body n) hm (hF.cont _)]
  apply integral_congr_ae
  refine Eventually.of_forall fun X => ?_
  rw [← he]
  exact (hF.linear hK A ha X).symm

/-- Integrate the two-point conditional inequality. Each endpoint tuple has
the product law of its own body, though the two tuples are coupled. -/
lemma Test.branch (hF : Test F) (s : Slide K d β l r) {B : ℝ}
    (hl : expectation F (shear d β l '' K) ≤ B)
    (hr : expectation F (shear d β r '' K) ≤ B) :
    expectation F K ≤ B ∧ (Gain F → expectation F K < B) := by
  obtain ⟨a, b, ha, hb, hab, ht⟩ := weights s.left s.right
  let G (t : ℝ) (X : Fin N → Vec n) := F (shear d β t '' K) (shear d β t ∘ X)
  have hG (t : ℝ) : Continuous (G t) := by
    apply (hF.cont _).comp
    exact continuous_pi fun i => (s.speed.shearHomeomorph t).continuous.comp (continuous_apply i)
  have hmean (t : ℝ) (h : t ∈ Icc l r) :
      (∫ X, G t X ∂Samples K N) = expectation F (shear d β t '' K) :=
    integral_columns (s.body t h) (s.speed.measurePreserving_shear_uniform t K) (hF.cont _)
  let H (X : Fin N → Vec n) := a * G l X + b * G r X
  have hc : Continuous H := ((hG l).const_mul a).add ((hG r).const_mul b)
  have hle : ∀ X, F K X ≤ H X := hF.step s ha.le hb.le hab ht
  have hlr := (s.left.trans s.right).le
  have hu : (∫ X, H X ∂Samples K N) ≤ B := by
    unfold H
    rw [integral_add ((samples_integrable s.base (hG l)).const_mul a)
      ((samples_integrable s.base (hG r)).const_mul b),
      integral_const_mul, integral_const_mul, hmean l (left_mem_Icc.mpr hlr),
      hmean r (right_mem_Icc.mpr hlr)]
    exact (add_le_add (mul_le_mul_of_nonneg_left hl ha.le)
      (mul_le_mul_of_nonneg_left hr hb.le)).trans_eq (by rw [← add_mul, hab, one_mul])
  constructor
  · exact (integral_mono (samples_integrable s.base (hF.cont K))
      (samples_integrable s.base hc) hle).trans hu
  · intro gain
    obtain ⟨X, hX, hxl, hxr⟩ := gain s
    refine (integral_lt s.base (hF.cont K) hc hle hX ?_).trans_le hu
    have hx := add_lt_add (mul_lt_mul_of_pos_left hxl ha) (mul_lt_mul_of_pos_left hxr hb)
    rwa [← add_mul, hab, one_mul] at hx

lemma Test.upper (hF : Test F) (hn : 1 ≤ n) (h : Reduces D K) :
    expectation F K ≤ expectation F (cube n) := by
  induction h with
  | leaf hK hp => exact (hF.parallel hn hK hp).le
  | node s _ _ il ir => exact (hF.branch s il ir).1

lemma Test.rigid (hF : Test F) (hn : 1 ≤ n) (h : Reduces D K) (gain : Gain F) :
    expectation F K = expectation F (cube n) ↔ Parallel K := by
  refine ⟨?_, hF.parallel hn h.body⟩
  intro he
  cases h with
  | leaf _ hp => exact hp
  | node s left right =>
    exact False.elim (((hF.branch s (hF.upper hn left) (hF.upper hn right)).2 gain).ne he)

end Random

end Zonotope
