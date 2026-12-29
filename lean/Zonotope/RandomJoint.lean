-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.RandomTree
public import Zonotope.RandomFactors

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

variable {n N m D : ℕ} {K : Set (Vec n)} {C : Fin m → Set (Vec N)}

namespace Random

lemma values_mem (K : Set (Vec n)) (C : Fin m → Set (Vec N)) (X : Fin N → Vec n) :
    values K C X ∈ orthant n N m :=
  ⟨fun _ => div_nonneg measureReal_nonneg measureReal_nonneg,
    fun _ => div_nonneg (reciprocal_nonneg _) measureReal_nonneg⟩

lemma values_cont (hC : ∀ i, TestSet n (C i)) (K : Set (Vec n)) :
    Continuous (values K C) := by
  unfold values
  refine Continuous.prodMk (continuous_pi fun e => ?_)
    (Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_))
  · unfold detCols
    apply Continuous.div_const
    apply Continuous.matrix_det
    exact continuous_matrix fun i j => (continuous_apply i).comp (continuous_apply (e j))
  · exact (continuous_volume_imageBody (hC i).1 (hC i).2.1).div_const _
  · exact (continuous_reciprocal_imageBody (hC i)).div_const _

lemma values_linear (hr : Factor (n := n) reciprocal) (hC : ∀ i, TestSet n (C i))
    (hK : Body K) (A : Vec n ≃ₗ[ℝ] Vec n) (ha : 0 < LinearMap.det A.toLinearMap)
    (X : Fin N → Vec n) :
    values (A '' K) C (A ∘ X) = values K C X := by
  refine Prod.ext (funext fun e => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · change detCols (fun j => A.toLinearMap ((X ∘ e) j)) / volume.real (A '' K) =
      detCols (X ∘ e) / volume.real K
    rw [detCols_linear, volume_linear A hK.compact, abs_of_pos ha,
      mul_div_mul_left _ _ ha.ne']
  · exact volume_factor.coordinate_linear (hC i) hK A X
  · exact hr.coordinate_linear (hC i) hK A X

variable {d : Vec n} {β : Vec n → ℝ} {l r a b : ℝ}

/-- The signed coordinates have exact barycenters, even at singular samples. -/
lemma minor_slide (s : Slide K d β l r) (hab : a+b = 1) (ht : a*l + b*r = 0)
    (X : Fin n → Vec n) :
    detCols X / volume.real K =
      a * (detCols (fun j => shear d β l (X j)) / volume.real (shear d β l '' K)) +
      b * (detCols (fun j => shear d β r (X j)) / volume.real (shear d β r '' K)) := by
  obtain ⟨c, hc⟩ := det_shear d β X
  rw [s.speed.volume_real, s.speed.volume_real, hc, hc, ← mul_div_assoc,
    ← mul_div_assoc, ← add_div]
  congr 1
  linear_combination -(detCols X) * hab - c * ht

/-- Monotonicity applies only to the two lists of volume coordinates.
Convexity is then applied to the whole vector with a common pair of weights. -/
lemma joint_test (hr : Factor (n := n) reciprocal) (hC : ∀ i, TestSet n (C i))
    {Φ : Values n N m → ℝ} (hΦ : ContinuousOn Φ (orthant n N m))
    (hc : ConvexOn ℝ (orthant n N m) Φ)
    (hm : ∀ p ∈ orthant n N m, ∀ q ∈ orthant n N m, p.1 = q.1 → p.2 ≤ q.2 → Φ p ≤ Φ q) :
    Test (fun K X => Φ (values K C X)) where
  cont K := hΦ.comp_continuous (values_cont hC K) (values_mem K C)
  linear hK A ha X := congrArg Φ (values_linear hr hC hK A ha X)
  step {K d β l r} s {a b} ha hb hab ht X := by
    let Y := values (shear d β l '' K) C (shear d β l ∘ X)
    let Z := values (shear d β r '' K) C (shear d β r ∘ X)
    have hy : Y ∈ orthant n N m := values_mem _ _ _
    have hz : Z ∈ orthant n N m := values_mem _ _ _
    have he : (values K C X).1 = (a • Y + b • Z).1 :=
      funext fun e => minor_slide s hab ht (X ∘ e)
    have hv : (values K C X).2 ≤ (a • Y + b • Z).2 :=
      ⟨fun i => volume_factor.coordinate_slide (hC i) s ha hb hab ht X,
        fun i => hr.coordinate_slide (hC i) s ha hb hab ht X⟩
    exact (hm _ (values_mem K C X) _ (hc.1 hy hz ha hb hab) he hv).trans
      (hc.2 hy hz ha hb hab)

end Random

/-- Joint comparison for arbitrary finite lists of test sets, all evaluated
on the same sample. -/
theorem joint_of_tree (hMR : Published.MeyerReisner) (hn : 1 ≤ n) (h : Reduces D K) :
    JointComparison K := by
  intro N m _ C hC Φ hΦ hc hm
  exact (Random.joint_test (Random.reciprocal_factor hMR hn) hC hΦ hc hm).upper hn h

end Zonotope
