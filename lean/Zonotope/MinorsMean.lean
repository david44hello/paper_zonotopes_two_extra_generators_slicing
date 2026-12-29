-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

variable {n N m : ℕ} {K : Set (Vec n)} {ι : Type} [Fintype ι]
  {w : ι → ℝ} {T : ι → Vec n ≃ₜ Vec n}

/-- Signed maximal minors, indexed by the increasing lists of column indices. -/
def minors (X : Fin N → Vec n) : MinorVec n N :=
  fun e => detCols (X ∘ e)

/-- The normalized minor vector is the first component of the joint statistic. -/
theorem values_minors (K : Set (Vec n)) (C : Fin m → Set (Vec N)) (X : Fin N → Vec n) :
    (values K C X).1 = (volume.real K)⁻¹ • minors X := by
  ext e
  exact div_eq_inv_mul _ _

/-- Equation (4.2), conditional on the entire column tuple. -/
theorem Maps.minors_mean (h : Maps K w T) (X : Fin N → Vec n) (hX : ∀ i, X i ∈ K) :
    ∑ j, w j • minors (T j ∘ X) = (volume.real K)⁻¹ • minors X := by
  ext e
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, minors, ← div_eq_inv_mul]
  exact (h.signed (X ∘ e) (fun i => hX (e i))).symm

/-- The columns may have an arbitrary joint law, each supported on K. -/
theorem Maps.minors_mean_ae (h : Maps K w T) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : Ω → Fin N → Vec n) (hX : ∀ i, ∀ᵐ ω ∂μ, X ω i ∈ K) :
    ∀ᵐ ω ∂μ, ∑ j, w j • minors (T j ∘ X ω) = (volume.real K)⁻¹ • minors (X ω) :=
  (ae_all_iff.mpr hX).mono fun ω hω => h.minors_mean (X ω) hω

/-- Expansion in ordered tuples with repetitions. This form needs no sorting
or sign convention for permutations of a selected set of columns. -/
theorem detCols_sum_smul (C : Fin n → Vec N) (X : Fin N → Vec n) :
    detCols (fun i => ∑ k, C i k • X k) =
      ∑ r : Fin n → Fin N, (∏ i, C i (r i)) * detCols (X ∘ r) := by
  let d : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => Vec n) ℝ :=
    Matrix.detRowAlternating.toMultilinearMap
  have hd (Y : Fin n → Vec n) : detCols Y = d Y := by
    rw [detCols, ← Matrix.det_transpose]
    rfl
  simp_rw [hd]
  rw [d.map_sum (α := fun _ => Fin N) (fun i k => C i k • X k)]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact d.map_smul_univ (fun i => C i (r i)) (X ∘ r)

/-- Apply the fixed linear combinations *after* transporting the columns.
In particular, the combinations themselves need not belong to the body. -/
theorem Maps.detCols_linear_mean (h : Maps K w T) (X : Fin N → Vec n)
    (hX : ∀ i, X i ∈ K) (C : Fin n → Vec N) :
    ∑ j, w j * detCols (fun i => ∑ k, C i k • T j (X k)) =
      detCols (fun i => ∑ k, C i k • X k) / volume.real K := by
  simp_rw [detCols_sum_smul, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_div_assoc, h.signed (X ∘ r) (fun i => hX (r i)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

/-- Vector form for an arbitrary fixed array of new columns. -/
theorem Maps.minors_linear_mean (h : Maps K w T) (X : Fin N → Vec n)
    (hX : ∀ i, X i ∈ K) (C : Fin m → Vec N) :
    ∑ j, w j • minors (fun i => ∑ k, C i k • T j (X k)) =
      (volume.real K)⁻¹ • minors (fun i => ∑ k, C i k • X k) := by
  ext e
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, minors, ← div_eq_inv_mul]
  exact h.detCols_linear_mean X hX (C ∘ e)

/-- Column differences, allowing a different subtracted column in each slot. -/
theorem Maps.minors_sub_mean (h : Maps K w T) (X : Fin N → Vec n)
    (hX : ∀ i, X i ∈ K) (a b : Fin m → Fin N) :
    ∑ j, w j • minors (fun i => T j (X (a i)) - T j (X (b i))) =
      (volume.real K)⁻¹ • minors (fun i => X (a i) - X (b i)) := by
  let C : Fin m → Vec N := fun i => Pi.single (a i) 1 - Pi.single (b i) 1
  have diff (Y : Fin N → Vec n) (i : Fin m) :
      (∑ k, C i k • Y k) = Y (a i) - Y (b i) := by
    simp [C, Pi.single_apply, sub_smul, Finset.sum_sub_distrib, ite_smul]
  simpa only [diff] using h.minors_linear_mean X hX C

/-- The signed volume of the simplex based at column b, with the other
vertices given in the order a. -/
def signedSimplex (X : Fin N → Vec n) (b : Fin N) (a : Fin n → Fin N) : ℝ :=
  detCols (fun i => X (a i) - X b) / n.factorial

theorem Maps.signedSimplex_mean (h : Maps K w T) (X : Fin N → Vec n)
    (hX : ∀ i, X i ∈ K) (b : Fin N) (a : Fin n → Fin N) :
    ∑ j, w j * signedSimplex (T j ∘ X) b a =
      signedSimplex X b a / volume.real K := by
  have he := congrFun (h.minors_sub_mean X hX a (fun _ => b))
    (OrderEmbedding.ofStrictMono id strictMono_id)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, minors, ← div_eq_inv_mul] at he
  simp only [signedSimplex, Function.comp_apply, ← mul_div_assoc, ← Finset.sum_div]
  rw [div_right_comm]
  exact congrArg (fun z : ℝ => z / n.factorial) he

end Zonotope
