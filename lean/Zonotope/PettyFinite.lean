-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.Basic
public import Zonotope.External.PaperLib.Geometry.Convex.ZonotopeVolume

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope
namespace Petty

variable {n m : ℕ} {K : Set (Vec n)}

open Zono

/-- Convert unit-interval generators to centered generators. The translation
argument adapts `Segments.Zono.volume_formula` from the Lean proof of Goel's
paper on six extra generators (version 2, DOI 10.5281/zenodo.25690490). -/
theorem volume_centered (a : Fin m → Vec n) :
    volume.real (zone a) = 2 ^ n * ∑ e : Fin n ↪o Fin m, |detCols (a ∘ e)| := by
  let Z := (2 : ℝ) • matrix a
  let U := {x : Vec n | ∃ c : Vec m, (∀ i ∈ Finset.univ, 0 ≤ c i ∧ c i ≤ 1) ∧
    ∑ i, c i • Z.col i = x}
  have hz (i : Fin m) : Z.col i = (2 : ℝ) • a i := rfl
  have he : zone a = (· + ∑ i, a i) ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨fun i => (c i + 1)/2, fun i _ => ?_, ?_⟩
      · have h := mem_box.mp hc i
        constructor <;> linarith [h.1, h.2]
      · dsimp only
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hz, smul_smul, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), add_smul, one_smul]
    · rintro ⟨c, hc, h⟩
      refine ⟨fun i => c i * 2 - 1, mem_box.mpr (fun i => ?_), ?_⟩
      · have hi := hc i (Finset.mem_univ _)
        constructor <;> linarith [hi.1, hi.2]
      · dsimp only
        apply add_right_cancel (b := ∑ i, a i)
        dsimp only at h
        rw [← h, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hz, smul_smul, sub_smul, one_smul, sub_add_cancel]
  rw [Measure.real_def, he, measure_preimage_add_right]
  refine (Convex.toReal_volume_zonotope Z).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  change |((2 : ℝ) • (matrix a).submatrix id e).det| = _
  rw [Matrix.det_smul, Fintype.card_fin, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ)^n)]
  rfl

/-- The strictly increasing tuple and the ordering are uniquely recoverable. -/
private theorem order_inj :
    Function.Injective (fun p : (Fin n ↪o Fin m) × Equiv.Perm (Fin n) => p.1 ∘ p.2) := by
  rintro ⟨e, σ⟩ ⟨f, τ⟩ (h : e ∘ σ = f ∘ τ)
  have hef : e = f := by
    apply DFunLike.ext'
    apply (e.strictMono.range_inj_of_wellFoundedLT f.strictMono).mp
    simpa only [Set.range_comp, Equiv.range_eq_univ, Set.image_univ] using congrArg Set.range h
  subst f
  have : σ = τ := Equiv.ext fun i => e.injective (congrFun h i)
  rw [this]

/-- Summing over ordered tuples counts each minor exactly n! times.
Tuples outside the range of the parametrization have a repeated column. -/
theorem sum_ordered (a : Fin m → Vec n) :
    (∑ I : Fin n → Fin m, |detCols (a ∘ I)|) =
      (n.factorial : ℝ) * ∑ e : Fin n ↪o Fin m, |detCols (a ∘ e)| := by
  classical
  let order := fun p : (Fin n ↪o Fin m) × Equiv.Perm (Fin n) => p.1 ∘ p.2
  have hzero (I : Fin n → Fin m) (hI : I ∉ range order) : |detCols (a ∘ I)| = 0 := by
    have hi : ¬ Function.Injective I := by
      intro hi
      have hs := (Tuple.monotone_sort I).strictMono_of_injective
        (hi.comp (Tuple.sort I).injective)
      let e : Fin n ↪o Fin m := OrderEmbedding.ofStrictMono _ hs
      apply hI
      refine ⟨(e, (Tuple.sort I).symm), ?_⟩
      funext i
      change I (Tuple.sort I ((Tuple.sort I).symm i)) = I i
      rw [Equiv.apply_symm_apply]
    unfold Function.Injective at hi
    push Not at hi
    obtain ⟨i, j, he, hne⟩ := hi
    exact abs_eq_zero.mpr (Matrix.det_zero_of_column_eq (M := matrix (a ∘ I)) hne
      (fun k => by simp [Zono.matrix, he]))
  have hperm (p : (Fin n ↪o Fin m) × Equiv.Perm (Fin n)) :
      |detCols (a ∘ p.1)| = |detCols (a ∘ order p)| :=
    (Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl _) p.2 (matrix (a ∘ p.1))).symm
  rw [← Fintype.sum_of_injective order order_inj _ _ hzero hperm, Fintype.sum_prod_type]
  simp [Fintype.card_perm, Finset.mul_sum]

/-- Discrete version, with independent draws from a finite law. -/
theorem finite_law (a : Fin m → Vec n) (ν : Measure (Fin m)) [IsFiniteMeasure ν] :
    volume.real (zone (fun i => ν.real {i} • a i)) =
      2 ^ n / (n.factorial : ℝ) *
        ∫ I : Fin n → Fin m, |detCols (a ∘ I)| ∂Measure.pi (fun _ => ν) := by
  let b := fun i => ν.real {i} • a i
  have hI (I : Fin n → Fin m) :
      (Measure.pi (fun _ : Fin n => ν)).real {I} • |detCols (a ∘ I)| =
        |detCols (b ∘ I)| := by
    have hd : detCols (b ∘ I) = (∏ i, ν.real {I i}) * detCols (a ∘ I) :=
      Matrix.det_mul_row (fun i => ν.real {I i}) (matrix (a ∘ I))
    rw [hd, abs_mul, abs_of_nonneg (Finset.prod_nonneg (fun _ _ => measureReal_nonneg)),
      smul_eq_mul, Measure.real_def, Measure.pi_singleton, ENNReal.toReal_prod]
    rfl
  rw [integral_fintype Integrable.of_finite]
  simp_rw [hI]
  rw [sum_ordered, volume_centered, ← mul_assoc,
    div_mul_cancel₀ _ (by exact_mod_cast Nat.factorial_ne_zero n : (n.factorial : ℝ) ≠ 0)]

end Petty
end Zonotope
