-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.LocalMax

@[expose] public section
noncomputable section

open Set MeasureTheory
namespace Zonotope

variable {n m : ℕ} {K J : Set (Vec n)}

/-- The ordinary isotropic constant in positive dimension, using uniform covariance. -/
def isotropicConstant (K : Set (Vec n)) : ℝ :=
  (cov K).det ^ (((2*n : ℕ) : ℝ)⁻¹) / volume.real K ^ ((n : ℝ)⁻¹)

theorem Body.constant_pos (hK : Body K) : 0 < isotropicConstant K :=
  div_pos (Real.rpow_pos_of_pos hK.det_cov_pos _) (Real.rpow_pos_of_pos hK.pos _)

/-- The normalized determinant is a positive integral power of the ratio to the cube. -/
theorem iso_eq_constant_pow (hn : 1 ≤ n) (hK : Body K) :
    iso K = (Real.sqrt 12 * isotropicConstant K) ^ (2*n) := by
  have hn' : n ≠ 0 := by omega
  have hs : Real.sqrt 12 ^ (2*n) = 12 ^ n := by
    rw [pow_mul, Real.sq_sqrt (by norm_num)]
  have hv : (volume.real K ^ ((n : ℝ)⁻¹)) ^ (2*n) = volume.real K ^ 2 := by
    rw [Nat.mul_comm 2 n, pow_mul, Real.rpow_inv_natCast_pow hK.pos.le hn']
  rw [iso, isotropicConstant, mul_pow, div_pow, hs, hv,
    Real.rpow_inv_natCast_pow hK.det_cov_pos.le (by omega : 2*n ≠ 0), mul_div_assoc]

theorem iso_lt_iff_constant_lt (hn : 1 ≤ n) (hK : Body K) (hJ : Body J) :
    iso K < iso J ↔ isotropicConstant K < isotropicConstant J := by
  have hs : 0 < Real.sqrt 12 := by positivity
  rw [iso_eq_constant_pow hn hK, iso_eq_constant_pow hn hJ,
    pow_lt_pow_iff_left₀ (mul_pos hs hK.constant_pos).le (mul_pos hs hJ.constant_pos).le
      (by omega : 2*n ≠ 0), mul_lt_mul_iff_right₀ hs]

theorem iso_eq_one_iff_constant (hn : 1 ≤ n) (hK : Body K) :
    iso K = 1 ↔ isotropicConstant K = 1 / Real.sqrt 12 := by
  have hs : 0 < Real.sqrt 12 := by positivity
  rw [iso_eq_constant_pow hn hK, eq_div_iff hs.ne', mul_comm (isotropicConstant K)]
  simpa only [one_pow] using
    (pow_left_inj₀ (mul_pos hs hK.constant_pos).le zero_le_one (by omega : 2*n ≠ 0))

theorem constant_cube (hn : 1 ≤ n) : isotropicConstant (cube n) = 1 / Real.sqrt 12 :=
  (iso_eq_one_iff_constant hn (cube_body n)).mp (iso_cube n)

theorem deficit_eq_log_ratio (hn : 1 ≤ n) (hK : Body K) :
    deficit K = 2 * (n:ℝ) * Real.log (isotropicConstant (cube n) / isotropicConstant K) := by
  rw [deficit, iso_eq_constant_pow hn hK, Real.log_pow, constant_cube hn, div_div,
    one_div, Real.log_inv]
  push_cast
  ring

/-- Theorem 1.1 in the paper's normalization, including the equivalence for
local maxima on the set of spanning lists of the prescribed length. -/
theorem isotropic_maximizers (hn : 1 ≤ n) (hm : m ≤ n + 2)
    (a : Fin m → Vec n) (ha : Spanning a) :
    isotropicConstant (zone a) ≤ 1 / Real.sqrt 12 ∧
    (isotropicConstant (zone a) = 1 / Real.sqrt 12 ↔ Parallel (zone a)) ∧
    (IsLocalMaxOn (fun b => isotropicConstant (zone b)) {b | Spanning b} a ↔
      Parallel (zone a)) := by
  have bound : ∀ b : Fin m → Vec n, Spanning b →
      isotropicConstant (zone b) ≤ 1 / Real.sqrt 12 ∧
      (isotropicConstant (zone b) = 1 / Real.sqrt 12 ↔ Parallel (zone b)) := by
    intro b hb
    have hs := (theorem_1_1 hn hm b hb).1
    refine ⟨?_, (iso_eq_one_iff_constant hn (Zono.body hb)).symm.trans hs.2⟩
    rw [← constant_cube hn, ← not_lt, ← iso_lt_iff_constant_lt hn (cube_body n) (Zono.body hb),
      iso_cube]
    exact not_lt_of_ge hs.1
  refine ⟨(bound a ha).1, (bound a ha).2, ?_⟩
  refine localMaxOn_iff_of_improvement (p := fun b => Parallel (zone b))
    (c := 1 / Real.sqrt 12) ha bound ?_
  intro hp ε hε
  obtain ⟨b, hb, hd, hlt⟩ := (theorem_1_1 hn hm a ha).2.1 hp ε hε
  exact ⟨b, hb, hd, (iso_lt_iff_constant_lt hn (Zono.body ha) (Zono.body hb)).mp hlt⟩

end Zonotope
