-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.JoinedTreeBasic

@[expose] public section
noncomputable section

open Set
open scoped Pointwise
namespace Zonotope

namespace JoinedTree

variable {n k m d : ℕ} {J : Joined n k} {i : Fin k} {K : Set (Vec n)}

/-- Original and child lines, before excluding any line to the parent. -/
def pool (J : Joined n k) (i : Fin k) : Set (Submodule ℝ (Vec n)) :=
  linesOf (J.generators i) ∪ {L | ∃ j, i < j ∧ J.parent j = i ∧ L = J.edge j}

/-- A vertex retains its original span and uses only original or child lines.
The number and lengths of the actual generators may vary between branches. -/
structure Fits (J : Joined n k) (i : Fin k) (K : Set (Vec n)) : Prop where
  space : ambient K = J.space i
  list : ∃ m, ∃ a : Fin m → Vec n, K = zone a ∧ linesOf a ⊆ pool J i

theorem original (J : Joined n k) (i : Fin k) : Fits J i (zone (J.generators i)) :=
  ⟨ambient_zone _, _, J.generators i, rfl, subset_union_left⟩

theorem Fits.isZone (h : Fits J i K) : IsZone K := by
  obtain ⟨_, a, rfl, _⟩ := h.list
  exact ⟨_, a, rfl⟩

theorem lines_range (a : Fin m → Vec n) : linesOf a ⊆ range (fun j => line (a j)) := by
  rintro _ ⟨j, _, rfl⟩
  exact mem_range_self j

theorem lines_bound (a : Fin m → Vec n) : (linesOf a).ncard ≤ m :=
  (ncard_le_ncard (lines_range a) (finite_range _)).trans (range_bound _)

theorem outside_bound (a : Fin m → Vec n) (e : Vec n) : outside e a ≤ m :=
  (ncard_le_ncard sdiff_subset ((finite_range _).subset (lines_range a))).trans (lines_bound a)

theorem finite_pool (J : Joined n k) (i : Fin k) : (pool J i).Finite := by
  apply ((finite_range _).subset (lines_range (J.generators i))).union
  apply (finite_range J.edge).subset
  rintro _ ⟨j, _, _, rfl⟩
  exact mem_range_self j

theorem Fits.add_return {e : Vec n} (h : Fits J (J.parent i) K)
    (hp : J.parent i < i) (he : line e = J.edge i)
    (hle : J.edge i ≤ J.space (J.parent i)) (t : ℝ) :
    Fits J (J.parent i) (K + seg (t • e)) := by
  constructor
  · rw [ambient_add h.isZone.base.zero (zero_seg _), h.space, ambient_seg]
    apply sup_eq_left.mpr
    rw [← he] at hle
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr
      ((J.space _).smul_mem t (hle (Submodule.mem_span_singleton_self _)))
  · obtain ⟨m, a, rfl, ha⟩ := h.list
    refine ⟨m + 1, Fin.cons (t • e) a, (zone_cons _ _).symm, ?_⟩
    rintro _ ⟨j, hj, rfl⟩
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero] at hj ⊢
      have ht : t ≠ 0 := fun h0 => hj (by rw [h0, zero_smul])
      exact Or.inr ⟨i, hp, rfl, (Submodule.span_singleton_smul_eq
        (isUnit_iff_ne_zero.mpr ht) e).trans he⟩
    | succ j =>
      simp only [Fin.cons_succ] at hj ⊢
      exact ha ⟨j, hj, rfl⟩

/-- New dimensions relative to a shared line, or to the initial root line. -/
def extra (J : Joined n k) (i : Fin k) := Module.finrank ℝ (J.space i) - 1

/-- Uniform bound for the directions outside the base line. The root spends
one of its own directions on the initial base segment. -/
def maxOutside (J : Joined n k) (i : Fin k) :=
  (J.directions i).ncard - (if i.val = 0 then 1 else 0)

theorem extra_dim (hv : J.valid) (i : Fin k) :
    Module.finrank ℝ (J.space i) = extra J i + 1 := by
  have := hv.2.2.1 i
  unfold extra
  omega

theorem child_count {e : Vec n} {a : Fin m → Vec n}
    (hi : 0 < i.val) (he : line e = J.edge i) (ha : linesOf a ⊆ pool J i) :
    outside e a ≤ maxOutside J i := by
  have hdir : J.directions i = pool J i \ {line e} := by
    ext L
    simp [Joined.directions, pool, hi, he]
  rw [maxOutside, ite_eq_right hi.ne', Nat.sub_zero, hdir]
  exact ncard_le_ncard (sdiff_subset_sdiff_left ha) (finite_pool J i).sdiff

/-- In a compressed list every column is nonzero. For the first column
this follows by bounding the lines of a list with zero head by its tail. -/
theorem compressed_head (a : Fin (m + 1) → Vec n)
    (h : m + 1 = (linesOf a).ncard) : a 0 ≠ 0 := by
  intro hz
  have hs : linesOf a ⊆ range (fun j : Fin m => line (a j.succ)) := by
    rintro _ ⟨j, hj, rfl⟩
    cases j using Fin.cases with
    | zero => exact (hj hz).elim
    | succ j => exact mem_range_self j
  have := (ncard_le_ncard hs (finite_range _)).trans (range_bound _)
  omega

theorem Fits.root_split (hC : CompressClaim n) (h : Fits J i K)
    (hi : i.val = 0) (hpos : 1 ≤ Module.finrank ℝ (J.space i)) :
    ∃ (e : Vec n) (r : ℕ) (a : Fin r → Vec n), e ≠ 0 ∧ K = seg e + zone a ∧
      line e ⊔ ambient (range a) = J.space i ∧ outside e a ≤ maxOutside J i := by
  obtain ⟨_, f, hK, hf⟩ := h.list
  obtain ⟨r, b, hr, hb, hl⟩ := hC f
  have hspan : ambient (zone b) = J.space i := by rw [← hb, ← hK, h.space]
  have hrank := rank_zone b
  rw [hspan] at hrank
  have hd : J.directions i = pool J i := by
    ext L
    simp [Joined.directions, pool, hi]
  have hbound : r ≤ (J.directions i).ncard := by
    rw [hr, hd]
    exact ncard_le_ncard hf (finite_pool J i)
  cases r with
  | zero => omega
  | succ r =>
    have he : b 0 ≠ 0 := compressed_head b (hr.trans (congrArg Set.ncard hl))
    let a : Fin r → Vec n := fun j => b j.succ
    have heq : zone b = seg (b 0) + zone a := by
      rw [Zono.eq_add_segment_tail, add_comm]
    refine ⟨b 0, r, a, he, hK.trans (hb.trans heq), ?_, ?_⟩
    · rw [heq, ambient_add (zero_seg _) (zero_zone _), ambient_seg, ambient_zone] at hspan
      exact hspan
    · rw [maxOutside, ite_eq_left hi]
      exact (outside_bound _ _).trans (by omega)

open scoped Classical in
/-- The slide allowance depends only on the original tree. At a planar
exception it is one less than the uniform count outside the chosen line. -/
def budget (J : Joined n k) (i : Fin k) : ℕ :=
  if J.counted i then 2 * extra J i else maxOutside J i - 1

theorem vertex_tree (hA : ∀ p, AttachClaim n p) (hP : PlaneClaim n)
    (hv : J.valid) (hc : J.counted i ∨ Module.finrank ℝ (J.space i) = 2)
    {Q : Set (Vec n)} {e : Vec n} {a : Fin m → Vec n}
    (ha : Attached Q e (extra J i) (J.space i) a)
    (ho : outside e a ≤ maxOutside J i) :
    Tree (Returns Q e (extra J i)) (budget J i) (Q + zone a) := by
  have hd := extra_dim hv i
  unfold budget
  split
  · rename_i h
    apply hA _ ha
    unfold Joined.counted at h
    unfold maxOutside at ho
    split at ho <;> split at h <;> omega
  · rename_i h
    have := hc.resolve_left h
    have he : extra J i = 1 := by omega
    rw [he] at ha ⊢
    exact tree_mono (hP ha) (Nat.sub_le_sub_right ho 1)

/-- When the remaining vertex is the root, there is no parent to update. -/
theorem root_tree (hA : ∀ p, AttachClaim n p) (hP : PlaneClaim n) (hC : CompressClaim n)
    (hv : J.valid) (hc : J.counted i ∨ Module.finrank ℝ (J.space i) = 2)
    (hi : i.val = 0) (hK : Fits J i K) {b : Fin d → Vec n}
    (hd : Module.finrank ℝ (J.space i) + d = n) (h : Body (K + zone b)) :
    Reduces (budget J i) (K + zone b) := by
  obtain ⟨e, r, a, he, hk, hspan, ho⟩ := hK.root_split hC hi (hv.2.2.1 i)
  have hdim := extra_dim hv i
  have hsum : 1 + d + extra J i = n := by omega
  rw [hk, add_right_comm] at h ⊢
  have ha := attach_intervals (isZone_seg e) he (ambient_seg e).ge hdim hspan
    (by rw [ambient_seg, show Module.finrank ℝ (line e) = 1 from finrank_span_singleton he]
        exact hsum) h
  have ht := vertex_tree hA hP hv hc ha ho
  exact graft (E := 0) ht (fun _ hb hr => Tree.leaf hb (root_terminal hsum hb hr))

end JoinedTree
end Zonotope
