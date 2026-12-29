-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.JoinedTreeVertex

@[expose] public section
noncomputable section

open Set
open scoped Pointwise
namespace Zonotope

namespace JoinedTree

variable {n k d : ℕ} {J : Joined n k} {i : Fin k} {s : Finset (Fin k)}

/-- Induction removes the last vertex of an initial segment. -/
def Prefix (s : Finset (Fin k)) : Prop := ∀ i ∈ s, ∀ j, j < i → j ∈ s

theorem preceding (hs : Prefix (insert i s)) (hm : ∀ j ∈ s, j < i) :
    ∀ j, j ∈ s ↔ j < i := by
  intro j
  refine ⟨hm j, fun hj => ?_⟩
  exact (Finset.mem_insert.mp (hs i (Finset.mem_insert_self _ _) j hj)).resolve_left hj.ne

theorem prefix_of_preceding (hs : ∀ j, j ∈ s ↔ j < i) : Prefix s :=
  fun j hj l hl => (hs l).mpr (hl.trans ((hs j).mp hj))

theorem empty_before_root (hi : i.val = 0) (hm : ∀ j ∈ s, j < i) : s = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro j hj
  have := hm j hj
  omega

theorem rank_step (hv : J.valid) (hi : 0 < i.val) (hs : ∀ j, j ∈ s ↔ j < i) :
    Module.finrank ℝ ↥((insert i s).sup J.space) =
      Module.finrank ℝ ↥(s.sup J.space) + extra J i := by
  obtain ⟨_, hd, _, hinter⟩ := hv.2.2.2 i hi
  have hm : J.space i ⊓ s.sup J.space = J.edge i := by
    rw [Finset.sup_eq_iSup]
    simp_rw [hs]
    exact hinter
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (J.space i) (s.sup J.space)
  rw [hm, hd, extra_dim hv i] at hsum
  rw [Finset.sup_insert]
  omega

theorem prefix_rank (hv : J.valid) (hs : Prefix s) (hne : s.Nonempty) :
    Module.finrank ℝ ↥(s.sup J.space) = (∑ i ∈ s, extra J i) + 1 := by
  induction s using Finset.induction_on_max with
  | empty => simp at hne
  | insert i s hm ih =>
    have hp := preceding hs hm
    by_cases hi : i.val = 0
    · rw [empty_before_root hi hm, Finset.sup_insert, Finset.sup_empty, sup_bot_eq]
      simpa using extra_dim hv i
    have hpos : 0 < i.val := Nat.pos_of_ne_zero hi
    have hpar := (hp _).mpr (hv.2.2.2 i hpos).1
    rw [rank_step hv hpos hp, ih (prefix_of_preceding hp) ⟨_, hpar⟩,
      Finset.sum_insert (show i ∉ s by simp [hp])]
    omega

theorem full_span (hv : J.valid) : Finset.univ.sup J.space = ⊤ := by
  simpa [Finset.sup_eq_iSup] using hv.2.1

/-- The total number of new dimensions includes d-1 for the root too. -/
theorem sum_extra (hv : J.valid) : ∑ i, extra J i = n - 1 := by
  have hn : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hv.1⟩, Finset.mem_univ _⟩
  have h := prefix_rank hv (fun _ _ _ _ => Finset.mem_univ _) hn
  rw [full_span hv, finrank_top, show Module.finrank ℝ (Vec n) = n by simp [Vec]] at h
  omega

theorem aggregate {F : Fin k → Set (Vec n)} (hF : ∀ i ∈ s, Fits J i (F i)) :
    IsZone (∑ i ∈ s, F i) ∧ ambient (∑ i ∈ s, F i) = s.sup J.space := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sup_empty]
    exact ⟨isZone_zero n, Submodule.span_zero⟩
  | insert i s hi ih =>
    obtain ⟨hz, ha⟩ := ih fun j hj => hF j (Finset.mem_insert_of_mem hj)
    have hf := hF i (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert hi, Finset.sup_insert,
      ambient_add hf.isZone.base.zero hz.base.zero, hf.space, ha]
    exact ⟨hf.isZone.add hz, rfl⟩

/-- Give a returned segment to the unique parent. No change is needed
at any other vertex of the prefix. -/
theorem give_parent {F : Fin k → Set (Vec n)} {e : Vec n}
    (hF : ∀ j ∈ s, Fits J j (F j)) (hp : J.parent i ∈ s)
    (hlt : J.parent i < i) (he : line e = J.edge i)
    (hle : J.edge i ≤ J.space (J.parent i)) (t : ℝ) :
    ∃ G : Fin k → Set (Vec n), (∀ j ∈ s, Fits J j (G j)) ∧
      ∑ j ∈ s, G j = (∑ j ∈ s, F j) + seg (t • e) := by
  let G := fun j => F j + if J.parent i = j then seg (t • e) else 0
  refine ⟨G, ?_, ?_⟩
  · intro j hj
    by_cases h : J.parent i = j
    · subst j
      simpa [G] using (hF _ hp).add_return hlt he hle t
    · simpa [G, h] using hF j hj
  · simp [G, Finset.sum_add_distrib, hp]

/-- All the vertices still present can be reduced with their original
budgets. The d intervals are given by an arbitrary list. The dimension
equation and fullness force independence modulo the remaining spaces. -/
def Ready (J : Joined n k) (s : Finset (Fin k)) : Prop :=
  ∀ {d : ℕ} (F : Fin k → Set (Vec n)) (b : Fin d → Vec n),
    (∀ j ∈ s, Fits J j (F j)) → Module.finrank ℝ ↥(s.sup J.space) + d = n →
    Body ((∑ j ∈ s, F j) + zone b) →
    Reduces (∑ j ∈ s, budget J j) ((∑ j ∈ s, F j) + zone b)

/-- At an endpoint keep all previously detached intervals and append the
new ones. Only the segment on the shared line enters the parent's list. -/
theorem after_return {F : Fin k → Set (Vec n)} {e : Vec n} {b : Fin d → Vec n}
    (ih : Ready J s) (hF : ∀ j ∈ s, Fits J j (F j)) (hp : J.parent i ∈ s)
    (hlt : J.parent i < i) (he : line e = J.edge i)
    (hle : J.edge i ≤ J.space (J.parent i))
    (hd : Module.finrank ℝ ↥(s.sup J.space) + d + extra J i = n)
    (X : Set (Vec n)) (hX : Body X)
    (hr : Returns ((∑ j ∈ s, F j) + zone b) e (extra J i) X) :
    Reduces (∑ j ∈ s, budget J j) X := by
  obtain ⟨t, _, c, rfl⟩ := hr
  obtain ⟨G, hG, hsum⟩ := give_parent hF hp hlt he hle t
  obtain ⟨a, ha⟩ := zone_add b c
  have heq : (∑ j ∈ s, G j) + zone a =
      (∑ j ∈ s, F j) + zone b + seg (t • e) + zone c := by
    rw [hsum, ← ha]
    ac_rfl
  rw [← heq] at hX ⊢
  exact ih G a hG (by omega) hX

theorem child_step (hA : ∀ p, AttachClaim n p) (hP : PlaneClaim n)
    (hv : J.valid) (hc : J.counted i ∨ Module.finrank ℝ (J.space i) = 2)
    (hi : 0 < i.val) (hs : ∀ j, j ∈ s ↔ j < i)
    (ih : Ready J s) : Ready J (insert i s) := by
  intro d F b hF hd h
  have hne : i ∉ s := by simp [hs]
  obtain ⟨hlt, hone, hle, hmeet⟩ := hv.2.2.2 i hi
  have hp := (hs _).mpr hlt
  have hPrev : ∀ j ∈ s, Fits J j (F j) :=
    fun j hj => hF j (Finset.mem_insert_of_mem hj)
  obtain ⟨hQ, hspan⟩ := aggregate hPrev
  obtain ⟨e, hem, he⟩ := (J.edge i).ne_bot_iff.mp
    (fun h0 => by rw [h0, finrank_bot] at hone; omega)
  have hline : line e = J.edge i :=
    (eq_span_singleton_of_mem_of_finrank_eq_one hone hem he).symm
  have heQ : line e ≤ ambient (∑ j ∈ s, F j) := by
    rw [hline, hspan]
    exact hle.trans (Finset.le_sup hp)
  have heU : line e ≤ J.space i := by
    rw [hline, ← hmeet]
    exact inf_le_left
  rw [rank_step hv hi hs] at hd
  have hd' : Module.finrank ℝ ↥(s.sup J.space) + d + extra J i = n := by omega
  have hFi := hF i (Finset.mem_insert_self _ _)
  obtain ⟨m, a, ha, hlines⟩ := hFi.list
  have hcov : line e ⊔ ambient (range a) = J.space i := by
    rw [← ambient_zone, ← ha, hFi.space, sup_eq_right.mpr heU]
  rw [Finset.sum_insert (f := F) hne, ha, add_assoc, add_comm (zone a)] at h ⊢
  rw [Finset.sum_insert hne]
  have hat := attach_intervals hQ he heQ (extra_dim hv i) hcov
    (by rw [hspan]; exact hd') h
  have ht := vertex_tree hA hP hv hc hat (child_count hi hline hlines)
  exact graft ht (after_return ih hPrev hp hlt hline hle hd')

theorem prefix_ready (hA : ∀ p, AttachClaim n p) (hP : PlaneClaim n) (hC : CompressClaim n)
    (hv : J.valid) (hc : ∀ i, J.counted i ∨ Module.finrank ℝ (J.space i) = 2)
    (hs : Prefix s) (hne : s.Nonempty) : Ready J s := by
  induction s using Finset.induction_on_max with
  | empty => simp at hne
  | insert i s hm ih =>
    by_cases hi : i.val = 0
    · rw [empty_before_root hi hm]
      intro F b hF hd hb
      rw [Finset.sup_insert, Finset.sup_empty, sup_bot_eq] at hd
      simp at hb ⊢
      exact root_tree hA hP hC hv (hc i) hi (hF i (by simp)) hd hb
    have hp := preceding hs hm
    have hpos := Nat.pos_of_ne_zero hi
    exact child_step hA hP hv (hc i) hpos hp
      (ih (prefix_of_preceding hp) ⟨_, (hp _).mpr (hv.2.2.2 i hpos).1⟩)

theorem counted_budget (hv : J.valid) (hc : ∀ i, J.counted i) :
    ∑ i, budget J i = 2 * (n - 1) := by
  rw [← sum_extra hv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [budget, ite_eq_left (hc i)]

theorem total_eq (J : Joined n k) : J.total = ∑ i, zone (J.generators i) := by
  ext x
  simp [Joined.total, Set.mem_fintype_sum]

end JoinedTree

open JoinedTree

/-- Corollary 3.2 with a common depth allowance for all branches.
A counted vertex contributes twice its dimension minus two. An exempt
plane contributes the original outside direction count minus one, with
one root direction reserved for the base when the root is exempt. -/
theorem joined_tree_bound {n k : ℕ} (hA : ∀ p, AttachClaim n p)
    (hP : PlaneClaim n) (hC : CompressClaim n)
    (J : Joined n k) (hv : J.valid)
    (hc : ∀ i, J.counted i ∨ Module.finrank ℝ (J.space i) = 2) :
    Reduces (∑ i, budget J i) J.total := by
  let F := fun i => zone (J.generators i)
  have hF : ∀ i ∈ Finset.univ, Fits J i (F i) := fun i _ => original J i
  have hb : Body (∑ i, F i) := by
    obtain ⟨⟨_, a, ha⟩, hs⟩ := aggregate hF
    rw [ha, ambient_zone, full_span hv] at hs
    rw [ha]
    exact Zono.body hs
  have hs : Prefix (Finset.univ : Finset (Fin k)) := fun _ _ _ _ => Finset.mem_univ _
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hv.1⟩, Finset.mem_univ _⟩
  have h := prefix_ready hA hP hC hv hc hs hne F (Fin.elim0 : Fin 0 → Vec n) hF
    (by rw [full_span hv, finrank_top]; simp [Vec]) (by rw [zone_nil, add_zero]; exact hb)
  rw [zone_nil, add_zero] at h
  rw [total_eq]
  exact h

/-- Corollary 3.2 for sums on a rooted tree of spaces joined along lines. -/
theorem joined_tree (hA : ∀ n p : ℕ, AttachClaim n p) (hP : ∀ n, PlaneClaim n)
    (hC : ∀ n, CompressClaim n) : Goals.trees := by
  intro n k _ J hv hc
  have ht := joined_tree_bound (hA n) (hP n) (hC n) J hv hc
  refine ⟨⟨_, ht⟩, fun h => ?_⟩
  rw [← counted_budget hv h]
  exact ht

end Zonotope
