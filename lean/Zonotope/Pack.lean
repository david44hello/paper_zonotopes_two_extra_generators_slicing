-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.Block

@[expose] public section
noncomputable section

open Set
open scoped Pointwise
namespace Zonotope

variable {n m p : ℕ}

/-- Taking the symmetric zonotope preserves the span of its generators. -/
theorem ambient_zone (a : Fin m → Vec n) :
    ambient (zone a) = ambient (range a) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨c, _, rfl⟩
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  · apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    refine ⟨fun j => if i = j then 1 else 0, Zono.mem_box.mpr ?_, ?_⟩
    · intro j
      split <;> simp
    simp [ite_smul]

namespace Pack

theorem seg_zero : seg (0 : Vec n) = 0 := by
  rw [seg, neg_zero, segment_same, Set.singleton_zero]

theorem seg_smul (e : Vec n) (s : ℝ) : seg (s • e) = s • seg e := by
  let L : Vec n →ₗ[ℝ] Vec n := s • LinearMap.id
  change seg (s • e) = L.toAffineMap '' segment ℝ (-e) e
  rw [image_segment]
  simp [seg, L]

/-- Nonnegative lengths on a common line add under Minkowski addition. -/
theorem seg_add (e : Vec n) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    seg (s • e) + seg (t • e) = seg ((s+t) • e) := by
  rw [seg_smul, seg_smul, seg_smul, (convex_segment (-e) e).add_smul hs ht]

theorem seg_abs (e : Vec n) (s : ℝ) : seg (s • e) = seg (|s| • e) := by
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, neg_smul, seg, seg, neg_neg, segment_symm]

theorem zone_cons (x : Vec n) (a : Fin m → Vec n) :
    zone (Fin.cons x a) = seg x + zone a := by
  rw [Zono.eq_add_segment_tail, add_comm]
  simp only [Fin.cons_zero, Fin.cons_succ, seg]

theorem lines_zero (a : Fin m → Vec n) : linesOf (Fin.cons 0 a) = linesOf a := by
  ext L
  simp [linesOf, Fin.exists_fin_succ]

theorem lines_cons {x : Vec n} (hx : x ≠ 0) (a : Fin m → Vec n) :
    linesOf (Fin.cons x a) = insert (line x) (linesOf a) := by
  ext L
  simp [linesOf, Fin.exists_fin_succ, hx, line]

theorem finite_lines (a : Fin m → Vec n) : (linesOf a).Finite := by
  apply (finite_range (fun i => line (a i))).subset
  rintro L ⟨i, _, rfl⟩
  exact mem_range_self i

theorem lines_empty (a : Fin 0 → Vec n) : linesOf a = ∅ := by
  ext L
  simp [linesOf]

/-- Remove all entries in the chosen direction before counting the others.
The bound on the remaining list allows induction even with duplicate entries. -/
private theorem peel (a : Fin m → Vec n) (e : Vec n) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ k ≤ m, ∃ b : Fin k → Vec n,
      zone a = seg (t • e) + zone b ∧ linesOf b = linesOf a \ {line e} := by
  induction m with
  | zero =>
    refine ⟨0, le_rfl, 0, le_rfl, a, ?_, ?_⟩
    · rw [zero_smul, seg_zero, zero_add]
    · simp [lines_empty]
  | succ m ih =>
    obtain ⟨x, c, rfl⟩ : ∃ x, ∃ c : Fin m → Vec n, a = Fin.cons x c :=
      ⟨_, _, (Fin.cons_self_tail a).symm⟩
    obtain ⟨t, ht, k, hk, b, hz, hl⟩ := ih c
    rw [zone_cons, hz]
    by_cases hx : x = 0
    · subst x
      exact ⟨t, ht, k, Nat.le.step hk, b, by rw [seg_zero, zero_add], by rw [lines_zero, hl]⟩
    rw [lines_cons hx]
    by_cases h : line x = line e
    · have hmem : x ∈ line e := h ▸ (Submodule.mem_span_singleton_self x : x ∈ line x)
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
      refine ⟨|r| + t, add_nonneg (abs_nonneg r) ht, k, Nat.le.step hk, b, ?_, ?_⟩
      · rw [← hr, seg_abs e r, ← add_assoc, seg_add e (abs_nonneg r) ht]
      · rw [hl, h]
        ext L
        simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
        tauto
    refine ⟨t, ht, k+1, Nat.succ_le_succ hk, Fin.cons x b, ?_, ?_⟩
    · rw [zone_cons, add_left_comm]
    · rw [lines_cons hx, hl]
      ext L
      simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
      grind

end Pack

open Pack

/-- Combine every nonzero direction exactly once. In the nonzero head case,
first remove all parallel entries from the tail, then compress the remainder. -/
theorem compress_claim (n : ℕ) : CompressClaim n := by
  intro m a
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => exact ⟨0, a, by simp [lines_empty], rfl, rfl⟩
    | succ m =>
      obtain ⟨x, c, rfl⟩ : ∃ x, ∃ c : Fin m → Vec n, a = Fin.cons x c :=
        ⟨_, _, (Fin.cons_self_tail a).symm⟩
      by_cases hx : x = 0
      · subst x
        rw [zone_cons, seg_zero, zero_add, lines_zero]
        exact ih m (Nat.lt_succ_self _) c
      obtain ⟨t, ht, k, hk, b, hz, hl⟩ := peel c x
      obtain ⟨l, d, hcount, hzone, hlines⟩ := ih k (Nat.lt_succ_of_le hk) b
      have hnew : line x ∉ linesOf b := by rw [hl]; simp
      have heq : linesOf (Fin.cons x c) = insert (line x) (linesOf b) := by
        rw [lines_cons hx, hl, insert_sdiff_singleton]
      have hpos : 0 < 1 + t := add_pos_of_pos_of_nonneg one_pos ht
      refine ⟨l+1, Fin.cons ((1+t) • x) d, ?_, ?_, ?_⟩
      · rw [heq, ncard_insert_of_notMem hnew (finite_lines b), hcount]
      · have hmerge : seg x + seg (t • x) = seg ((1+t) • x) := by
          simpa only [one_smul] using seg_add x zero_le_one ht
        rw [zone_cons, hz, ← add_assoc, hmerge, hzone, zone_cons]
      · rw [heq, lines_cons (smul_ne_zero hpos.ne' hx), hlines]
        rw [show line ((1+t) • x) = line x from
          Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hpos.ne') x]

/-- Absorb the distinguished direction and compress the other directions. -/
theorem strip_claim (n : ℕ) : StripClaim n := by
  intro m a e _
  obtain ⟨t, ht, k, _, b, hz, hl⟩ := peel a e
  obtain ⟨l, d, hcount, hzone, hlines⟩ := compress_claim n b
  exact ⟨t, ht, l, d, by rw [hcount, hl]; rfl, by rw [hz, hzone], hlines.symm.trans hl⟩

namespace Pack

variable {P : Set (Vec n)} {e : Vec n} {U : Submodule ℝ (Vec n)} {a : Fin m → Vec n}

/-- Extend the distinguished vector within the given generators. Retain the
indices of the chosen columns so that even repeated input vectors are safe. -/
private theorem select_columns (ha : Attached P e p U a) :
    ∃ f : Fin (p+1) → Vec n, LinearIndependent ℝ f ∧ ambient (range f) = U ∧
      f 0 = e ∧ ∃ i : Fin p ↪ Fin m, ∀ j, a (i j) = f j.succ := by
  classical
  have he : LinearIndepOn ℝ id {e} := (linearIndepOn_singleton_iff ℝ).mpr ha.ne
  obtain ⟨B, hB, heB, hspan, hind⟩ := exists_linearIndepOn_id_extension he
    (show {e} ⊆ insert e (range a) by simp)
  have hU : ambient B = U := by
    have h := Submodule.span_eq_of_le (ambient B) hspan (Submodule.span_mono hB)
    rw [← h, Submodule.span_insert]
    exact ha.cover
  let := (((finite_range a).insert e).subset hB).fintype
  have hli : LinearIndependent ℝ (Subtype.val : B → Vec n) := hind
  have hcard : Fintype.card B = p+1 := by
    rw [← finrank_span_eq_card hli, Subtype.range_val]
    change Module.finrank ℝ (ambient B) = p+1
    rw [hU, ha.dim]
  let b : B := ⟨e, heB (mem_singleton e)⟩
  let d := (Fintype.equivFinOfCardEq hcard).symm
  let E : Fin (p+1) ≃ B := d.trans (Equiv.swap (d 0) b)
  have h0 : E 0 = b := Equiv.swap_apply_left _ _
  let f : Fin (p+1) → Vec n := Subtype.val ∘ E
  have hf : Function.Injective f := Subtype.val_injective.comp E.injective
  have hf0 : f 0 = e := congrArg Subtype.val h0
  refine ⟨f, hli.comp E E.injective, ?_, hf0, ?_⟩
  · rw [show range f = B from (E.surjective.range_comp Subtype.val).trans Subtype.range_val]
    exact hU
  have htail (j : Fin p) : f j.succ ∈ range a := by
    have hj : f j.succ ∈ insert e (range a) := hB (E j.succ).property
    exact (mem_insert_iff.mp hj).resolve_left fun h =>
      j.succ_ne_zero (hf (h.trans hf0.symm))
  choose i hi using htail
  have hi' : Function.Injective i := by
    intro j k hjk
    apply Fin.succ_injective p
    apply hf
    rw [← hi, ← hi, hjk]
  exact ⟨⟨i, hi'⟩, hi⟩

/-- Use the selected basis as a matrix of columns in the original space. -/
theorem chart_of_attached (ha : Attached P e p U a) :
    ∃ A : Vec (p+1) →ₗ[ℝ] Vec n, Chart P e A ∧ LinearMap.range A = U ∧
      ∃ i : Fin p ↪ Fin m, ∀ j, a (i j) = ordinary A j := by
  obtain ⟨f, hli, hspan, h0, i, hi⟩ := select_columns ha
  let A := (Zono.matrix f).mulVecLin
  have hr : LinearMap.range A = U := (Matrix.range_mulVecLin _).trans hspan
  have haxis (j) : A (axis j) = f j := Matrix.mulVec_single_one (Zono.matrix f) j
  refine ⟨A, ⟨ha.base, ?_, (haxis 0).trans h0, ?_, ?_⟩, hr, i, fun j => ?_⟩
  · exact (Matrix.mulVec_injective_iff (M := Zono.matrix f)).mpr hli
  · rw [hr, ha.meet]
  · rw [hr, ha.total]
  · exact (hi j).trans (haxis j.succ).symm

/-- Minkowski sum form of a zonotope, for reindexing and padding. -/
theorem zone_sum (a : Fin m → Vec n) : zone a = ∑ i, seg (a i) := by
  induction m with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty, ← Set.singleton_zero]
    ext x
    constructor
    · rintro ⟨c, _, rfl⟩
      simp
    · rintro rfl
      exact ⟨0, Zono.mem_box.mpr (fun i => Fin.elim0 i), by simp⟩
  | succ m ih =>
    rw [Zono.eq_add_segment_tail, ih, Fin.sum_univ_succ, add_comm]

/-- Permute the selected indices into the first summand, filling unused
positions in the second summand with zeros. No nonzero term is discarded. -/
private theorem padded (hm : m ≤ p+2) (i : Fin p ↪ Fin m)
    (ha : ∀ j, a j ∈ U) :
    ∃ x ∈ U, ∃ y ∈ U, zone a = zone (a ∘ i) + seg x + seg y := by
  obtain ⟨d⟩ : Nonempty (Fin m ↪ Fin p ⊕ Fin 2) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hm)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (d ∘ i) Sum.inl
    (d.injective.comp i.injective) Sum.inl_injective
  let j := d.trans σ.toEmbedding
  let f := Function.extend j a (fun _ => 0)
  have hf (k) : f (j k) = a k := j.injective.extend_apply _ _ k
  have hz (k) (hk : k ∉ range j) : f k = 0 := Function.extend_apply' _ _ k hk
  have hU (k) : f k ∈ U := by
    by_cases h : k ∈ range j
    · obtain ⟨t, rfl⟩ := h
      rw [hf]
      exact ha t
    · rw [hz k h]
      exact U.zero_mem
  have hleft (k : Fin p) : f (.inl k) = (a ∘ i) k := by
    rw [← show j (i k) = Sum.inl k from hσ k, hf]
    rfl
  refine ⟨_, hU (.inr 0), _, hU (.inr 1), ?_⟩
  calc
    zone a = ∑ k, seg (a k) := zone_sum a
    _ = ∑ k, seg (f k) := Fintype.sum_of_injective j j.injective _ _
      (fun k hk => by rw [hz k hk, seg_zero]) (fun k => by rw [hf])
    _ = _ := by
      rw [Fintype.sum_sum_type, Fin.sum_univ_two, ← add_assoc, zone_sum]
      simp only [hleft]

/-- A short attachment has a chart with at most two extra columns. -/
theorem block_of_short (ha : Attached P e p U a) (hm : m ≤ p+2) :
    ∃ A : Vec (p+1) →ₗ[ℝ] Vec n, Chart P e A ∧
      ∃ u v, P + zone a = block P A u v := by
  obtain ⟨A, hA, hr, i, hi⟩ := chart_of_attached ha
  have hmem (j) : a j ∈ U := by
    rw [← ha.cover]
    exact (le_sup_right : ambient (range a) ≤ line e ⊔ ambient (range a))
      (Submodule.subset_span (mem_range_self j))
  obtain ⟨x, hx, y, hy, hz⟩ := padded hm i hmem
  rw [← hr] at hx hy
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  refine ⟨A, hA, u, v, ?_⟩
  rw [hz, show a ∘ i = ordinary A from funext hi, block, pair_eq_add_segments,
    ← add_assoc, ← add_assoc]

theorem zero_mem_seg (x : Vec n) : (0 : Vec n) ∈ seg x := by
  rw [seg, centered_segment_eq_image]
  exact ⟨0, by simp, zero_smul _ _⟩

theorem base_add_seg (hP : BasePoly P) (x : Vec n) : BasePoly (P + seg x) := by
  have hc : IsCompact (seg x) := by
    rw [seg, centered_segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  exact ⟨hP.slabs.add_segment _, hP.compact.add hc, hP.convex.add (convex_segment _ _),
    Set.mem_add.mpr ⟨0, hP.zero, 0, zero_mem_seg x, add_zero _⟩⟩

/-- The span after adding one segment to a set containing the origin. -/
theorem ambient_add_seg (hP : (0 : Vec n) ∈ P) (x : Vec n) :
    ambient (P + seg x) = ambient P ⊔ line x := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨y, hy, z, hz, rfl⟩
    apply Submodule.add_mem
    · exact (le_sup_left : ambient P ≤ ambient P ⊔ line x) (Submodule.subset_span hy)
    · rw [seg, centered_segment_eq_image] at hz
      obtain ⟨s, _, rfl⟩ := hz
      exact (le_sup_right : line x ≤ ambient P ⊔ line x)
        (Submodule.mem_span_singleton.mpr ⟨s, rfl⟩)
  · apply sup_le
    · exact Submodule.span_mono fun y hy =>
        Set.mem_add.mpr ⟨y, hy, 0, zero_mem_seg x, add_zero y⟩
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      exact Submodule.subset_span (Set.mem_add.mpr
        ⟨0, hP, x, right_mem_segment ℝ _ _, zero_add x⟩)

/-- Absorbing the removed segment does not change either space in the
attachment. This also covers the case of a zero length. -/
theorem absorb {k : ℕ} {b : Fin k → Vec n} {t : ℝ}
    (ha : Attached P e p U a) (hz : zone a = seg (t • e) + zone b) :
    Attached (P + seg (t • e)) e p U b := by
  have hline : line (t • e) ≤ line e := Submodule.span_singleton_smul_le ℝ t e
  have hP : ambient (P + seg (t • e)) = ambient P := by
    rw [ambient_add_seg ha.base.zero]
    exact sup_eq_left.mpr (hline.trans (ha.meet ▸ inf_le_right : line e ≤ ambient P))
  refine ⟨base_add_seg ha.base _, ha.ne, ha.dim, by rw [hP, ha.meet],
    by rw [hP, ha.total], ?_⟩
  have hzero : (0 : Vec n) ∈ zone b := by
    refine ⟨0, Zono.mem_box.mpr fun _ => ?_, by simp⟩
    simp
  have h := ha.cover
  rw [← ambient_zone, hz, add_comm, ambient_add_seg hzero, ambient_zone,
    sup_comm (ambient (range b)), ← sup_assoc, sup_eq_left.mpr hline] at h
  exact h

/-- Fold the absorbed length into each returned length, retaining the
entire slide tree and its original depth bound. -/
theorem restore {t : ℝ} {D : ℕ} {K : Set (Vec n)} (ht : 0 ≤ t)
    (h : Tree (Returns (P + seg (t • e)) e p) D K) :
    Tree (Returns P e p) D K := by
  induction h with
  | leaf hK hret =>
    obtain ⟨s, hs, b, hb⟩ := hret
    exact .leaf hK ⟨t+s, add_nonneg ht hs, b, by rw [hb, add_assoc P, seg_add e ht hs]⟩
  | node h _ _ il ir => exact .node h il ir

end Pack

/-- Geometric preprocessing for Proposition 3.1. Only the coordinate
block problem carries a slide cost. -/
theorem attach_from_block (n p : ℕ) (h : BlockClaim n p) : AttachClaim n p := by
  intro m P e U a ha hcount
  obtain ⟨t, ht, k, b, hk, hz, _⟩ := strip_claim n a e ha.ne
  obtain ⟨A, hA, u, v, heq⟩ := block_of_short (absorb ha hz) (hk.trans_le hcount)
  rw [hz, ← add_assoc, heq]
  exact restore ht (h hA u v)

end Zonotope
