-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Inputs.Published
public import Zonotope.Block
public import Zonotope.MixedSlide

@[expose] public section
noncomputable section

open Set
open scoped Pointwise
namespace Zonotope

namespace Ordinary

variable {n m p q D : ℕ} {P K : Set (Vec n)} {e : Vec n}

/-- Prepending a generator adds exactly its symmetric interval. -/
theorem zone_cons (x : Vec n) (a : Fin m → Vec n) :
    zone (Fin.cons x a) = zone a + seg x := by
  rw [Zono.eq_add_segment_tail]
  simp [seg]

/-- A terminal interval in the enlarged base can be returned as a new interval. -/
theorem returns_interval {x : Vec n} (h : Returns (P + seg x) e q K) :
    Returns P e (q+1) K := by
  obtain ⟨t, ht, a, rfl⟩ := h
  refine ⟨t, ht, Fin.cons x a, ?_⟩
  rw [zone_cons]
  ac_rfl

theorem tree_interval {x : Vec n} (h : Tree (Returns (P + seg x) e q) D K) :
    Tree (Returns P e (q+1)) D K := by
  induction h with
  | leaf hb hr => exact Tree.leaf hb (returns_interval hr)
  | node s _ _ hl hr => exact Tree.node s hl hr

theorem pad {T : Set (Vec n) → Prop} (h : Tree T D K) : Tree T (D+1) K := by
  induction h with
  | leaf hb hr => exact Tree.leaf hb hr
  | node s _ _ hl hr => exact Tree.node s hl hr

/-- Removing any one column gives a Minkowski sum with its segment. -/
theorem zone_erase (a : Fin (q+1) → Vec n) (i : Fin (q+1)) :
    zone a = zone (a ∘ i.succAbove) + seg (a i) := by
  rw [seg, centered_segment_eq_image]
  ext x
  rw [Set.mem_add]
  constructor
  · rintro ⟨c, hc, rfl⟩
    have h := Zono.mem_box.mp hc
    refine ⟨_, ⟨c ∘ i.succAbove, Zono.mem_box.mpr fun j => h _, rfl⟩,
      _, ⟨c i, h i, rfl⟩, ?_⟩
    simp only [Function.comp_apply]
    rw [Fin.sum_univ_succAbove _ i, add_comm]
  rintro ⟨_, ⟨c, hc, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
  refine ⟨i.insertNth t c, Zono.mem_box.mpr ?_, ?_⟩
  · rw [Fin.forall_iff_succAbove i]
    simpa using And.intro ht (Zono.mem_box.mp hc)
  simp only [Function.comp_apply]
  rw [Fin.sum_univ_succAbove _ i, add_comm]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

theorem outside_le (e : Vec n) (a : Fin m → Vec n) : outside e a ≤ m := by
  have sub : linesOf a \ {line e} ⊆ (fun i => line (a i)) '' univ := by
    rintro L ⟨⟨i, _, rfl⟩, _⟩
    exact ⟨i, mem_univ _, rfl⟩
  exact (ncard_le_ncard sub).trans ((ncard_image_le (finite_univ : (univ : Set (Fin m)).Finite)).trans
    (by simp [ncard_univ]))

theorem ambient_add {Q : Set (Vec n)} (hp : (0 : Vec n) ∈ P) (hq : (0 : Vec n) ∈ Q) :
    ambient (P + Q) = ambient P ⊔ ambient Q := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact Submodule.mem_sup.mpr
      ⟨x, Submodule.subset_span hx, y, Submodule.subset_span hy, rfl⟩
  exact sup_le
    (Submodule.span_mono fun x hx => by simpa using Set.add_mem_add hx hq)
    (Submodule.span_mono fun y hy => by simpa using Set.add_mem_add hp hy)

theorem zero_mem_seg (x : Vec n) : (0 : Vec n) ∈ seg x := by
  rw [seg, centered_segment_eq_image]
  exact ⟨0, by simp, zero_smul _ _⟩

theorem ambient_seg (x : Vec n) : ambient (seg x) = line x := by
  apply le_antisymm
  · rw [seg, centered_segment_eq_image]
    apply Submodule.span_le.mpr
    rintro _ ⟨t, _, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨t, rfl⟩
  exact Submodule.span_mono (singleton_subset_iff.mpr (right_mem_segment ℝ _ _))

theorem base_add_seg (hp : BasePoly P) (x : Vec n) : BasePoly (P + seg x) := by
  refine ⟨hp.slabs.add_segment x, hp.compact.add ?_, hp.convex.add (convex_segment _ _),
    by simpa using Set.add_mem_add hp.zero (zero_mem_seg x)⟩
  rw [seg, centered_segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

theorem base_add_zone (hp : BasePoly P) (a : Fin m → Vec n) : BasePoly (P + zone a) := by
  induction m with
  | zero =>
    have hz : zone a = 0 := by
      ext x
      constructor
      · rintro ⟨c, _, rfl⟩
        simp
      rintro rfl
      exact ⟨0, Zono.mem_box.mpr fun i => Fin.elim0 i, by simp⟩
    rwa [hz, add_zero]
  | succ m ih =>
    rw [Zono.eq_add_segment_tail, ← add_assoc]
    exact base_add_seg (ih _) _

theorem zero_mem_zone (a : Fin m → Vec n) : (0 : Vec n) ∈ zone a :=
  ⟨0, Zono.mem_box.mpr (fun _ => by simp), by simp⟩

theorem ambient_zone (a : Fin m → Vec n) : ambient (zone a) = ambient (range a) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨c, _, rfl⟩
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j))
  apply Submodule.span_mono
  rintro _ ⟨j, rfl⟩
  refine ⟨fun k => if j = k then 1 else 0, Zono.mem_box.mpr ?_, ?_⟩
  · intro k
    split <;> simp
  simp [ite_smul]

theorem ambient_cons (x : Vec n) (a : Fin m → Vec n) :
    ambient (range (Fin.cons x a)) = ambient (range a) ⊔ line x := by
  rw [← ambient_zone, zone_cons, ambient_add (zero_mem_zone a) (zero_mem_seg x),
    ambient_seg, ambient_zone]

variable {A : Vec (p+1) →ₗ[ℝ] Vec n}

/-- An ordinary coordinate descends through the sum map because the base and
the chart meet only on the distinguished line. -/
theorem coordinate (h : Chart P e A) (i : Fin p) :
    ∃ f : Vec n →ₗ[ℝ] ℝ, ambient P ≤ LinearMap.ker f ∧ ∀ x, f (A x) = x i.succ := by
  let W := ambient P
  let G := A.coprod W.subtype
  have hs : Function.Surjective G := by
    apply LinearMap.range_eq_top.mp
    rw [show G = A.coprod W.subtype from rfl, LinearMap.range_coprod, Submodule.range_subtype]
    exact h.total
  let g := (LinearMap.proj i.succ : Vec (p+1) →ₗ[ℝ] ℝ).comp (LinearMap.fst ℝ (Vec (p+1)) W)
  have hk : LinearMap.ker G ≤ LinearMap.ker g := by
    rintro ⟨x, w⟩ hx
    change A x + (w : Vec n) = 0 at hx
    change x i.succ = 0
    have he : A x ∈ line e := by
      rw [← h.meet]
      refine ⟨⟨x, rfl⟩, ?_⟩
      rw [eq_neg_of_add_eq_zero_left hx]
      exact W.neg_mem w.property
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp he
    rw [← h.first, ← map_smul] at hc
    rw [← h.injective hc]
    simp [axis]
  let f : Vec n →ₗ[ℝ] ℝ := G.liftOfSurjective hs ⟨g, hk⟩
  have hf (x : Vec (p+1)) (w : W) : f (A x + w) = x i.succ :=
    LinearMap.equivOfSurjective_apply hs hk (m := (x, w))
  exact ⟨f, fun w hw => LinearMap.mem_ker.mpr (by simpa using hf 0 ⟨w, hw⟩),
    fun x => by simpa using hf x 0⟩

variable {f : Vec n →ₗ[ℝ] ℝ}

/-- The base and the cut of the chart span the whole coordinate hyperplane. -/
theorem cut_span (h : Chart P e A) (hw : ambient P ≤ LinearMap.ker f) :
    ambient P ⊔ (LinearMap.range A ⊓ LinearMap.ker f) = LinearMap.ker f := by
  rw [← sup_inf_assoc_of_le _ hw, sup_comm, h.total, top_inf_eq]

theorem cut_dim (h : Chart P e A) (hw : ambient P ≤ LinearMap.ker f) (hn : f ≠ 0) :
    Module.finrank ℝ ↥(LinearMap.range A ⊓ LinearMap.ker f) = p := by
  have ht : LinearMap.range A ⊔ LinearMap.ker f = ⊤ :=
    top_unique (h.total.ge.trans (sup_le_sup_left hw _))
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A) (LinearMap.ker f)
  have hk := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  rw [ht, finrank_top, ← hk, LinearMap.finrank_range_of_inj h.injective,
    Module.finrank_pi, Fintype.card_fin] at hd
  omega

theorem cut_meet (h : Chart P e A) (hw : ambient P ≤ LinearMap.ker f) :
    (LinearMap.range A ⊓ LinearMap.ker f) ⊓ ambient P = line e := by
  rw [inf_assoc, inf_eq_right.mpr hw, h.meet]

theorem first_ne (h : Chart P e A) : e ≠ 0 := by
  rw [← h.first]
  intro hzero
  have ha : (axis 0 : Vec (p+1)) = 0 := h.injective (hzero.trans (map_zero _).symm)
  have := congrFun ha 0
  simp [axis] at this

theorem transverse {x : Vec n} (hx : f x ≠ 0) : IsCompl (LinearMap.ker f) (line x) := by
  have hx₀ : x ≠ 0 := fun he => hx (by rw [he, map_zero])
  apply Module.Dual.isCompl_ker_of_disjoint_of_ne_bot
  · exact Submodule.disjoint_span_singleton_of_notMem (show x ∉ LinearMap.ker f from hx)
  · exact mt Submodule.span_singleton_eq_bot.mp hx₀

/-- A transverse segment enlarges the base by one dimension. The chart cut
still meets the enlarged base precisely in the distinguished line. -/
theorem cut_attach {B : Vec (q+1+1) →ₗ[ℝ] Vec n} (h : Chart P e B)
    (hw : ambient P ≤ LinearMap.ker f) {x : Vec n} (hx : f x ≠ 0) {a : Fin m → Vec n}
    (ha : line e ⊔ ambient (range a) = LinearMap.range B ⊓ LinearMap.ker f) :
    Attached (P + seg x) e q (LinearMap.range B ⊓ LinearMap.ker f) a := by
  have hc := transverse hx
  have hn : f ≠ 0 := fun he => hx (by rw [he]; rfl)
  have hs : ambient (P + seg x) = ambient P ⊔ line x := by
    rw [ambient_add h.base.zero (zero_mem_seg x), ambient_seg]
  refine ⟨base_add_seg h.base x, first_ne h, cut_dim h hw hn, ?_, ?_, ha⟩
  · rw [hs, inf_assoc, sup_comm (ambient P), ← inf_sup_assoc_of_le _ hw, hc.inf_eq_bot,
      bot_sup_eq, h.meet]
  · rw [hs, ← sup_assoc, sup_comm _ (ambient P), cut_span h hw, hc.sup_eq_top]

theorem sum_axis (z : Vec m) : ∑ j, z j • axis j = z := by
  simpa only [Pi.basisFun_repr, Pi.basisFun_apply, axis] using (Pi.basisFun ℝ (Fin m)).sum_repr z

variable {B : Vec (q+1+1) →ₗ[ℝ] Vec n}

/-- The distinguished axis and the other ordinary axes span the chart cut. -/
theorem rest_span (h : Chart P e B) (i : Fin (q+1)) (hf : ∀ z, f (B z) = z i.succ) :
    line e ⊔ ambient (range (ordinary B ∘ i.succAbove)) =
      LinearMap.range B ⊓ LinearMap.ker f := by
  apply le_antisymm
  · apply sup_le
    · rw [line, Submodule.span_singleton_le_iff_mem, ← h.first]
      exact ⟨⟨_, rfl⟩, LinearMap.mem_ker.mpr (by rw [hf]; simp [axis])⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      refine ⟨⟨axis (i.succAbove j).succ, rfl⟩, LinearMap.mem_ker.mpr ?_⟩
      simp [ordinary, hf, axis, i.ne_succAbove j]
  rintro _ ⟨⟨z, rfl⟩, hz⟩
  have hzi : z i.succ = 0 := (hf z).symm.trans (LinearMap.mem_ker.mp hz)
  have he : B z = z 0 • e + ∑ j : Fin q, z (i.succAbove j).succ • ordinary B (i.succAbove j) := by
    calc
      B z = B (∑ k, z k • axis k) := congrArg B (sum_axis z).symm
      _ = _ := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succAbove _ i, hzi, zero_smul, zero_add,
          map_add, map_smul, h.first, map_sum]
        simp only [map_smul, ordinary]
  rw [he]
  exact Submodule.mem_sup.mpr ⟨_, Submodule.mem_span_singleton.mpr ⟨z 0, rfl⟩, _,
    Submodule.sum_mem _ (fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j))), rfl⟩

theorem cons_span {a : Fin m → Vec n} {S : Submodule ℝ (Vec n)}
    (ha : line e ⊔ ambient (range a) = S) {y : Vec n} (hy : y ∈ S) :
    line e ⊔ ambient (range (Fin.cons y a)) = S := by
  rw [ambient_cons, ← sup_assoc, ha,
    sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem y S).mpr hy)]

theorem base_span (h : Chart P e A) (hw : ambient P ≤ LinearMap.ker f) {a : Fin m → Vec n}
    (ha : line e ⊔ ambient (range a) = LinearMap.range A ⊓ LinearMap.ker f) :
    ambient (P + zone a) = LinearMap.ker f := by
  have he : line e ≤ ambient P := by rw [← h.meet]; exact inf_le_right
  rw [ambient_add h.base.zero (zero_mem_zone a), ambient_zone, ← cut_span h hw,
    ← ha, ← sup_assoc, sup_eq_left.mpr he]

/-- Put the transverse generator in the base and append the other one to
the remaining list. Returning the base interval restores the original count. -/
theorem split (ih : AttachClaim n q) (h : Chart P e B) (hw : ambient P ≤ LinearMap.ker f)
    {a : Fin (q+1) → Vec n}
    (ha : line e ⊔ ambient (range a) = LinearMap.range B ⊓ LinearMap.ker f)
    {x y : Vec n} (hx : f x ≠ 0) (hy : y ∈ LinearMap.range B ⊓ LinearMap.ker f) :
    Tree (Returns P e (q+1)) (2*q) (pair (P + zone a) x y) := by
  have hatt := cut_attach h hw hx (cons_span ha hy)
  have ht := tree_interval (ih hatt (outside_le _ _))
  rw [zone_cons] at ht
  rw [pair_eq_add_segments]
  change Tree _ _ (P + zone a + seg x + seg y)
  rwa [add_right_comm P (zone a), add_assoc]

variable {S : Submodule ℝ (Vec n)} {V : Set (Vec n)} {b v : Vec n}
    {T : Set (Vec n) → Prop}

/-- The two moved vectors remain in the chart. Since their difference is
unchanged, when one reaches the hyperplane the other is transverse. -/
theorem endpoint (hb : b ∈ S) (hv : v ∈ S) (hne : f v ≠ f b)
    (child : ∀ x y, f x ≠ 0 → y ∈ S ⊓ LinearMap.ker f → Tree T D (pair V x y))
    (t : ℝ) (ht : f (v + t • (v - b)) = 0 ∨ f (b + t • (v - b)) = 0) :
    Tree T D (pair V (v + t • (v - b)) (b + t • (v - b))) := by
  have hd := S.smul_mem t (S.sub_mem hv hb)
  have hdif : f (v + t • (v - b)) ≠ f (b + t • (v - b)) := by
    rw [map_add, map_add]
    exact fun he => hne (add_right_cancel he)
  rcases ht with ht | ht
  · rw [MixedSlide.pair_swap]
    exact child _ _ (fun h => hdif (ht.trans h.symm)) ⟨S.add_mem hv hd, ht⟩
  exact child _ _ (fun h => hdif (h.trans ht.symm)) ⟨S.add_mem hb hd, ht⟩

/-- Opposite signs permit a slide unless the two segments simply merge. -/
theorem oriented (hV : BasePoly V) (hker : ambient V = LinearMap.ker f)
    (hb : b ∈ S) (hv : v ∈ S) (hb₁ : f b = 1) (hv₀ : f v < 0)
    (child : ∀ x y, f x ≠ 0 → y ∈ S ⊓ LinearMap.ker f → Tree T D (pair V x y)) :
    Tree T (D+1) (pair V b v) := by
  by_cases hp : ∃ c : ℝ, c • b = v
  · obtain ⟨c, rfl⟩ := hp
    rw [map_smul, hb₁, smul_eq_mul, mul_one] at hv₀
    rw [MixedSlide.merge_pair V b hv₀]
    apply pad
    apply child _ _ _ (Submodule.zero_mem _)
    rw [map_smul, hb₁, smul_eq_mul, mul_one]
    exact (sub_pos.mpr (hv₀.trans zero_lt_one)).ne'
  have hsign : f v * f b < 0 := by rwa [hb₁, mul_one]
  have hb₀ : b ≠ 0 := by intro he; simp [he] at hb₁
  have hli : LinearIndependent ℝ ![v, b] :=
    linearIndependent_fin2.mpr ⟨hb₀, not_exists.mp hp⟩
  obtain ⟨β, l, r, hs, hm, hend⟩ := hyperplane_slide hV.slabs hV.compact hV.convex
    hV.zero hker hsign hli
  have hlr := (hs.left.trans hs.right).le
  have hne : f v ≠ f b := by rw [hb₁]; exact (hv₀.trans zero_lt_one).ne
  have edge (t : ℝ) (ht : t ∈ Icc l r) (he : t ∈ ({l, r} : Set ℝ)) :
      Tree T D (shear (v - b) β t '' pair V v b) := by
    rw [hm t ht]
    exact endpoint hb hv hne child t (hend t he)
  rw [MixedSlide.pair_swap]
  exact Tree.node hs (edge l ⟨le_rfl, hlr⟩ (by simp)) (edge r ⟨hlr, le_rfl⟩ (by simp))

theorem reduce_pair (hV : BasePoly V) (hker : ambient V = LinearMap.ker f)
    (hb : b ∈ S) (hv : v ∈ S) (hb₁ : f b = 1)
    (child : ∀ x y, f x ≠ 0 → y ∈ S ⊓ LinearMap.ker f → Tree T D (pair V x y)) :
    Tree T (D+1) (pair V b v) := by
  rcases lt_trichotomy (f v) 0 with h | h | h
  · exact oriented hV hker hb hv hb₁ h child
  · exact pad (child b v (by rw [hb₁]; exact one_ne_zero) ⟨hv, h⟩)
  rw [← MixedSlide.pair_neg V b v]
  exact oriented hV hker hb (S.neg_mem hv) hb₁ (by rw [map_neg]; exact neg_neg_of_pos h) child

/-- Isolate the selected ordinary generator and the second extra generator. -/
theorem block_eq (P : Set (Vec n)) (B : Vec (q+1+1) →ₗ[ℝ] Vec n)
    (u v : Vec (q+1+1)) (i : Fin (q+1)) :
    block P B u v =
      pair (P + zone (Fin.cons (B u) (ordinary B ∘ i.succAbove))) (ordinary B i) (B v) := by
  rw [block, zone_erase (ordinary B) i, pair_eq_add_segments, pair_eq_add_segments,
    zone_cons]
  simp only [seg]
  ac_rfl

theorem succ (ih : AttachClaim n q) : OrdinaryClaim n (q+1) := by
  rintro P e B h u v ⟨i, hi⟩
  obtain ⟨f, hw, hf⟩ := coordinate h i
  have hu : B u ∈ LinearMap.range B ⊓ LinearMap.ker f :=
    ⟨⟨u, rfl⟩, (hf u).trans hi⟩
  have ha := cons_span (rest_span h i hf) hu
  have hb : f (ordinary B i) = 1 := by rw [ordinary, hf, axis, Pi.single_eq_same]
  rw [block_eq P B u v i]
  exact reduce_pair (base_add_zone h.base _) (base_span h hw ha)
    (S := LinearMap.range B) ⟨axis i.succ, rfl⟩ ⟨v, rfl⟩ hb
    (fun _ _ hx hy => split ih h hw ha hx hy)

end Ordinary

/-- Proposition 3.1, ordinary zero case. One possible slide is followed
on each branch by an attachment with one fewer new dimension. -/
theorem ordinary_claim {n p : ℕ} (hp : 1 ≤ p) (ih : AttachClaim n (p-1)) :
    OrdinaryClaim n p := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  exact Ordinary.succ ih

end Zonotope
