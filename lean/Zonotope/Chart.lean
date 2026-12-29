-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.Block

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

open scoped Pointwise

variable {n p : ℕ} {P : Set (Vec n)} {e : Vec n}
    {A : Vec (p+1) →ₗ[ℝ] Vec n}

namespace Chart

def ord (A : Vec (p+1) →ₗ[ℝ] Vec n) := (Zono.matrix (ordinary A)).mulVecLin

theorem ord_eq (A : Vec (p+1) →ₗ[ℝ] Vec n) (x : Vec p) :
    ord A x = A (Fin.cons (0:ℝ) x) := by
  unfold ord
  rw [Matrix.coe_mulVecLin, Zono.mulVec]
  have ex : ∑ j : Fin p, x j • axis (Fin.succ j) = (Fin.cons (0:ℝ) x : Vec (p+1)) := by
    ext i
    cases i using Fin.cases with
    | zero => simp [axis,Finset.sum_apply]
    | succ k => simp [axis,Finset.sum_apply,Pi.single_apply]
  rw [← ex, map_sum]
  simp only [map_smul,ordinary]

theorem in_ambient (h : Chart P e A) : e ∈ ambient P := by
  have he : e ∈ line e := Submodule.subset_span (by simp)
  rw [← h.meet] at he
  exact he.2

theorem split (h : Chart P e A) (x : Vec (p+1)) :
    A x = x 0 • e + ord A (fun i => x i.succ) := by
  rw [ord_eq, ← h.first, ← map_smul, ← map_add]
  congr 1
  ext i
  cases i using Fin.cases <;> simp [axis]

def assemble (P : Set (Vec n)) (A : Vec (p+1) →ₗ[ℝ] Vec n) :
    ((ambient P) × Vec p) →ₗ[ℝ] Vec n :=
  (ambient P).subtype.coprod (ord A)

theorem assemble_bijective (h : Chart P e A) : Function.Bijective (assemble P A) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,z⟩ hx
    change x.val + ord A z = 0 at hx
    have hv : ord A z ∈ line e := by
      rw [← h.meet]
      exact ⟨⟨Fin.cons (0:ℝ) z,(ord_eq A z).symm⟩, by
        rw [eq_neg_of_add_eq_zero_right hx]; exact (ambient P).neg_mem x.property⟩
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hv
    rw [ord_eq, ← h.first, ← map_smul] at hc
    have hz : z = 0 := by
      ext j
      simpa [axis,Pi.single_apply] using (congrFun (h.injective hc) j.succ).symm
    subst z
    rw [map_zero,add_zero] at hx
    exact Prod.ext (Subtype.ext hx) rfl
  · intro y
    have hy : y ∈ LinearMap.range A ⊔ ambient P := h.total.symm ▸ Submodule.mem_top
    obtain ⟨_,⟨x,rfl⟩,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
    refine ⟨(⟨w+x 0 • e,(ambient P).add_mem hw ((ambient P).smul_mem _ h.in_ambient)⟩,
      fun i => x i.succ),?_⟩
    change w + x 0 • e + ord A _ = A x + w
    rw [h.split x]
    abel

def equiv (h : Chart P e A) := LinearEquiv.ofBijective (assemble P A) h.assemble_bijective

def root (h : Chart P e A) : Vec n →ₗ[ℝ] Vec n :=
  (ambient P).subtype.comp ((LinearMap.fst ℝ (ambient P) (Vec p)).comp h.equiv.symm.toLinearMap)

def coords (h : Chart P e A) : Vec n →ₗ[ℝ] Vec p :=
  (LinearMap.snd ℝ (ambient P) (Vec p)).comp h.equiv.symm.toLinearMap

theorem decomp (h : Chart P e A) (y : Vec n) : h.root y + ord A (h.coords y) = y :=
  h.equiv.apply_symm_apply y

theorem components (h : Chart P e A) (x : Vec n) (hx : x ∈ ambient P) (z : Vec p) :
    h.root (x + ord A z) = x ∧ h.coords (x + ord A z) = z := by
  have he : h.equiv.symm (x + ord A z) = (⟨x,hx⟩,z) := h.equiv.symm_apply_apply (⟨x,hx⟩,z)
  simp [root,coords,he]

theorem carrier (h : Chart P e A) (y : Vec n) :
    y ∈ P + zone (ordinary A) ↔ h.root y ∈ P ∧ h.coords y ∈ box p := by
  rw [Zono.image_box]
  constructor
  · rintro ⟨x,hx,_,⟨z,hz,rfl⟩,rfl⟩
    obtain ⟨hr,ho⟩ := h.components x (Submodule.subset_span hx) z
    change h.root (x + ord A z) ∈ P ∧ h.coords (x + ord A z) ∈ box p
    rwa [hr,ho,and_iff_right hx]
  · exact fun ⟨hx,hz⟩ => ⟨_,hx,_,⟨_,hz,rfl⟩,h.decomp y⟩

theorem normal_form (h : Chart P e A) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → Vec n →ₗ[ℝ] ℝ) (c : ι → ℝ),
      (∀ y, y ∈ P + zone (ordinary A) ↔ ∀ i, |f i y| ≤ c i) ∧
      ∀ i, ∃ j : Fin (p+1), ∃ a : ℝ, ∀ x, f i (A x) = a*x j := by
  obtain ⟨ι,fi,g,c,hg⟩ := h.base.slabs
  let f : ι ⊕ Fin p → Vec n →ₗ[ℝ] ℝ :=
    Sum.elim (fun i => (g i).comp h.root) (fun i => (LinearMap.proj i).comp h.coords)
  refine ⟨ι ⊕ Fin p,inferInstance,f,Sum.elim c (fun _ => 1),fun y => ?_,?_⟩
  · rw [h.carrier,hg,Zono.mem_box]
    simp only [Sum.forall,f,Sum.elim_inl,Sum.elim_inr,LinearMap.comp_apply,LinearMap.proj_apply,
      Set.mem_Icc,abs_le]
  · rintro (i|i)
    · refine ⟨0,g i e,fun x => ?_⟩
      change g i (h.root (A x)) = _
      rw [h.split x,(h.components _ ((ambient P).smul_mem _ h.in_ambient) _).1,
        map_smul,smul_eq_mul,mul_comm]
    · refine ⟨i.succ,1,fun x => ?_⟩
      change h.coords (A x) i = _
      rw [h.split x,(h.components _ ((ambient P).smul_mem _ h.in_ambient) _).2,one_mul]

theorem full (h : Chart P e A) : Body (P + zone (ordinary A)) := by
  obtain ⟨ι,fi,f,c,hf,_⟩ := h.normal_form
  have hp : HPoly (P + zone (ordinary A)) := ⟨ι,fi,f,c,hf⟩
  refine hp.body (h.base.compact.add (Zono.compact _)) (h.base.convex.add (Zono.convex _)) ?_
  have hspan : ambient (P + zone (ordinary A)) = ⊤ := by
    have hz : (0 : Vec n) ∈ zone (ordinary A) := by
      exact ⟨0,Zono.mem_box.mpr (by simp),by simp⟩
    have hP : ambient P ≤ ambient (P + zone (ordinary A)) :=
      Submodule.span_mono (Set.subset_add_left P hz)
    apply top_unique
    rw [← h.total]
    refine sup_le ?_ hP
    rintro _ ⟨x,rfl⟩
    rw [h.split x]
    apply Submodule.add_mem
    · exact hP ((ambient P).smul_mem _ h.in_ambient)
    · rw [ord, Matrix.coe_mulVecLin, Zono.mulVec]
      apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact Set.subset_add_right _ h.base.zero
        ⟨fun j => if i = j then 1 else 0, Zono.mem_box.mpr (fun j => by split <;> simp),
          by simp [ite_smul]⟩
  have h0 : (0 : Vec n) ∈ P + zone (ordinary A) :=
    ⟨0,h.base.zero,0,⟨0,Zono.mem_box.mpr (by simp),by simp⟩,add_zero _⟩
  rwa [(h.base.convex.add (Zono.convex _)).interior_nonempty_iff_affineSpan_eq_top,
    affineSpan_eq_span_of_zero_mem (subset_affineSpan ℝ _ h0),Submodule.toAffineSubspace_eq_top]

end Chart

end Zonotope
