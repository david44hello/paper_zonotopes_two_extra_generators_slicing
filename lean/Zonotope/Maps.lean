-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.RankTuple
public import Zonotope.Sharp

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

variable {n : ℕ} {K L M : Set (Vec n)}
    {d : Vec n} {β : Vec n → ℝ} {δ ε : ℝ}

theorem AffinePieces.comp {F G : Vec n → Vec n} (hg : AffinePieces G ε)
    (hf : AffinePieces F δ) : AffinePieces (G ∘ F) (ε*δ) := by
  classical
  obtain ⟨s,hs⟩ := hf
  obtain ⟨r,hr⟩ := hg
  refine ⟨(r ×ˢ s).image fun p => (p.1.1.comp p.2.1, p.1.1 p.2.2 + p.1.2), fun x => ?_⟩
  obtain ⟨u,hu,hdu,hxu⟩ := hs x
  obtain ⟨v,hv,hdv,hxv⟩ := hr (F x)
  refine ⟨_, Finset.mem_image_of_mem _ (show (v,u) ∈ r ×ˢ s from Finset.mem_product.mpr ⟨hv,hu⟩), ?_, ?_⟩
  · simp only [LinearMap.det_comp, hdv, hdu]
  · rw [Function.comp_apply, hxv, hxu]
    simp only [map_add, LinearMap.comp_apply, add_assoc]

theorem Speed.pieces_shear (h : Speed K d β) (t : ℝ) : AffinePieces (shear d β t) 1 := by
  classical
  obtain ⟨s,hs⟩ := h.pieces
  refine ⟨s.image (fun p => (LinearMap.id + p.1.smulRight (t • d), (t*p.2) • d)), fun x => ?_⟩
  obtain ⟨p,hp,hpd,hpx⟩ := hs x
  refine ⟨_, Finset.mem_image_of_mem _ hp, det_shear_linear _ _ hpd _, ?_⟩
  simp [shear, hpx, mul_add, add_smul, smul_smul, mul_comm, add_assoc]

theorem Speed.transport (h : Speed K d β) (t : ℝ) :
    Transport K (shear d β t '' K) 1 (h.shearHomeomorph t) := by
  refine ⟨rfl, ?_, h.lipschitzWith_shear t, h.lipschitzWith_shear (-t),
    h.measurePreserving_shear_uniform t K, h.pieces_shear t⟩
  intro x
  simp [shear, h.odd, add_comm]

theorem Transport.trans {F G : Vec n ≃ₜ Vec n} (hf : Transport K L δ F) (hg : Transport L M ε G) :
    Transport K M (ε*δ) (F.trans G) := by
  obtain ⟨a,ha⟩ := hf.lip
  obtain ⟨b,hb⟩ := hg.lip
  obtain ⟨c,hc⟩ := hf.invLip
  obtain ⟨e,he⟩ := hg.invLip
  refine ⟨?_, fun x => ?_, ⟨_,hb.comp ha⟩, ⟨_,hc.comp he⟩, hg.law.comp hf.law,
    hg.pieces.comp hf.pieces⟩
  · change (G ∘ F) '' K = M
    rw [Set.image_comp, hf.onto, hg.onto]
  · simp only [Homeomorph.trans_apply, hf.odd, hg.odd]

theorem uniform_linear (A : Vec n ≃ₗ[ℝ] Vec n) (K : Set (Vec n)) :
    MeasurePreserving A (uniform K) (uniform (A '' K)) := by
  have ha : Measurable A := A.continuous_of_finiteDimensional.measurable
  refine ⟨ha, ?_⟩
  ext s hs
  rw [Measure.map_apply ha hs, uniform, uniform, smul_apply, smul_apply,
    Measure.restrict_apply (ha hs), Measure.restrict_apply hs]
  have he : s ∩ (A '' K) = A '' (A ⁻¹' s ∩ K) := by
    ext y
    simp only [mem_inter_iff, mem_image, mem_preimage]
    constructor
    · rintro ⟨hy,x,hx,rfl⟩
      exact ⟨x,⟨hy,hx⟩,rfl⟩
    · rintro ⟨x,⟨hx,hy⟩,rfl⟩
      exact ⟨hx,x,hy,rfl⟩
  have hvol (S : Set (Vec n)) :
      volume (A '' S) = ENNReal.ofReal |LinearMap.det A.toLinearMap| * volume S :=
    volume.addHaar_image_linearMap A.toLinearMap S
  rw [he, hvol, hvol, smul_eq_mul, smul_eq_mul]
  have hd := ENNReal.ofReal_pos.mpr (abs_pos.mpr A.isUnit_det'.ne_zero)
  rw [ENNReal.mul_inv (Or.inl hd.ne') (Or.inl ENNReal.ofReal_ne_top)]
  rw [mul_mul_mul_comm, ENNReal.inv_mul_cancel hd.ne' ENNReal.ofReal_ne_top, one_mul]

theorem transport_linear (A : Vec n ≃ₗ[ℝ] Vec n) (K : Set (Vec n)) :
    Transport K (A '' K) (LinearMap.det A.toLinearMap) A.toContinuousLinearEquiv.toHomeomorph := by
  classical
  refine ⟨rfl, fun x => map_neg A x, ⟨_, A.toContinuousLinearEquiv.toContinuousLinearMap.lipschitzWith⟩,
    ⟨_, A.symm.toContinuousLinearEquiv.toContinuousLinearMap.lipschitzWith⟩, uniform_linear A K, ?_⟩
  exact ⟨{(A.toLinearMap,0)}, fun x => ⟨_, Finset.mem_singleton_self _, rfl, (add_zero _).symm⟩⟩

theorem maps_linear {A : Vec n ≃ₗ[ℝ] Vec n} (hK : Body K)
    (ho : A '' K = cube n) (ha : 0 < LinearMap.det A.toLinearMap) :
    HasMaps K 1 := by
  have he : LinearMap.det A.toLinearMap = (volume.real K)⁻¹ := by
    apply mul_right_cancel₀ hK.pos.ne'
    rw [inv_mul_cancel₀ hK.pos.ne']
    rw [← abs_of_pos ha, ← volume_linear A hK.compact, ho, volume_cube]
  have ht := transport_linear A K
  rw [ho, he] at ht
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ => A.toContinuousLinearEquiv.toHomeomorph,
    by simp, fun _ => one_pos, by simp, fun _ => ht, fun X _ => ?_⟩
  simpa [he, div_eq_inv_mul] using (detCols_linear A.toLinearMap X).symm

end Zonotope
