-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.BlockStep
public import Zonotope.Ordinary
public import Zonotope.Pack

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

open scoped Pointwise
variable {n p : ℕ}

theorem Tree.weaken {Q : Set (Vec n) → Prop} {D N : ℕ} {K : Set (Vec n)}
    (h : Tree Q D K) (hle : D ≤ N) : Tree Q N K := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Attachment.pad ih

theorem zero_attachment (n : ℕ) : AttachClaim n 0 := by
  apply attach_from_block
  intro P e A h u v
  have he (x : Vec (0+1)) : A x = x 0 • e := by
    rw [← h.first,← map_smul]
    congr 1
    ext i
    rw [show i = 0 by omega]
    simp [axis]
  have hzone : zone (ordinary A) = (0 : Set (Vec n)) := by
    rw [Pack.zone_sum,Finset.univ_eq_empty,Finset.sum_empty]
  have eq : block P A u v = P + seg ((|u 0| + |v 0|) • e) := by
    rw [block,hzone,add_zero,pair_eq_add_segments,he,he]
    change P + seg (u 0 • e) + seg (v 0 • e) = _
    rw [add_assoc,Pack.seg_abs e (u 0),Pack.seg_abs e (v 0),Pack.seg_add e (abs_nonneg _) (abs_nonneg _)]
  refine Tree.leaf ?_ ⟨_,add_nonneg (abs_nonneg _) (abs_nonneg _),ordinary A,by rw [hzone,add_zero,eq]⟩
  have hp := h.full
  rw [hzone,add_zero] at hp
  have hsub : P ⊆ block P A u v := by
    rw [eq]
    exact Set.subset_add_left _ ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by module⟩
  have hz : HPoly (P + zone (ordinary A)) := by rw [hzone,add_zero]; exact h.base.slabs
  exact (hz.pair (A u) (A v)).body
      (compact_pair h.full.compact _ _) (Chords.convex_pair h.full.convex _ _)
      ⟨0,interior_mono hsub hp.full⟩

/-- Dimension induction with the planar and distinguished-coordinate cases separated. -/
theorem assemble_attachment (hplane : PlaneClaim n)
    (hd : ∀ q : ℕ, 2 ≤ q → AttachClaim n (q-1) → DistinguishedClaim n q) :
    ∀ p : ℕ, AttachClaim n p := by
  intro k
  induction k with
  | zero => exact zero_attachment n
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      intro ha hc
      exact (hplane ha).weaken (by omega)
    · exact attach_from_block n _ (Attachment.block_step (by omega)
        (ordinary_claim (by omega) ih) (hd _ (by omega) ih))

end Zonotope
