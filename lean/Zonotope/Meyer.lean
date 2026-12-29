-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Zonotope.CapDefs
public import Zonotope.Reciprocal

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Zonotope

namespace Cap
variable {n : ℕ} {K L M : Set (Vec n)} {d : Vec n} {a b : ℝ}

/-- Pick centers on parallel lines so that the positive halves have the
same share of the total polar volume. -/
def Matching (n : ℕ) : Prop :=
  ∀ {K L : Set (Vec n)} {x y d : Vec n} {a b : ℝ},
    Regular K → Regular L → x ∈ interior K → y ∈ interior L → d ≠ 0 →
    0 < a → 0 < b → ∃ r q : ℝ, a*r+b*q = 0 ∧
      linePoint x d r ∈ interior K ∧ linePoint y d q ∈ interior L ∧
      fraction K (linePoint x d r) d = fraction L (linePoint y d q) d

def Addition : Prop :=
  ∀ {a b u v s t p q : ℝ}, 0 < a → 0 < b → 0 < u → 0 < v → 0 < s → 0 < t →
    0 < p → 0 < q → u/(u+v) = s/(s+t) →
    p⁻¹ ≤ a*u⁻¹ + b*s⁻¹ → q⁻¹ ≤ a*v⁻¹ + b*t⁻¹ →
    (p+q)⁻¹ ≤ a*(u+v)⁻¹ + b*(s+t)⁻¹

theorem split_bound (facts : HalfFacts n) (cap : HalfComparison n) (add : Addition)
    {x y z : Vec n} (hK : Regular K) (hL : Regular L) (hM : Regular M)
    (hx : x ∈ interior K) (hy : y ∈ interior L) (hz : z ∈ interior M)
    (hd : d ≠ 0) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (hr : fraction K x d = fraction L y d)
    (h : ∀ u v, dotProduct u d = dotProduct v d →
      support M z (a • u + b • v) ≤ a * support K x u + b * support L y v) :
    (volume.real (polarAt M z))⁻¹ ≤
      a * (volume.real (polarAt K x))⁻¹ + b * (volume.real (polarAt L y))⁻¹ := by
  have hnd := neg_ne_zero.mpr hd
  have plus := cap hK hL hM hx hy hz hd ha hb hab
    (fun u v hu hv => h u v (hu.trans hv.symm))
  have minus := cap hK hL hM hx hy hz hnd ha hb hab (by
    intro u v hu hv
    apply h
    simpa only [dotProduct_neg,neg_inj] using hu.trans hv.symm)
  obtain ⟨h₀,e₀,_⟩ := facts hK hx hd
  obtain ⟨h₁,e₁,_⟩ := facts hL hy hd
  obtain ⟨h₂,e₂,_⟩ := facts hM hz hd
  rw [e₀,e₁,e₂]
  exact add ha hb h₀ (facts hK hx hnd).1 h₁ (facts hL hy hnd).1 h₂ (facts hM hz hnd).1
    hr plus minus

theorem center_bound (hK : Regular K) {x : Vec n} (hx : x ∈ interior K) :
    (volume.real (polarAt K x))⁻¹ ≤ reciprocal K := by
  have hi : (interior K).Nonempty := ⟨x,hx⟩
  rw [reciprocal,ite_eq_left hi]
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (ReciprocalAux.inf_pos hK.1 hi)
    (ReciprocalAux.inf_le (D := K) ⟨x,hx⟩)

theorem all_centers (hM : Regular M) (hi : (interior M).Nonempty) {B : ℝ}
    (hb : 0 < B) (h : ∀ z ∈ interior M, (volume.real (polarAt M z))⁻¹ ≤ B) :
    reciprocal M ≤ B := by
  let _ := hi.to_subtype
  have hp := ReciprocalAux.inf_pos hM.1 hi
  rw [reciprocal,ite_eq_left hi,inv_le_comm₀ hp hb]
  refine le_ciInf fun z => ?_
  have hpos := hp.trans_le (ReciprocalAux.inf_le z)
  exact (inv_le_comm₀ hpos hb).mp (h z z.property)

theorem interpolation (facts : HalfFacts n) (cap : HalfComparison n)
    (add : Addition) (balance : Matching n) (geometry : ShadowGeometry n)
    {S : Set (Vec n)} {α : Vec n → ℝ} {s t : ℝ}
    (hs : Bornology.IsBounded S) (hα : Bornology.IsBounded (α '' S))
    (hd : d ≠ 0) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (hk : (interior (shadow S α d s)).Nonempty) (hl : (interior (shadow S α d t)).Nonempty)
    (hm : (interior (shadow S α d (a*s+b*t))).Nonempty) :
    reciprocal (shadow S α d (a*s+b*t)) ≤
      a * reciprocal (shadow S α d s) + b * reciprocal (shadow S α d t) := by
  obtain ⟨hK,hL,hM,choose⟩ := geometry hs hα hd ha hb hab hk hl hm
  have pos := add_pos (mul_pos ha ((reciprocal_pos_iff hK.1).mpr hk))
    (mul_pos hb ((reciprocal_pos_iff hL.1).mpr hl))
  refine all_centers hM hm pos fun z hz => ?_
  obtain ⟨x,hx,y,hy,major⟩ := choose z hz
  obtain ⟨r,q,he,hx',hy',ratio⟩ := balance hK hL hx hy hd ha hb
  exact (split_bound facts cap add hK hL hM hx' hy' hz hd ha hb hab ratio (major r q he)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (center_bound hK hx') ha.le)
      (mul_le_mul_of_nonneg_left (center_bound hL hy') hb.le))

theorem assemble (facts : ∀ n, HalfFacts n) (cap : ∀ n, HalfComparison n) (add : Addition)
    (balance : ∀ n, Matching n) (geometry : ∀ n, ShadowGeometry n) :
    Published.MeyerReisner := by
  intro n _ S α d l r _ hs hα hu hne
  have hd : d ≠ 0 := by intro he; simp [he] at hu
  refine ⟨convex_Icc l r, ?_⟩
  intro s hS t hT a b ha hb hab
  rcases ha.eq_or_lt with h|ha
  · subst a
    simp only [zero_add] at hab
    simp [hab]
  rcases hb.eq_or_lt with h|hb
  · subst b
    simp only [add_zero] at hab
    simp [hab]
  have hm := convex_Icc l r hS hT ha.le hb.le hab
  simp only [smul_eq_mul] at hm ⊢
  exact interpolation (facts n) (cap n) add (balance n) (geometry n) hs hα hd
    ha hb hab (hne _ hS) (hne _ hT) (hne _ hm)

end Cap

end Zonotope
