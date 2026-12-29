/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers.git at da9b15ab8c97, module TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic. Shortened: declarations that are not needed here are left out.
module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
Splitting off the first coordinate in a finite product.
-/

public section

noncomputable section

/-- The inverse of `MeasurableEquiv.piFinSuccAbove` at `0` is `Fin.cons`. The tail `w` has
entries in `α i.succ`; this is the type `α (Fin.succAbove 0 i)` of the entries that
`MeasurableEquiv.piFinSuccAbove` splits off, since `Fin.succAbove 0` is `Fin.succ` by `rfl`, as in
Mathlib's `Fin.insertNthEquiv_zero`. -/
theorem MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (a : α 0) (w : ∀ i : Fin n, α i.succ) :
    (MeasurableEquiv.piFinSuccAbove α 0).symm (a, w) = Fin.cons a w := by
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
  exact Fin.consEquiv_apply α (a, w)


