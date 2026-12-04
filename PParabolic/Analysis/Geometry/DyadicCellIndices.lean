/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Order

/-! Product indices for arbitrary finite dyadic subdivisions. -/

@[expose] public section

namespace PParabolic.Analysis

/-- The product index set for a level-`k` dyadic subdivision in `n` coordinates. -/
abbrev DyadicCellIndex (n k : ℕ) := Fin n → Fin (2 ^ k)

/-- The finite set of indices for a dyadic subdivision is nonempty. -/
theorem dyadic_index_univ_nonempty (n k : ℕ) :
    (Finset.univ : Finset (DyadicCellIndex n k)).Nonempty := by
  have hN : 0 < 2 ^ k := Nat.pow_pos (by omega)
  let i : DyadicCellIndex n k := fun _ => ⟨0, hN⟩
  exact ⟨i, Finset.mem_univ i⟩

end PParabolic.Analysis
