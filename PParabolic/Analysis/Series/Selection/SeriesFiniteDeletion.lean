/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Series.SeriesDivergence
namespace Wiener
end Wiener
namespace Wiener.Selection
end Wiener.Selection

public section
noncomputable section
namespace Wiener.Selection
/-- Assuming `hc` makes `c` nonnegative at positive indices, the series diverges
exactly when the series with the finite set `F` deleted diverges. -/
theorem _root_.PParabolic.Analysis.Internal.Selection.divergesNonnegativeSeries_finite_deletion_iff (c : ℕ → ℝ)
    (hc : ∀ j : ℕ, 1 ≤ j → 0 ≤ c j) (F : Finset ℕ) :
    PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries c ↔
      PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (fun j => if j ∈ F then 0 else c j) := by
  classical
  let d : ℕ → ℝ := fun j => if j ∈ F then 0 else c j
  have hd (j : ℕ) (hj : 1 ≤ j) : 0 ≤ d j := by
    dsimp only [d]
    split_ifs
    · exact le_rfl
    · exact hc j hj
  have ht : (fun N : ℕ => ∑ j ∈ Finset.Icc (F.sup id + 1) N, c j) =
      (fun N : ℕ => ∑ j ∈ Finset.Icc (F.sup id + 1) N, d j) := by
    funext N
    apply Finset.sum_congr rfl
    intro j hj
    have hnot : j ∉ F := by
      intro hmem
      have hle : j ≤ F.sup id := Finset.le_sup (f := id) hmem
      have hlow := (Finset.mem_Icc.mp hj).1
      omega
    simp only [d, hnot, ite_false]
  rw [PParabolic.Analysis.Internal.Selection.divergesNonnegativeSeries_tail_iff c hc (F.sup id),
    PParabolic.Analysis.Internal.Selection.divergesNonnegativeSeries_tail_iff d hd (F.sup id), ht]
end Wiener.Selection
