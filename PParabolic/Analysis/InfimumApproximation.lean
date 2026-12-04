/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.MinimizingSequence
namespace Wiener
end Wiener


/-! Near-infimum selection with arbitrary positive vanishing errors. -/

public section

open Filter
open scoped Topology

namespace Wiener

/-- Every prescribed positive vanishing error sequence has actual almost
minimizers. No rate or monotonicity assumption is needed. -/
theorem _root_.PParabolic.Analysis.Internal.exists_minimizing_sequence_of_errors {α : Type*} [Nonempty α]
    (J : α → ℝ) (hJ : BddBelow (Set.range J))
    (ε : ℕ → ℝ) (hεpos : ∀ k, 0 < ε k) (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ z : ℕ → α,
      (∀ k, sInf (Set.range J) ≤ J (z k) ∧ J (z k) ≤ sInf (Set.range J) + ε k) ∧
      Tendsto (fun k => J (z k)) atTop (𝓝 (sInf (Set.range J))) := by
  classical
  have hex (k : ℕ) : ∃ z : α, J z < sInf (Set.range J) + ε k := by
    obtain ⟨a, ⟨z, hz⟩, ha⟩ := exists_lt_of_csInf_lt (Set.range_nonempty J)
      (lt_add_of_pos_right _ (hεpos k))
    exact ⟨z, hz ▸ ha⟩
  choose z hz using hex
  have hlow (k : ℕ) : sInf (Set.range J) ≤ J (z k) :=
    csInf_le hJ (Set.mem_range_self _)
  refine ⟨z, fun k => ⟨hlow k, (hz k).le⟩, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using tendsto_const_nhds.add hε)
    hlow (fun k => (hz k).le)

end Wiener
