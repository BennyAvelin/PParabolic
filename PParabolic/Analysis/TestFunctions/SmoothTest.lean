/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Support
public import PParabolic.Analysis.Euclidean
namespace Wiener
end Wiener


/-! Literal compactly supported smooth scalar tests on space-time. -/

@[expose] public section

open scoped ContDiff

namespace Wiener

/-- Globally smooth real functions with compact topological support contained in `U`.
For open `U`, these are the zero extensions of the usual `C_c^∞(U)` tests. -/
def _root_.PParabolic.Analysis.smoothTestSubmodule {n : ℕ} (U : Set (PParabolic.Space n × ℝ)) :
    Submodule ℝ ((PParabolic.Space n × ℝ) → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U}
  zero_mem' := by
    refine ⟨contDiff_const, ?_, ?_⟩
    · exact HasCompactSupport.zero
    · simp only [Pi.zero_def, tsupport_fun_zero, Set.empty_subset]
  add_mem' := by
    intro f g hf hg
    exact ⟨hf.1.add hg.1, hf.2.1.add hg.2.1,
      (tsupport_add f g).trans (Set.union_subset hf.2.2 hg.2.2)⟩
  smul_mem' := by
    intro c f hf
    exact ⟨hf.1.const_smul c, hf.2.1.smul_left,
      (tsupport_smul_subset_right (fun _ => c) f).trans hf.2.2⟩

/-- The literal membership conditions for smooth scalar tests. -/
theorem _root_.PParabolic.Analysis.Internal.mem_smoothTestSubmodule_iff {n : ℕ} (U : Set (PParabolic.Space n × ℝ))
    (f : (PParabolic.Space n × ℝ) → ℝ) :
    f ∈ PParabolic.Analysis.smoothTestSubmodule U ↔
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U := Iff.rfl

end Wiener
