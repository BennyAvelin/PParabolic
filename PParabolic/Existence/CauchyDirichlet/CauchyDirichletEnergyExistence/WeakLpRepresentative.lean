/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Recover the source representative of an already fixed Bochner class. -/
@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- An a.e. source representative belongs to the same fixed Bochner class. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_weak_lp_rep {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (z : Lp E q μ) (f : α → E) (h : (fun t => z t) =ᵐ[μ] f) :
    ∃ hf : MemLp f q μ, hf.toLp f = z := by
  have hf : MemLp f q μ := MemLp.ae_eq h (Lp.memLp z)
  refine ⟨hf, ?_⟩
  apply Lp.ext
  exact hf.coeFn_toLp.trans h.symm
end Wiener.Resolutivity.Dirichlet
end
