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

/-! Pointwise representatives of a Bochner-space balance. -/
@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- A fixed Bochner-class sum equals its actual source representative almost everywhere. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_weak_balance_ae {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (d z q : Lp E r μ) (f : α → E) (hsum : d + z = q)
    (hq : (fun t => q t) =ᵐ[μ] f) :
    (fun t => d t + z t) =ᵐ[μ] f := by
  have h := Lp.coeFn_add d z
  rw [hsum] at h
  exact h.symm.trans hq
end Wiener.Resolutivity.Dirichlet
end
