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

/-! Quantification over Bochner classes via their representatives. -/
@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- A predicate for each representative holds for every Bochner class. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_forall_lp_representatives {α V : Type*} [MeasurableSpace α]
    [NormedAddCommGroup V] (μ : Measure α) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (P : Lp V q μ → Prop)
    (h : ∀ (v : α → V) (hv : MemLp v q μ), P (hv.toLp v)) : ∀ v, P v := by
  intro v
  have hv : MemLp (fun t => v t) q μ := Lp.memLp v
  have hh := h (fun t => v t) hv
  rw [Lp.toLp_coeFn v hv] at hh
  exact hh
end Wiener.Resolutivity.Dirichlet
end
