/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Integrability of a fixed evaluation of a dual-valued map. -/
@[expose] public section
open MeasureTheory
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- A dual-valued integrable map remains integrable after evaluation. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_dual_evaluation_integrable {α V : Type*} [MeasurableSpace α]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure α}
    (f : α → StrongDual ℝ V) (hf : Integrable f μ) (v : V) :
    Integrable (fun t => f t v) μ :=
  (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hf
end Wiener.Resolutivity.Dirichlet
end
