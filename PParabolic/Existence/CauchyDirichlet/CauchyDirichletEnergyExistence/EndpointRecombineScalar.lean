/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Scalar recombination for an Euler equation. -/
@[expose] public section
open MeasureTheory
namespace Wiener.Resolutivity.Dirichlet
/-- Recombine the two integrals in an unscaled Euler identity. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_endpoint_recombine_scalar {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (A r : ℝ) (B Q : α → ℝ)
    (hB : Integrable B μ) (hQ : Integrable Q μ)
    (h : A + ∫ t, B t ∂μ = ∫ t, Q t ∂μ) :
    r * (A + ∫ t, (B t - Q t) ∂μ) = 0 := by
  rw [integral_sub hB hQ]
  have hh : A + ((∫ t, B t ∂μ) - ∫ t, Q t ∂μ) = 0 := by linarith
  rw [hh, mul_zero]
end Wiener.Resolutivity.Dirichlet
