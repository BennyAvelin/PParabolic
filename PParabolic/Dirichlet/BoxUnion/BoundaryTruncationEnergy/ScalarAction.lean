/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open MeasureTheory
namespace Wiener.Resolutivity.Dirichlet

/-- Combine two time derivative identities with the tensor action balance. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.scalar_integral_action_identity {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g h j k l m : α → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) (hj : Integrable j μ)
    (hF : (∫ x, f x ∂μ) = -(∫ x, h x ∂μ))
    (hG : (∫ x, g x ∂μ) = -(∫ x, j x ∂μ))
    (hSum : (∫ x, h x + j x ∂μ) = ∫ x, k x ∂μ)
    (hBalance : (∫ x, l x ∂μ) - ∫ x, k x ∂μ = 0)
    (hM : (∫ x, m x ∂μ) = -(∫ x, l x ∂μ)) :
    (∫ x, f x + g x ∂μ) = ∫ x, m x ∂μ := by
  rw [integral_add hf hg, integral_add hh hj] at *
  linarith only [hF,hG,hSum,hBalance,hM]
end Wiener.Resolutivity.Dirichlet
