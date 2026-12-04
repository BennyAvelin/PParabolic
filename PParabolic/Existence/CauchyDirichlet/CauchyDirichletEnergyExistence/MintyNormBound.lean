/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Uniform bounds under continuous linear maps. -/
@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- A continuous linear map preserves a uniform norm bound. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_clm_uniform_norm_bound {α X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : X →L[ℝ] Y) (f : α → X) (M : ℝ) (hM : ∀ t, ‖f t‖ ≤ M) :
    ∀ t, ‖S (f t)‖ ≤ ‖S‖ * M := by
  intro t
  exact (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM t) (norm_nonneg S))
end Wiener.Resolutivity.Dirichlet
end
