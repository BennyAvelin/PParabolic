/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.Analysis.ConjugateExponent
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Pairing representatives in time Bochner spaces. -/
@[expose] public section
open MeasureTheory
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_lp_dual_pairing_integral {α V : Type*} [MeasurableSpace α]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (μ : Measure α) (p : PParabolic.Exponent)
    (f : Lp (StrongDual ℝ V) p.dual.q μ) (v : Lp V p.q μ) :
    let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
    (((ContinuousLinearMap.apply ℝ ℝ).flip).lpPairing μ p.dual.q p.q) f v =
      ∫ t, f t (v t) ∂μ := by
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  exact ContinuousLinearMap.lpPairing_eq_integral ((ContinuousLinearMap.apply ℝ ℝ).flip) f v
end Wiener.Resolutivity.Dirichlet
end
