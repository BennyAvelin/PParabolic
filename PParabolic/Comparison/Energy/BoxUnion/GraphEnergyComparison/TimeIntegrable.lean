/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.FunctionSpaces.ParabolicSobolev.SourceGraph
import Mathlib.MeasureTheory.Integral.Prod
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

@[expose] public section
noncomputable section
open Wiener MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Dirichlet

/-- A continuous lift times the time derivative of a compact smooth test is integrable. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_continuous_lift_time_test_integrable {n : ℕ} (D : Set (PParabolic.Space n))
    (F : PParabolic.Space n × ℝ → ℝ) (hF : Continuous F)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hc : HasCompactSupport ψ) :
    Integrable (fun y => F y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ y)
      ((PParabolic.FunctionSpaces.spatialMeasure D).prod volume) := by
  have hd : Continuous (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcd : HasCompactSupport (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ) :=
    hc.fderiv_apply ℝ (0,1)
  have hI : Integrable (fun y => F y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ y) volume :=
    (hF.mul hd).integrable_of_hasCompactSupport hcd.mul_left
  apply hI.mono_measure
  rw [Measure.volume_eq_prod]
  exact Measure.prod_mono Measure.restrict_le_self le_rfl
end Wiener.Resolutivity.Dirichlet
end
