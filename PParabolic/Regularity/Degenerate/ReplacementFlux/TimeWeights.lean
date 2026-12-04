/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set
namespace Wiener.Necessity
open Evolution

/-- The genuine singular source time weight is integrable at the original
lower endpoint whenever its primitive exponent is positive. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.integrable_source_time_power {b T gamma : ℝ} (_hbt : b < T) (hgamma : 0 < gamma) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => (t.val-b)^(gamma-1)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  have hi : IntervalIntegrable (fun s : ℝ => s^(gamma-1)) volume 0 (T-b) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hj : IntervalIntegrable (fun s : ℝ => (s-b)^(gamma-1)) volume b T := by
    simpa only [zero_add,sub_add_cancel] using hi.comp_sub_right b
  have hk : IntegrableOn (fun s : ℝ => (s-b)^(gamma-1)) (Ioo b T) volume :=
    hj.1.mono_set Ioo_subset_Ioc_self
  exact (integrableOn_iff_comap_subtypeVal measurableSet_Ioo).mp hk
end Wiener.Necessity
