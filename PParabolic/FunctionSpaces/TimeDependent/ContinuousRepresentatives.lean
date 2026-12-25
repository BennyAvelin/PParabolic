/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Exponent
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.GeneralReference.ReferenceDomain
import PParabolic.FunctionSpaces.TimeDependent.HPathJointRepresentatives
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Convergence properties of continuous representatives of evolution paths. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace PParabolic.FunctionSpaces.Evolution.HPath

/-- The interior profiles converge in measure when the paths converge in the continuous path space. -/
theorem tendstoInMeasure_interior {n : ℕ}
    (p : PParabolic.Exponent) (D : PParabolic.GeneralReference.ReferenceDomain n)
    (τ T : ℝ)
    (P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D.carrier τ T)
    (Pstar : PParabolic.FunctionSpaces.Evolution.HPath D.carrier τ T)
    (hP : Tendsto P atTop (𝓝 Pstar)) :
    TendstoInMeasure (PParabolic.FunctionSpaces.Evolution.timeMeasure τ T)
      (fun j t => (P j).interior t) atTop Pstar.interior := by
  have hae : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ T,
      Tendsto (fun j => (P j).interior t) atTop (𝓝 (Pstar.interior t)) := by
    filter_upwards [] with t
    have heval := ((ContinuousMap.evalCLM (R := ℝ)
      (M := PParabolic.FunctionSpaces.ValueLp D.carrier)
      (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).continuous.tendsto Pstar).comp hP
    change Tendsto (fun j => P j
      (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) atTop
      (𝓝 (Pstar (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) at heval
    simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior] using heval
  exact tendstoInMeasure_of_tendsto_ae
    (fun j => (P j).memLp_interior p.q |>.aestronglyMeasurable) hae

end PParabolic.FunctionSpaces.Evolution.HPath
