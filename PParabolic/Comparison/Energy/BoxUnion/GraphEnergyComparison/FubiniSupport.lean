/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
public import PParabolic.FunctionSpaces.ParabolicSobolev.SourceGraph
import Mathlib.MeasureTheory.Integral.Prod
public import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

@[expose] public section
noncomputable section
open Wiener MeasureTheory Set
namespace Wiener.Resolutivity.Dirichlet

/-- Compact-time supported weak integrands integrate over the original
space-time product exactly as over the graph time carrier. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_graph_time_fubini_of_support {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hf : Integrable f ((PParabolic.FunctionSpaces.spatialMeasure D).prod volume))
    (hz : ∀ t ∉ Ioo a b, ∀ x, f (x,t) = 0) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∫ x, f (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ z, f z ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod volume := by
  have hzero : ∀ t ∉ Ioo a b, (∫ x, f (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) = 0 := by
    intro t ht
    simp only [hz t ht, integral_zero]
  calc
    _ = ∫ t in Ioo a b, ∫ x, f (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D :=
      PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (fun t => ∫ x, f (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D)
    _ = ∫ t, ∫ x, f (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hzero
    _ = _ := (integral_prod_symm f hf).symm
end Wiener.Resolutivity.Dirichlet
end
