/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
public import PParabolic.Equation.Weak.Basic.MeasureAdapters
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter Function MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal
namespace Wiener.Resolutivity.Dirichlet

/-- Integrate a whole-space integrable function supported in an inner
cylinder by the project's actual time and spatial measures. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_integral_inner_window_of_support {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    (G : PParabolic.Space n × ℝ → ℝ) (hG : Integrable G volume)
    (hs : Function.support G ⊆ D ×ˢ Ioo b T) :
    Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => G (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x in D, G (x,t.val))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    (∫ y, G y) = ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x in D, G (x,t.val))
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  have hcyl : Integrable G (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := hG.mono_measure (by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact Measure.restrict_le_self)
  have hinner : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => G (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := memLp_one_iff_integrable.mp
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr (memLp_one_iff_integrable.mpr hcyl))
  have hf := PParabolic.FunctionSpaces.Internal.BochnerFoundations.bochner_fubini D b T _ hinner
  refine ⟨hinner,hf.2.1,?_⟩
  calc
    _ = ∫ y, G y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy =>
        notMem_support.mp (fun h => hy (hs h)))).symm
    _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, G (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T G).symm
    _ = _ := hf.2.2.1

end Wiener.Resolutivity.Dirichlet
end
