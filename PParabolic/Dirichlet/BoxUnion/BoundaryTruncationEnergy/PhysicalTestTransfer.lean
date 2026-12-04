/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EndpointIntegrabilityTransfer
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Normalized and physical AE-equal tests have the same physical dual
pairing and the same integrability. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_equal_test_physical_pairing {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a T : ℝ} (v : PParabolic.FunctionSpaces.Evolution.Time 0 T → X) (w : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → X)
    (h : v =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] fun t => w (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t))
    (f : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → StrongDual ℝ X) :
    let g := fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)
    (Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => g (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t)
      (v (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t))) (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) ↔
      Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => f t (w t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T))) ∧
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), g (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t)
      (v (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t)) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), f t (w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T) := by
  have hphys := (PParabolic.Equation.Internal.Reception.TimeTranslation.measurePreserving_unshiftTime (H := T) a).quasiMeasurePreserving.ae h
  have heq : (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) =>
      f (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t))
        (v (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t))) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)]
      (fun t => f t (w t)) := by
    filter_upwards [hphys] with t ht
    have hs : PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) = t := by
      apply Subtype.ext
      simp [PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime,PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime]
    rw [ht,hs]
  exact ⟨⟨fun hi => hi.congr heq,fun hi => hi.congr heq.symm⟩, integral_congr_ae heq⟩
end Wiener.Resolutivity.Dirichlet
end
