/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.AveragedResidual.BackwardAverage
import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PParabolic.Equation.Analysis.SmoothApproximation.FiniteSelectionRealization
public import PParabolic.FunctionSpaces.TimeDependent.DistributionalWeakLimit
public import PParabolic.Equation.Weak.ResidualSource
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletEhrling
public import PParabolic.Equation.Weak.AveragedResidual.JointTimeIdentity
public import PParabolic.Equation.Evolution.TruncationDissipativity
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletTimeCompactness
public import PParabolic.FunctionSpaces.TimeDependent.BochnerDirichlet
public import PParabolic.Equation.Analysis.AveragedSuperposition
public import PParabolic.FunctionSpaces.Sobolev.BochnerFoundations.SobolevApplications
public import PParabolic.FunctionSpaces.TimeDependent.PositivePartTimeIdentity
public import PParabolic.FunctionSpaces.TimeDependent.InitialApproximation
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import PParabolic.Analysis.FiniteMeasureNormConvergence
public import PParabolic.Analysis.SmoothApproximation.BoundedSpaceTimeL1
public import PParabolic.Equation.Evolution.FluxProductBounds
public import PParabolic.Equation.Evolution.SpaceTimeDualOperators
public import PParabolic.Equation.Operator.MintyIdentification
public import PParabolic.Equation.Weak.AveragedResidual.FluxLimit
public import PParabolic.Equation.Weak.Testing.IntegralSections
public import PParabolic.Equation.Weak.TruncatedEnergyOpen
public import PParabolic.FunctionSpaces.Sobolev.Replacement.FullDifference
public import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.FullTruncation
public import PParabolic.FunctionSpaces.TimeDependent.AffineNormBounds
public import PParabolic.FunctionSpaces.TimeDependent.AffinePrimitive
public import PParabolic.FunctionSpaces.TimeDependent.StepProductProfiles
public import PParabolic.FunctionSpaces.TimeDependent.TimeTranslationIntegrals
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.AveragedResidual
end Wiener.LocalEnergy.Weak.AveragedResidual


/-! On the cutoff window, moving the source extension to a later slab leaves
the backward average unchanged when the averaging window stays after it. -/
public section
noncomputable section
open MeasureTheory Set
open Wiener.LocalEnergy.Weak.Testing

namespace Wiener.LocalEnergy.Weak.AveragedResidual

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.backward_average_sourceExtension_eq_on_window
    {α : Type*} [MeasurableSpace α] {b b' T a c δ t : ℝ}
    (hbb' : b < b') (hgap : δ < a-b')
    (ht : t ∈ Icc a c) (hcT : c < T)
    (f : α × ℝ → ℝ) (x : α) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b' T f (x,s)) t =
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage δ (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T f (x,s)) t := by
  unfold PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hrlo : b' < t-r := by
    have htr : t-r ≥ a-δ := by linarith [ht.1, hr.2]
    linarith
  have hrhi : t-r < T := by linarith [hr.1,ht.2,hcT]
  have hrlo' : b < t-r := hbb'.trans hrlo
  simp [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, Set.mem_Ioo, hrlo, hrlo', hrhi]

end Wiener.LocalEnergy.Weak.AveragedResidual
