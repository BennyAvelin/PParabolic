/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import PParabolic.Equation.Weak.Trace.SpatialCoherence
public import PParabolic.Equation.Weak.WeakMinLimit
public import PParabolic.Equation.Weak.ResidualSource
public import PParabolic.FunctionSpaces.TimeDependent.StandardAnalysis
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletEhrling
public import PParabolic.Equation.Evolution.TruncationDissipativity
public import PParabolic.Equation.Weak.Renormalized.Distribution
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletTimeCompactness
public import PParabolic.FunctionSpaces.TimeDependent.BochnerDirichlet
public import PParabolic.FunctionSpaces.TimeDependent.LocalEnergy.FullChain
public import PParabolic.Equation.Operator.ShiftedCoercivity
public import PParabolic.FunctionSpaces.Sobolev.Poincare.BallMeanL1
public import PParabolic.Equation.Scaling.InitialTrace
public import PParabolic.Equation.Scaling.Reception.TimeTranslation
public import PParabolic.Analysis.FiniteLpConvergence
public import PParabolic.Analysis.MinimizingSequence
public import PParabolic.FunctionSpaces.TimeDependent.InitialApproximation
public import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.Separation.Basic
public import PParabolic.Analysis.FiniteMeasureNormConvergence
public import PParabolic.Equation.Evolution.FluxProductBounds
public import PParabolic.Equation.Operator.MintyIdentification
public import PParabolic.Equation.Weak.Affine.AddConstant
public import PParabolic.Equation.Weak.EnergyPassage.RealToExtended
public import PParabolic.Equation.Weak.ForcedEnergyEquation
public import PParabolic.Equation.Weak.JointTest
public import PParabolic.Equation.Weak.RawEnergyAdapters
public import PParabolic.Equation.Weak.Testing.DistributionSign
public import PParabolic.Equation.Weak.TruncatedEnergyOpen
public import PParabolic.FunctionSpaces.Sobolev.Replacement.FullDifference
public import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.FullTruncation
public import PParabolic.FunctionSpaces.Sobolev.Restriction.SobolevRestriction
public import PParabolic.FunctionSpaces.Sobolev.Restriction.ZeroExtension
public import PParabolic.FunctionSpaces.TimeDependent.AffineNormBounds
public import PParabolic.FunctionSpaces.TimeDependent.AffinePrimitive
public import PParabolic.FunctionSpaces.TimeDependent.DistributionalWeakLimit
public import PParabolic.FunctionSpaces.TimeDependent.PositivePartTimeIdentity
public import PParabolic.FunctionSpaces.TimeDependent.StepProductProfiles
public import PParabolic.FunctionSpaces.TimeDependent.StrongTimeAveraging
public import PParabolic.FunctionSpaces.TimeDependent.TimeTranslationIntegrals
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
open Wiener Wiener.Evolution Wiener.LocalEnergy Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Singular.continuous_ae_slice_order_pointwise
    {n : ℕ} (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (f g : PParabolic.Space n → ℝ) (hf : ContinuousOn f D) (hg : ContinuousOn g D)
    (hfg : f ≤ᵐ[volume.restrict D] g) :
    ∀ x ∈ D, f x ≤ g x := by
  intro x hx
  by_contra hnot
  have hstrict : g x < f x := lt_of_not_ge hnot
  have hfAt : ContinuousAt f x := (hf x hx).continuousAt (hD.mem_nhds hx)
  have hgAt : ContinuousAt g x := (hg x hx).continuousAt (hD.mem_nhds hx)
  have hdiff : ContinuousAt (fun y => f y - g y) x := hfAt.sub hgAt
  have hpos : {y | 0 < f y - g y} ∈ 𝓝 x :=
    hdiff.eventually (Ioi_mem_nhds (sub_pos.mpr hstrict))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hD.mem_nhds hx) hpos)
  have hballD : Metric.ball x r ⊆ D := by
    intro y hy
    exact (hball hy).1
  have hballPos : ∀ y ∈ Metric.ball x r, g y < f y := by
    intro y hy
    exact sub_pos.mp (hball hy).2
  have hfalse : ∀ᵐ y ∂volume.restrict (Metric.ball x r), False := by
    filter_upwards [ae_mono (Measure.restrict_mono hballD le_rfl) hfg,
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hle hy
    exact (not_le_of_gt (hballPos y hy)) hle
  have hzero : volume (Metric.ball x r) = 0 := by
    have hzeroUniv : (volume.restrict (Metric.ball x r)) Set.univ = 0 := by
      simpa using (ae_iff.mp hfalse)
    simpa using hzeroUniv
  exact ((Metric.isOpen_ball.measure_pos volume ⟨x, Metric.mem_ball_self hr⟩).ne' hzero)

end Wiener.LocalEnergy.Singular
