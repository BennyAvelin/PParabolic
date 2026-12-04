/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.BoundedOpenEnergyPath
public import PParabolic.FunctionSpaces.TimeDependent.DistributionalWeakLimit
public import PParabolic.Analysis.Brouwer.AcuteAngle
public import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.Affine
public import PParabolic.FunctionSpaces.GelfandTriple.Source.PositivePartEnergyChainRule
public import PParabolic.FunctionSpaces.TimeDependent.BochnerDirichlet
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletTimeCompactness
public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Family
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls
public import PParabolic.Analysis.EssentialLowerLimit
public import PParabolic.Analysis.MinimizingSequence
public import PParabolic.FunctionSpaces.Sobolev.BochnerFoundations.SobolevApplications
public import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.Banach
public import PParabolic.FunctionSpaces.Sobolev.Energy.SpaceClosure
public import PParabolic.FunctionSpaces.TimeDependent.InitialApproximation
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
public import Mathlib.MeasureTheory.Measure.WithDensity
public import PParabolic.Analysis.BoundedSuperposition
public import PParabolic.Analysis.CompactStateSuperposition
public import PParabolic.Analysis.FiniteMeasureNormConvergence
public import PParabolic.FunctionSpaces.GelfandTriple.SpatialDualOperators
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.NonnegativeDensity
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Restriction
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletTruncation
public import PParabolic.FunctionSpaces.Sobolev.Replacement.FullGradient
public import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.FullTruncation
public import PParabolic.FunctionSpaces.TimeDependent.AffineNormBounds
public import PParabolic.FunctionSpaces.TimeDependent.AffinePrimitive
public import PParabolic.FunctionSpaces.TimeDependent.StepProductProfiles
public import PParabolic.FunctionSpaces.TimeDependent.StrongTimeAveraging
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

/-- The mixed graph norm is controlled by its scalar Lp, gradient Lp and
scalar L2 components, with the literal source graph carriers. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Resolutivity.Dirichlet.dd36_source_graph_norm_components {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (v : PParabolic.MixedGraph p hD) :
    ‖v‖ ≤ ‖v.val.fst.val.fst‖ + ‖v.val.fst.val.snd‖ + ‖v.val.snd‖ := by
  let w := v.val.fst.val
  have hw : ‖w‖ ≤ ‖w.fst‖ + ‖w.snd‖ := by
    have he : w = WithLp.toLp p.q (w.fst, 0) + WithLp.toLp p.q (0, w.snd) := by
      rw [← WithLp.toLp_add]
      simp only [Prod.mk_add_mk, add_zero, zero_add]
      rfl
    calc
      ‖w‖ = ‖WithLp.toLp p.q (w.fst, 0) + WithLp.toLp p.q (0, w.snd)‖ := congrArg norm he
      _ ≤ ‖WithLp.toLp p.q (w.fst, 0)‖ + ‖WithLp.toLp p.q (0, w.snd)‖ := norm_add_le _ _
      _ = _ := by rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]
  rw [PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm p hD]
  change ‖w‖ + ‖v.val.snd‖ ≤ _
  exact add_le_add hw le_rfl
end Wiener.Resolutivity.Dirichlet
end
