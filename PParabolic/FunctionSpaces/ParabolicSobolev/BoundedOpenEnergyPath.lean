/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.CanonicalDual
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import PParabolic.FunctionSpaces.GelfandTriple.Source.LionsMagenesEnergyPath
public import PParabolic.FunctionSpaces.Sobolev.LipschitzSobolevComposition
public import PParabolic.FunctionSpaces.ParabolicSobolev.Gelfand
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
public import PParabolic.Analysis.MovingTimeAverages
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletFiniteProjections
public import PParabolic.FunctionSpaces.Sobolev.ZeroTracePoincare
public import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
public import PParabolic.Analysis.NormalizedMidpoint
public import PParabolic.Analysis.LpDuality.InnerPairing
public import PParabolic.Analysis.TestFunctions.SmoothTest
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Measure.Prod
public import PParabolic.Analysis.EuclideanMidpointIntegral
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


/-! The abstract energy identity on a bounded open set. -/

@[expose] public section

open MeasureTheory Set Wiener.Evolution
open scoped ENNReal Topology ContDiff

noncomputable section

namespace Wiener.Resolutivity.Dirichlet

/-- Assuming the weak formulation `hweak`, there is a unique continuous L²
representative whose adjoint increments and energy differences satisfy the
source identities on the closed time interval. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Resolutivity.Dirichlet.sourceA3_bounded_open_parent
    {n : ℕ} (_hn : 1 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (_hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b)
    {u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD}
    {f : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweak : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, f t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    ∃! U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, PParabolic.FunctionSpaces.ValueLp D),
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b]
        (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
        PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U s) =
          ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
        (1 / 2 : ℝ) * ‖U t‖ ^ 2 - (1 / 2 : ℝ) * ‖U s‖ ^ 2 =
          ∫ τ, f τ (u τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  exact PParabolic.FunctionSpaces.Internal.Resolutivity.Obstacle.sourceA3_parent
    (j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) hab hu hf hweak

end Wiener.Resolutivity.Dirichlet

end
