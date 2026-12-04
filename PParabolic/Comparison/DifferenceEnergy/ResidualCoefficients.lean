/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener.Necessity
/-- The original difference's literal forward time difference quotient. -/
@[expose] def _root_.PParabolic.Comparison.Internal.Necessity.differenceResidualValue {n : ℕ} (b T h : ℝ)
    (u v : PParabolic.Space n × ℝ → ℝ) : PParabolic.Space n × ℝ → ℝ :=
  PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => v y-u y))

/-- The average of the original mixed flux, with its original orientation. -/
@[expose] def _root_.PParabolic.Comparison.Internal.Necessity.differenceResidualFlux {n : ℕ} (p : PParabolic.Exponent) (b T h : ℝ)
    (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
  fun y => PParabolic.HilbertVec.ofVec fun i => PParabolic.Analysis.Internal.movingTimeAverage h
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T
      (fun z => (PParabolic.Equation.pFlux p (Gv z)-PParabolic.Equation.pFlux p (Gu z)) i) (y.1,t)) y.2

end Wiener.Necessity
