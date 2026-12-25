/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.AveragedResidual.Pairing
import Mathlib.MeasureTheory.Integral.Prod
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.AveragedResidual
end Wiener.LocalEnergy.Weak.AveragedResidual


/-! Product-carrier Lp membership of the literal forward time averages. The
probability-Jensen argument follows `PParabolic.Analysis.MovingTimeAverages`. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Weak.AveragedResidual
section Average
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
variable {μ : Measure A} {ν : Measure B} [SFinite μ] [IsProbabilityMeasure ν]
private theorem scalar_average_bound (p : PParabolic.Exponent) {F : A × B → ℝ}
    (hF : AEStronglyMeasurable F (μ.prod ν)) {C : ℝ≥0∞}
    (hC : ∀ᵐ s ∂ν, eLpNorm (fun t => F (t, s)) p.q μ ≤ C) :
    eLpNorm (fun t => ∫ s, F (t, s) ∂ν) p.q μ ≤ C :=
  PParabolic.Analysis.Internal.MovingTimeAverages.eLpNorm_probability_average_le p hF hC

end Average



/-- Forward averaging preserves the joint space-time Lp class of an actual raw
representative. This uses the original nonlinear flux without commuting it
through the averaging operator. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (p : PParabolic.Exponent) {f : α × ℝ → ℝ}
    (hf : MemLp f p.q (μ.prod volume)) {h : ℝ} (hh : 0<h) :
    MemLp (fun y => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => f (y.1,t)) y.2) p.q (μ.prod volume) := by
  let ν := (ENNReal.ofReal h)⁻¹ • volume.restrict (Ioc 0 h)
  have : IsProbabilityMeasure ν := by
    constructor
    simp only [ν, Measure.smul_apply, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hh)) ENNReal.ofReal_ne_top
  have heq (y : α × ℝ) : (∫ r, f (y.1,y.2+r) ∂ν) =
      PParabolic.Analysis.Internal.movingTimeAverage h (fun t => f (y.1,t)) y.2 := by
    rw [show ν = (ENNReal.ofReal h)⁻¹ • volume.restrict (Ioc 0 h) from rfl,
      integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hh.le]
    rfl
  have hm := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeShift_aestronglyMeasurable μ ν f hf.aestronglyMeasurable
  have hb := Wiener.LocalEnergy.Weak.AveragedResidual.scalar_average_bound p hm (C := eLpNorm f p.q (μ.prod volume))
    (Eventually.of_forall fun r => (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving μ r)).le)
  apply (memLp_iff_eLpNorm_of_ne_zero (p := p.q) (ENNReal.ofReal_pos.mpr p.pos).ne').2
  simpa only [heq] using hb.trans_lt hf.eLpNorm_lt_top

end Wiener.LocalEnergy.Weak.AveragedResidual
