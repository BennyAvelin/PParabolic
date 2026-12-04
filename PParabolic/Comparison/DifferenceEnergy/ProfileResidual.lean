/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.ScalarTensorDensity
public import PParabolic.Equation.Operator.FluxLpContinuity
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener
variable {E Q F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual continuous residual of two dual coefficient profiles and one test profile. -/
@[expose] def _root_.PParabolic.Comparison.Internal.mixedProfileResidual (p : PParabolic.Exponent) (b T : ℝ)
    (BQ : Q →L[ℝ] E →L[ℝ] ℝ) (BF : F →L[ℝ] E →L[ℝ] ℝ)
    (q : Lp Q p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (f : Lp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    Lp E p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ] ℝ := by
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  exact BQ.lpPairing (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) p.dual.q p.q q +
    BF.lpPairing (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) p.dual.q p.q f

/-- Both dual pairings are genuine integrals, and the constructed residual is their sum. -/
private theorem mixedProfileResidual_eq_integral (p : PParabolic.Exponent) (b T : ℝ)
    (BQ : Q →L[ℝ] E →L[ℝ] ℝ) (BF : F →L[ℝ] E →L[ℝ] ℝ)
    (q : PParabolic.FunctionSpaces.Evolution.Time b T → Q) (f : PParabolic.FunctionSpaces.Evolution.Time b T → F)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → E)
    (hq : MemLp q p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    Integrable (fun t => BQ (q t) (z t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    Integrable (fun t => BF (f t) (z t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    PParabolic.Comparison.Internal.mixedProfileResidual (E := E) (Q := Q) (F := F) p b T BQ BF (hq.toLp q) (hf.toLp f) (hz.toLp z) =
      ∫ t, BQ (q t) (z t)+BF (f t) (z t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hqi := memLp_one_iff_integrable.mp (BQ.memLp_of_bilin 1 hq hz)
  have hfi := memLp_one_iff_integrable.mp (BF.memLp_of_bilin 1 hf hz)
  refine ⟨hqi,hfi,?_⟩
  change (BQ.lpPairing (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) p.dual.q p.q (hq.toLp q) (hz.toLp z)) +
    (BF.lpPairing (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) p.dual.q p.q (hf.toLp f) (hz.toLp z)) = _
  rw [ContinuousLinearMap.lpPairing_eq_integral,ContinuousLinearMap.lpPairing_eq_integral,
    integral_add hqi hfi]
  apply congrArg₂ (fun x y : ℝ => x+y)
  · apply integral_congr_ae
    filter_upwards [hq.coeFn_toLp,hz.coeFn_toLp] with t hqt hzt
    rw [hqt,hzt]
  · apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hz.coeFn_toLp] with t hft hzt
    rw [hft,hzt]

end Wiener
