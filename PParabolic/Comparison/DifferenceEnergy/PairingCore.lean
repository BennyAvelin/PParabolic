/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.ProfileResidual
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

/-- Class-valued coefficients retain both genuine integrated pairings. -/
theorem _root_.PParabolic.Comparison.Internal.mixedProfileResidual_eq_integral_classes (p : PParabolic.Exponent) (b T : ℝ)
    (BQ : Q →L[ℝ] E →L[ℝ] ℝ) (BF : F →L[ℝ] E →L[ℝ] ℝ)
    (q : Lp Q p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (f : Lp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (u : Lp E p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    PParabolic.Comparison.Internal.mixedProfileResidual (E := E) (Q := Q) (F := F) p b T BQ BF q f u =
      ∫ t, BQ (q t) (u t)+BF (f t) (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hq : Integrable (fun t => BQ (q t) (u t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    memLp_one_iff_integrable.mp (BQ.memLp_of_bilin 1 (Lp.memLp q) (Lp.memLp u))
  have hf : Integrable (fun t => BF (f t) (u t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    memLp_one_iff_integrable.mp (BF.memLp_of_bilin 1 (Lp.memLp f) (Lp.memLp u))
  change BQ.lpPairing (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) p.dual.q p.q q u +
    BF.lpPairing (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) p.dual.q p.q f u = _
  rw [ContinuousLinearMap.lpPairing_eq_integral,ContinuousLinearMap.lpPairing_eq_integral,
    integral_add hq hf]
end Wiener
