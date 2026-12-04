/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Caccioppoli.Physical
public import PParabolic.FunctionSpaces.TimeDependent.LocalEnergy.PowerWeights
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Caccioppoli
end Wiener.LocalEnergy.Caccioppoli


/-! Physical interpretation of the original weighted time-chain terms. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace Wiener.LocalEnergy.Caccioppoli
open Evolution

variable {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T : ℝ}

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.power_mul_weightedEnergy_eq_endpoint
    (χ : PParabolic.Space n → ℝ) (θ : ℝ → ℝ) (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    θ t.val ^ p.val * PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy (fun x => χ x ^ p.val) (u t) =
      (1 / 2 : ℝ) * PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.endpointEnergy p D χ θ u t := by
  unfold PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.endpointEnergy
  rw [integral_mul_const]
  have heq : (∫ x, χ x ^ p.val * (u t x)^2 ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, (u t x)^2 * χ x ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    apply integral_congr_ae
    filter_upwards with x
    exact mul_comm _ _
  rw [heq]
  ring

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.ae_abs_temporal_work
    (χ : PParabolic.Space n → ℝ) (θ : ℝ → ℝ)
    (hχ0 : ∀ x, 0 ≤ χ x) (hθ0 : ∀ t, 0 ≤ θ t)
    {U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} {u : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] u.interior t) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      |(p.val * θ t.val ^ (p.val-1) * deriv θ t.val) *
        PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy (fun x => χ x ^ p.val) (u.interior t)| =
      (p.val / 2) * ∫ x, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.temporalDensity p χ θ U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  filter_upwards [hshare] with t ht
  have hE : (∫ x, χ x ^ p.val * (u.interior t x)^2 ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, (U (x,t))^2 * χ x ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    rw [hx, mul_comm]
  have hEnonneg : 0 ≤ ∫ x, (U (x,t))^2 * χ x ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hχ0 _) _)
  unfold PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.temporalDensity
  dsimp only
  rw [hE, integral_mul_const, integral_mul_const, abs_mul, abs_mul, abs_mul,
    abs_of_pos p.pos, abs_of_nonneg (Real.rpow_nonneg (hθ0 _) _),
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2), abs_of_nonneg hEnonneg]
  ring

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity_nonneg (χ : PParabolic.Space n → ℝ) (θ : ℝ → ℝ)
    (hχ0 : ∀ x, 0 ≤ χ x) (hθ0 : ∀ t, 0 ≤ θ t)
    (a : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n) (y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) :
    0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity p χ θ a y :=
  mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_nonneg (hχ0 _) _)) (Real.rpow_nonneg (hθ0 _) _)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.spatialDensity_nonneg (χ : PParabolic.Space n → ℝ) (θ : ℝ → ℝ)
    (hθ0 : ∀ t, 0 ≤ θ t)
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) :
    0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.spatialDensity p χ θ U y :=
  mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg (hθ0 _) _)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.temporalDensity_nonneg (χ : PParabolic.Space n → ℝ) (θ : ℝ → ℝ)
    (hχ0 : ∀ x, 0 ≤ χ x) (hθ0 : ∀ t, 0 ≤ θ t)
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) :
    0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.temporalDensity p χ θ U y :=
  mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hχ0 _) _))
    (Real.rpow_nonneg (hθ0 _) _)) (abs_nonneg _)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.endpointEnergy_nonneg (χ : PParabolic.Space n → ℝ) (θ : ℝ → ℝ)
    (hχ0 : ∀ x, 0 ≤ χ x) (hθ0 : ∀ t, 0 ≤ θ t)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.endpointEnergy p D χ θ u t :=
  integral_nonneg fun _x => mul_nonneg
    (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hχ0 _) _)) (Real.rpow_nonneg (hθ0 _) _)

end Wiener.LocalEnergy.Caccioppoli
