/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Reflection.Basic
public import PParabolic.Regularity.Singular.TimeComparison.Equation
public import PParabolic.Regularity.Singular.TimeComparison.Parameters
import PParabolic.Existence.CauchyDirichlet.HomogeneousOrder
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Source time comparison on the original continuous L² energy path.
No joint continuity is used. -/

public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution

-- The source radius/support binders are retained although time comparison is valid more generally.
set_option linter.unusedVariables false in
/-- The exact singular time order at every ordered pair of positive closed times.
The source bounded nonnegative datum is supported in B_R; the actual equation
and its scaled initial datum are transported internally. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.energy_time_order
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hpHigh : p.val < 2)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T)
    (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (6 * R) : Set (PParabolic.Space n))) (M : ℝ)
    (h0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6 * R)), 0 ≤ u0 x ∧ u0 x ≤ M)
    (hs : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6 * R)),
      x ∉ PParabolic.euclideanBall R → u0 x = 0)
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (6 * R)) 0 T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (6 * R))
      (PParabolic.Analysis.isBounded_euclideanBall (6 * R)) (PParabolic.Regularity.Internal.LocalEnergy.Singular.energy_exponent_of_e15 hn p hpLow)
      hT u0 (fun _ _ _ => 0) u) :
    ∀ t τ : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, 0 < t.val → t.val ≤ τ.val →
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6 * R)),
        u τ x ≤ (τ.val / t.val) ^ (1 / (2 - p.val)) * u t x := by
  intro t τ ht htτ
  let A : ℝ := (τ.val/t.val)^(1/(2-p.val))
  let c : ℝ := A^(p.val-2)
  obtain ⟨hA1,hc,hcle,hct,hbalance⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.time_amplitude_parameters hpHigh ht htτ
  change 1 ≤ A at hA1
  change 0 < c at hc
  change c ≤ 1 at hcle
  change c*τ.val = t.val at hct
  change A*c = A^(p.val-1) at hbalance
  have hA : 0 < A := zero_lt_one.trans_le hA1
  have hhor : c*T ≤ T := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hcle hT.le
  have huR := hu.restrictHorizon (hbt := mul_pos hc hT) hhor
  have hscaled := PParabolic.Regularity.Internal.LocalEnergy.Singular.evolutionSolution_scaledEnergyPath (PParabolic.Regularity.Internal.LocalEnergy.Singular.energy_exponent_of_e15 hn p hpLow)
    hc hT hA hbalance huR
  have hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)), u0 x ≤ (A • u0) x := by
    filter_upwards [h0, Lp.coeFn_smul A u0] with x hx hsmul
    rw [hsmul, Pi.smul_apply, smul_eq_mul]
    exact le_mul_of_one_le_left hx.1 hA1
  have hcmp := hu.le_of_initial_le (PParabolic.Regularity.Internal.LocalEnergy.Singular.energy_exponent_of_e15 hn p hpLow) hT hscaled hi
  have hit : PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hhor (PParabolic.Regularity.Internal.LocalEnergy.Singular.dilateClosedTime hc τ) = t := Subtype.ext hct
  have hpath : PParabolic.Regularity.Internal.LocalEnergy.Singular.scaledEnergyPath hc A (u.restrictHorizon hhor) τ = A • u t := by
    change A • u (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hhor (PParabolic.Regularity.Internal.LocalEnergy.Singular.dilateClosedTime hc τ)) = A • u t
    rw [hit]
  have horder := hcmp τ
  rw [hpath] at horder
  filter_upwards [horder, Lp.coeFn_smul A (u t)] with x hx hsmul
  rw [hsmul, Pi.smul_apply, smul_eq_mul] at hx
  exact hx

end Wiener.LocalEnergy.Singular
