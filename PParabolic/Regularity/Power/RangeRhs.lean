/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Power.RangeDerivatives
public import PParabolic.Regularity.Power.Integrability
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Power
end Wiener.LocalEnergy.Power


/-! Literal joint derivatives and exact RHS convergence for range exhaustion. -/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace Wiener.LocalEnergy.Power

open SobolevTruncation

/-- The joint derivative of the actual smooth range truncation. -/
private theorem fderiv_positiveApprox_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {phi : X → ℝ} {y : X} (hphi : DifferentiableAt ℝ phi y) (delta : ℝ) :
    fderiv ℝ (fun z => PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 delta (phi z)) y =
      PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 delta (phi y) • fderiv ℝ phi y := by
  exact ((PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox_hasDerivAt 0 delta (phi y)).comp_hasFDerivAt y
    hphi.hasFDerivAt).fderiv

/-- Actual physical spatial derivative, for a general joint cutoff. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.testSpatialGradient_positiveApprox {n : ℕ}
    {phi : PParabolic.Space n × ℝ → ℝ} {y : PParabolic.Space n × ℝ}
    (hphi : DifferentiableAt ℝ phi y) (delta : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z => PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 delta (phi z)) y =
      PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 delta (phi y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y := by
  apply PiLp.ext
  intro i
  change fderiv ℝ (fun z => PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 delta (phi z)) y (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 delta (phi y) * fderiv ℝ phi y (PParabolic.FunctionSpaces.Internal.basisVec i, 0)
  rw [Wiener.LocalEnergy.Power.fderiv_positiveApprox_comp hphi delta]
  rfl

/-- Actual time derivative, with no temporal separability assumption. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.testTimeDerivative_positiveApprox {n : ℕ}
    {phi : PParabolic.Space n × ℝ → ℝ} {y : PParabolic.Space n × ℝ}
    (hphi : DifferentiableAt ℝ phi y) (delta : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun z => PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 delta (phi z)) y =
      PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 delta (phi y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y := by
  change fderiv ℝ (fun z => PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 delta (phi z)) y (0, 1) = _
  rw [Wiener.LocalEnergy.Power.fderiv_positiveApprox_comp hphi delta]
  rfl

/-- Under finite original RHS, range exhaustion converges to the exact RHS
with the same energy coefficient. No solution height enters this convergence
or its dominating function. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.tendsto_integral_power_rhs_range {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} (p : PParabolic.Exponent)
    {w phi dt : α → ℝ} {d : α → E} {delta : ℕ → ℝ}
    (hw : AEStronglyMeasurable w μ) (hphi : AEStronglyMeasurable phi μ)
    (hd : AEStronglyMeasurable d μ) (hdt : AEStronglyMeasurable dt μ)
    (hw0 : ∀ᵐ y ∂μ, 0 ≤ w y) (hphi0 : ∀ᵐ y ∂μ, 0 ≤ phi y)
    (hzero : ∀ᵐ y ∂μ, phi y = 0 → d y = 0 ∧ dt y = 0)
    (hR : Integrable (fun y => w y * (‖d y‖ ^ p.val + |dt y|)) μ)
    (hdpos : ∀ k, 0 < delta k) (hdelta : Tendsto delta atTop (𝓝 0)) :
    Tendsto (fun k => ∫ y, w y *
      (‖PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 (delta k) (phi y) • d y‖ ^ p.val +
        |PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 (delta k) (phi y) * dt y|) ∂μ)
      atTop (𝓝 (∫ y, w y * (‖d y‖ ^ p.val + |dt y|) ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence
    (fun y => w y * (‖d y‖ ^ p.val + |dt y|))
  · intro k
    have hs := (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_continuous 0 (delta k)).comp_aestronglyMeasurable hphi
    exact hw.mul (((Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable
      (hs.smul hd).norm).add (hs.mul hdt).norm)
  · exact hR
  · intro k
    filter_upwards [hw0] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg hy (add_nonneg
      (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)))]
    apply mul_le_mul_of_nonneg_left _ hy
    apply add_le_add
    · exact Real.rpow_le_rpow (norm_nonneg _)
        (PParabolic.Regularity.Internal.LocalEnergy.Power.norm_gStep_smul_le (delta k) (phi y) (d y)) p.pos.le
    · simpa only [smul_eq_mul, Real.norm_eq_abs] using
        PParabolic.Regularity.Internal.LocalEnergy.Power.norm_gStep_smul_le (delta k) (phi y) (dt y)
  · filter_upwards [hphi0, hzero] with y hy hz
    have hdlim := PParabolic.Regularity.Internal.LocalEnergy.Power.tendsto_gStep_smul hdpos hdelta hy (fun h => (hz h).1)
    have htlim := PParabolic.Regularity.Internal.LocalEnergy.Power.tendsto_gStep_smul hdpos hdelta hy (fun h => (hz h).2)
    have hpow := hdlim.norm.rpow_const (Or.inr p.pos.le)
    simpa only [smul_eq_mul, Real.norm_eq_abs] using
      (hpow.add htlim.norm).const_mul (w y)

end Wiener.LocalEnergy.Power
