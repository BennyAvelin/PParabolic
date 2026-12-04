/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Exponent
import PParabolic.Analysis.Euclidean
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.LiminfLimsup
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.Coercivity
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
import PParabolic.Obstacle.Shifted.PenaltyProductEnergy.EndpointLowerSemicontinuity
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.TimeFluxSupport
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.WeakReactionDual
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.ObstacleGapLowerLimit

import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.CommonWeakLimitData
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.ObstacleGapLowerLimit
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cPreAXAddCommMonoid PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cPreAXModule
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cPreADualAdd PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cPreADualSpace PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cPreADualLower
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cPreAXStarAdd PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cPreAXStarSpace PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168cPreAXStarModule

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_step2_contact_zero_support {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : d.X) (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (muKGap : ℕ → ℝ)
    (hMuKGapEventually : ∀ ε, 0 < ε → ∀ᶠ k in atTop,
      muKGap k > -ε)
    (hMuKGapLimit : Tendsto muKGap
      atTop (𝓝 (-(∫ y, mu y*(P u y-d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))))
    (hObstacle : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, P u y ≥ d.psiExtension y)
    (hMuBounds : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      0 ≤ mu y ∧ mu y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) :
    let muFixedObstacle : ℝ :=
      ∫ y, mu y*(P u y-d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
    muFixedObstacle ≤ 0 ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, 0 ≤ mu y) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, 0 ≤ P u y-d.psiExtension y) ∧
      (∫ y, mu y*(P u y-d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) = 0 ∧
      (mu : PParabolic.Space n × ℝ → ℝ) *
        (fun y => P u y-d.psiExtension y) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
          (fun _ => 0) := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  let _ : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  let _ : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let muFixedObstacle : ℝ :=
    ∫ y, mu y*(P u y-d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  have hGapLimit := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_step2_obstacle_gap_memLp_q d P u
  have hMuFixedNonpos : muFixedObstacle ≤ 0 := by
    by_contra hnot
    have hpositive : 0 < muFixedObstacle := lt_of_not_ge hnot
    have hUpper : ∀ᶠ k in atTop,
        muKGap k < -muFixedObstacle/2 := by
      have hNhdBound : -muFixedObstacle < -muFixedObstacle/2 := by nlinarith [hpositive]
      have hNhd : Set.Iio (-muFixedObstacle/2) ∈ 𝓝 (-muFixedObstacle) :=
        isOpen_Iio.mem_nhds hNhdBound
      exact hMuKGapLimit.eventually hNhd
    have hLower := hMuKGapEventually (muFixedObstacle/4) (by positivity)
    obtain ⟨k, hboth⟩ := (hUpper.and hLower).exists
    rcases hboth with ⟨hhi, hlo⟩
    have hlo' : -(muFixedObstacle/4) < muKGap k := by linarith [hlo]
    have hhi' : muKGap k < -(muFixedObstacle/2) := by linarith [hhi]
    have hquarter_lt : -(muFixedObstacle/4) < -(muFixedObstacle/2) := lt_trans hlo' hhi'
    nlinarith [hquarter_lt, hpositive]
  have hFixedNonnegAE : 0 ≤ᵐ[μ]
      (fun y => mu y*(P u y-d.psiExtension y)) := by
    filter_upwards [hObstacle, hMuBounds] with y hobs hmu
    exact mul_nonneg hmu.1 (sub_nonneg.mpr hobs)
  have hMuFixedNonneg : 0 ≤ muFixedObstacle := by
    dsimp [muFixedObstacle]
    exact integral_nonneg_of_ae hFixedNonnegAE
  have hFixedZero : muFixedObstacle = 0 := le_antisymm hMuFixedNonpos hMuFixedNonneg
  have hFixedIntegrable : Integrable
      (fun y => mu y*(P u y-d.psiExtension y)) μ := by
    have hmuDual : MemLp (mu : PParabolic.Space n × ℝ → ℝ) p.dual.q μ :=
      (Lp.memLp mu).mono_exponent le_top
    exact hmuDual.integrable_mul hGapLimit
  have hFixedIntegralZero :
      (∫ y, mu y*(P u y-d.psiExtension y) ∂μ) = 0 := by
    simpa only [muFixedObstacle] using hFixedZero
  have hContactAE :
      (fun y => mu y*(P u y-d.psiExtension y)) =ᵐ[μ] (fun _ => 0) :=
    (integral_eq_zero_iff_of_nonneg_ae hFixedNonnegAE hFixedIntegrable).mp
      hFixedIntegralZero
  exact ⟨hMuFixedNonpos,
    (by filter_upwards [hMuBounds] with y hy; exact hy.1),
    (by filter_upwards [hObstacle] with y hy; exact sub_nonneg.mpr hy),
    hFixedIntegralZero, hContactAE⟩


end Wiener.Resolutivity.Obstacle
end
