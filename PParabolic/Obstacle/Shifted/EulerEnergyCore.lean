/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import PParabolic.Existence.Rothe.Legacy.EulerScheme
public import PParabolic.Obstacle.Shifted.EulerDualBudget
public import PParabolic.FunctionSpaces.TimeDependent.AffineProfiles
public import PParabolic.Existence.Rothe.EulerEnergyCore
public import PParabolic.Existence.Rothe.EulerEnergyPathEstimates
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ReactionDualConstruction
import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual
import PParabolic.Existence.Rothe.Variational.AffineStepIdentity
import PParabolic.FunctionSpaces.Sobolev.Energy.SourceSpaces
import PParabolic.FunctionSpaces.TimeDependent.StepProductProfiles
import PParabolic.Existence.Rothe.Variational.AffineInterpolantBudget
import PParabolic.Existence.Rothe.Legacy.EulerCellSteps
import PParabolic.Obstacle.Shifted.EulerUniformGeometry
import PParabolic.Existence.HomogeneousReplacement.Degenerate.Discrete.FiniteBounds
import PParabolic.Analysis.EpsilonYoung
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle
namespace Wiener.Resolutivity.Obstacle.CData
end Wiener.Resolutivity.Obstacle.CData


@[expose] public section

noncomputable section

namespace Wiener.Resolutivity.Obstacle

open MeasureTheory Filter
open scoped ENNReal

theorem _root_.PParabolic.ShiftedObstacleData.toEvolutionData_center {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    (↑d : PParabolic.RotheData n p).center = d.center := rfl

theorem _root_.PParabolic.ShiftedObstacleData.toEvolutionData_radius {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    (↑d : PParabolic.RotheData n p).radius = d.radius := rfl

theorem _root_.PParabolic.ShiftedObstacleData.toEvolutionData_T {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    (↑d : PParabolic.RotheData n p).T = d.T := rfl

theorem _root_.PParabolic.ShiftedObstacleData.toEvolutionData_D {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    (↑d : PParabolic.RotheData n p).D = d.D := rfl

theorem _root_.PParabolic.ShiftedObstacleData.toEvolutionData_q {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    (↑d : PParabolic.RotheData n p).q = d.q := rfl

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerHilbertEnergyIdentity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u v : H) :
    inner ℝ (u - v) u = (‖u‖ ^ 2 - ‖v‖ ^ 2 + ‖u - v‖ ^ 2) / 2 := by
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerHilbertEnergyIdentity u v

private theorem eulerBeta_bounds {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (y : PParabolic.Space n × ℝ) (s : ℝ) :
    -PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y s ∧
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y s ≤ 0 := by
  have hc : 0 ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y := le_max_right _ _
  have ht : 0 ≤ min (max (-s) 0 / epsilon) 1 :=
    le_min (div_nonneg (le_max_right _ _) he.le) (by norm_num)
  have ht1 : min (max (-s) 0 / epsilon) 1 ≤ 1 := min_le_right _ _
  constructor
  · change -PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y ≤
      -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) * min (max (-s) 0 / epsilon) 1
    have hmul := mul_le_mul_of_nonneg_left ht1 hc
    nlinarith
  · change -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) * min (max (-s) 0 / epsilon) 1 ≤ 0
    rw [neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hc ht)

private theorem eulerBetaValue_lower {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (y : PParabolic.Space n × ℝ) (s w : ℝ) :
    -PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y * |w| ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y s * w := by
  obtain ⟨hlo, hhi⟩ := eulerBeta_bounds d epsilon he y s
  have hc : 0 ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y := le_max_right _ _
  by_cases hw : 0 ≤ w
  · have hmul := mul_le_mul_of_nonneg_right hlo hw
    simpa [abs_of_nonneg hw] using hmul
  · have hw' : w ≤ 0 := le_of_not_ge hw
    have hright : 0 ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y s * w :=
      mul_nonneg_of_nonpos_of_nonpos hhi hw'
    have hleft : -PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y * |w| ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (abs_nonneg w)
    exact hleft.trans hright

private theorem eulerPairingIntegrandLower (p : PParabolic.Exponent) :
    ∃ cp Cp : ℝ, 0 < cp ∧ 0 < Cp ∧
      ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (_he : 0 < epsilon)
        (v : d.V) (y : PParabolic.Space n × ℝ),
        cp * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v y.1‖ ^ p.val -
            Cp * (‖d.aExtension y‖ ^ p.val + (d.delta : ℝ) ^ p.val) -
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y *
              |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
                v y.1| ≤
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon v v y.2 y.1 := by
  obtain ⟨cp, Cp, hcp, hCp, hbounds⟩ := PParabolic.Existence.Internal.shiftedFlux_pointwise_bounds p
  refine ⟨cp, Cp, hcp, hCp, ?_⟩
  intro n d epsilon he v y
  have hsing : p.val ≤ 2 → 0 < d.delta := by
    intro hp
    have hd := d.delta_range
    rw [if_pos hp] at hd
    exact hd.1
  have hdeg : 2 < p.val → d.delta = 0 := by
    intro hp
    have hd := d.delta_range
    rw [if_neg (not_le_of_gt hp)] at hd
    exact hd
  let z := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v y.1
  have hflux := hbounds d.dimension_pos d.delta hsing hdeg
    (d.aExtension y) z z
  have hflux' : cp * ‖z‖ ^ p.val -
        Cp * (‖d.aExtension y‖ ^ p.val + (d.delta : ℝ) ^ p.val) ≤
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z) z := by
    simpa [PParabolic.Existence.Internal.shiftedFlux] using hflux.2.1
  let w := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1
  have hpen := eulerBetaValue_lower d epsilon he y
    (w - d.psiExtension y) w
  change cp * ‖z‖ ^ p.val -
      Cp * (‖d.aExtension y‖ ^ p.val + (d.delta : ℝ) ^ p.val) -
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y * |w| ≤
    inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z) z +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (w - d.psiExtension y) * w
  linarith only [hflux', hpen]

private theorem realEnergyTelescopes (N : ℕ) (e : ℕ → ℝ) :
    ∑ k ∈ Finset.range N, (e (k + 1) - e k) = e N - e 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      ring

private theorem realEnergySummed (N : ℕ) (e jump grad load : ℕ → ℝ)
    (h : ∀ k < N, (e (k + 1) - e k) / 2 + jump k + grad k ≤ load k) :
    (e N - e 0) / 2 + (∑ k ∈ Finset.range N, jump k) +
      (∑ k ∈ Finset.range N, grad k) ≤ ∑ k ∈ Finset.range N, load k := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hp := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
      have hn := h N (Nat.lt_succ_self N)
      simp only [Finset.sum_range_succ]
      linarith only [hp, hn]

private theorem eulerAffineCellError {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (a tau : ℝ) (htau : 0 < tau) (x y : H) :
    (∫ t in Set.Ioc a (a + tau),
      ‖(x + ((t-a)/tau) • (y-x)) - y‖ ^ 2) =
      tau / 3 * ‖y-x‖ ^ 2 := by
  have heq (t : ℝ) : (x + ((t-a)/tau) • (y-x)) - y =
      - (1 - (t-a)/tau) • (y-x) := by
    rw [neg_smul, sub_smul, one_smul]
    abel
  have hpoint (t : ℝ) : ‖(x + ((t-a)/tau) • (y-x)) - y‖ ^ 2 =
      (1 - (t-a)/tau)^2 * ‖y-x‖^2 := by
    rw [heq, norm_smul, Real.norm_eq_abs, mul_pow, abs_neg, sq_abs]
  simp_rw [hpoint]
  rw [← intervalIntegral.integral_of_le (le_add_of_nonneg_right htau.le),
    intervalIntegral.integral_mul_const,
    PParabolic.Existence.Internal.Evolution.integral_remaining_cell_sq a tau htau]

private theorem eulerSourceAffineCellError {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (k : Fin N) :
    (∫ t in Set.Ioc ((k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)
        ((k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN),
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSegment d N hN u k t -
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ)‖ ^ 2) =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / 3 *
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ) -
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.castSucc)‖ ^ 2 := by
  have htau : 0 < PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN := by
    exact div_pos d.T_pos (by exact_mod_cast hN)
  exact eulerAffineCellError _ _ htau _ _

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerEnergyCoreGraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerEnergyCoreGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerEnergyCoreDualNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerEnergyCoreDualNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerEnergyCoreDualHolderConjugate (p : PParabolic.Exponent) : ENNReal.HolderConjugate p.dual.q p.q :=
  p.holder_conjugate.symm

private theorem eulerSpatialCoercivity (p : PParabolic.Exponent) :
    ∃ cp Cp : ℝ, 0 < cp ∧ 0 < Cp ∧
      ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
        (v : d.V) (t : ℝ) (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d),
        (∫ x, (cp * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x‖ ^ p.val -
          Cp * (‖d.aExtension (x,t)‖ ^ p.val + (d.delta : ℝ) ^ p.val)) -
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t) *
            |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht v v := by
  obtain ⟨cp, Cp, hc, hC, hp⟩ := eulerPairingIntegrandLower p
  refine ⟨cp, Cp, hc, hC, ?_⟩
  intro n d epsilon he v t ht
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  have hd : 2 < p.val → d.delta = 0 := by
    intro hp'
    have hr := d.delta_range
    rw [if_neg (not_le_of_gt hp')] at hr
    exact hr
  have hbase := (PParabolic.Existence.Internal.shiftedFlux_integrability d.dimension_pos p d.delta hd
    (fun x => d.aExtension (x,t)) (fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x)
    ht.2.1 (Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v)) cp Cp).2
  have hcoef : MemLp (fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)) p.dual.q
      (PParabolic.FunctionSpaces.spatialMeasure d.D) := ht.2.2.mono_exponent le_top
  have hval : MemLp (fun x => |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
    simpa only [Real.norm_eq_abs] using (Lp.memLp
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v)).norm
  have hpen := hcoef.integrable_mul hval
  have hb := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_apply d epsilon he t ht v v
  rw [hb.2]
  apply integral_mono_ae (hbase.sub hpen) hb.1
  exact Filter.Eventually.of_forall (fun x => hp d epsilon he v (x,t))

private theorem eulerAExtensionProduct_memLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    MemLp d.aExtension p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  let hQ : IsOpen d.Q := PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d
  let hcont : ContinuousOn d.aExtension (closure d.Q) :=
    d.aExtension_smooth.continuousOn.mono d.aNeighborhood_contains_closedCylinder
  have hsmQ : AEStronglyMeasurable d.aExtension (volume.restrict d.Q) :=
    (hcont.mono subset_closure).aestronglyMeasurable hQ.measurableSet
  have hsm : AEStronglyMeasurable d.aExtension (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure, PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d] using hsmQ
  obtain ⟨C, hC, hbound⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.continuous_norm_bound_of_cData_closure d
    (fun y => ‖d.aExtension y‖) hcont.norm
  refine MemLp.of_bound hsm C ?_
  have hself : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, y ∈ d.Q := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), y ∈ d.Q
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact self_mem_ae_restrict hQ.measurableSet
  filter_upwards [hself] with y hy
  have hle := hbound y (subset_closure hy)
  simpa only [Real.norm_eq_abs, abs_norm] using hle

private theorem eulerCoercivityProductIntegrable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (v : d.V) (cp Cp : ℝ) :
    Integrable (fun y : PParabolic.Space n × ℝ =>
      (cp * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v y.1‖ ^ p.val -
        Cp * (‖d.aExtension y‖ ^ p.val + (d.delta : ℝ) ^ p.val)) -
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y * |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1|) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  have hd : 2 < p.val → d.delta = 0 := by
    intro hp'
    have hr := d.delta_range
    rw [if_neg (not_le_of_gt hp')] at hr
    exact hr
  have hg : MemLp (fun y : PParabolic.Space n × ℝ => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v y.1)
      p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := (Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v)).comp_fst _
  have hb := (PParabolic.Existence.Internal.shiftedFlux_integrability d.dimension_pos p d.delta hd
    d.aExtension (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v y.1)
    (eulerAExtensionProduct_memLp d) hg cp Cp).2
  have hc : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d).mono_exponent le_top
  have hv : MemLp (fun y : PParabolic.Space n × ℝ => |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1|) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    simpa only [Real.norm_eq_abs] using
      ((Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v)).norm.comp_fst (PParabolic.FunctionSpaces.timeMeasure d.T))
  exact hb.sub (hc.integrable_mul hv)

private theorem eulerIntegrableEval {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (v : V) (f : ℝ → StrongDual ℝ V) (μ : Measure ℝ)
    (hf : Integrable f μ) : Integrable (fun t => f t v) μ :=
  (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hf

private theorem eulerCellCoercivityIntegral (p : PParabolic.Exponent) :
    ∃ cp Cp : ℝ, 0 < cp ∧ 0 < Cp ∧
      ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
        (v : d.V) (N : ℕ) (hN : 1 ≤ N) (k : Fin N),
        (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
          ∫ x, (cp * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x‖ ^ p.val -
            Cp * (‖d.aExtension (x,t)‖ ^ p.val + (d.delta : ℝ) ^ p.val)) -
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t) * |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D
          ∂PParabolic.FunctionSpaces.timeMeasure d.T) ≤
        ∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v t v
          ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  obtain ⟨cp, Cp, hcp, hCp, hsp⟩ := eulerSpatialCoercivity p
  refine ⟨cp, Cp, hcp, hCp, ?_⟩
  intro n d epsilon he v N hN k
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
  let _ : NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
  let _ : NormedAddCommGroup (StrongDual ℝ d.V) :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  let _ : NormedSpace ℝ (StrongDual ℝ d.V) :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
  have hprod := eulerCoercivityProductIntegrable d v cp Cp
  change Integrable _ ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)) at hprod
  have hleft := hprod.integral_prod_right
  have hright := eulerIntegrableEval v (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) _
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB_integrable d epsilon he v)
  apply integral_mono_ae (hleft.mono_measure Measure.restrict_le_self)
    (hright.mono_measure Measure.restrict_le_self)
  filter_upwards [ae_restrict_of_ae (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime_ae d),
    ae_restrict_of_ae (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_eq_operator_ae d epsilon he v)]
    with t ht hB
  exact (hsp d epsilon he v t ht).trans_eq (congrArg (fun f => f v) (hB ht))

private theorem eulerCellAverageApply {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (f : ℝ → StrongDual ℝ d.V) (hf : Integrable f (PParabolic.FunctionSpaces.timeMeasure d.T))
    (k : Fin N) (v : d.V) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN f k v =
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ *
        ∫ t, f t v ∂((PParabolic.FunctionSpaces.timeMeasure d.T).restrict
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k)) := by
  simp only [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau, smul_apply]
  rw [ContinuousLinearMap.integral_apply
    (hf.mono_measure Measure.restrict_le_self) v]
  simp only [smul_eq_mul]

private theorem eulerDCellPairing {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (k : Fin N) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k (u k.succ) =
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ *
        inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (u k.succ) -
           PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (u k.castSucc))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (u k.succ)) := by
  let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  have hpiv := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot_pairing d (j (u k.succ - u k.castSucc))
    (u k.succ)
  have hj : j (u k.succ - u k.castSucc) = j (u k.succ) - j (u k.castSucc) :=
    map_sub j _ _
  change ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d
      (j (u k.succ - u k.castSucc))) (u k.succ) = _
  calc
    _ = (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ •
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d (j (u k.succ - u k.castSucc)) (u k.succ) := by
      rfl
    _ = (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ •
        inner ℝ (j (u k.succ - u k.castSucc)) (j (u k.succ)) :=
      congrArg (fun z : ℝ => (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ • z) hpiv
    _ = (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ *
        inner ℝ (j (u k.succ - u k.castSucc)) (j (u k.succ)) := by
      rw [smul_eq_mul]
    _ = (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ *
        inner ℝ (j (u k.succ) - j (u k.castSucc)) (j (u k.succ)) :=
      congrArg (fun z : d.H =>
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ * inner ℝ z (j (u k.succ))) hj

private theorem abstractEulerCellPairing {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (tau : ℝ) (j : V →L[ℝ] H) (pivot : H →L[ℝ] StrongDual ℝ V)
    (hpivot : ∀ z v, pivot z v = inner ℝ z (j v))
    (x y : V) (Bavg Qavg : StrongDual ℝ V) (IB IQ : ℝ)
    (heq : tau⁻¹ • pivot (j (x - y)) + Bavg = Qavg)
    (hB : Bavg x = tau⁻¹ * IB) (hQ : Qavg x = tau⁻¹ * IQ)
    (htau : tau ≠ 0) :
    inner ℝ (j x - j y) (j x) + IB = IQ := by
  have htest := congrArg (fun F : StrongDual ℝ V => F x) heq
  simp only [add_apply] at htest
  have hd : (tau⁻¹ • pivot (j (x - y))) x =
      tau⁻¹ * inner ℝ (j (x - y)) (j x) := by
    calc
      _ = tau⁻¹ • pivot (j (x - y)) x := rfl
      _ = tau⁻¹ • inner ℝ (j (x - y)) (j x) :=
        congrArg (fun z : ℝ => tau⁻¹ • z) (hpivot _ _)
      _ = _ := by rw [smul_eq_mul]
  rw [hd, hB, hQ] at htest
  have hj : j (x - y) = j x - j y := map_sub j _ _
  rw [hj] at htest
  have hscaled := congrArg (fun z : ℝ => tau * z) htest
  field_simp [htau] at hscaled
  nlinarith only [hscaled]

private theorem abstractEulerCellEnergy {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (tau : ℝ) (j : V →L[ℝ] H) (pivot : H →L[ℝ] StrongDual ℝ V)
    (hpivot : ∀ z v, pivot z v = inner ℝ z (j v))
    (x y : V) (Bavg Qavg : StrongDual ℝ V) (IB IQ : ℝ)
    (heq : tau⁻¹ • pivot (j (x - y)) + Bavg = Qavg)
    (hB : Bavg x = tau⁻¹ * IB) (hQ : Qavg x = tau⁻¹ * IQ)
    (htau : tau ≠ 0) :
    (‖j x‖ ^ 2 - ‖j y‖ ^ 2 + ‖j x - j y‖ ^ 2) / 2 + IB = IQ := by
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerCellEnergyIdentity tau j pivot hpivot x y
    Bavg Qavg IB IQ heq hB hQ htau

private theorem eulerCellEquationPairing {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (k : Fin N)
    (Bavg Qavg : StrongDual ℝ d.V)
    (hstep : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + Bavg = Qavg)
    (hBavg : Bavg (u k.succ) = (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ *
      ∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (u k.succ) t (u k.succ)
          ∂PParabolic.FunctionSpaces.timeMeasure d.T)
    (hQavg : Qavg (u k.succ) = (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ *
      ∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d) t (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T) :
    inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u k.succ) -
         PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u k.castSucc))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u k.succ)) +
      ∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (u k.succ) t (u k.succ)
        ∂PParabolic.FunctionSpaces.timeMeasure d.T =
      ∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d) t
          (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  have hpiv := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot_pairing d
  have htau : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN ≠ 0 := by
    have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    dsimp [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau]
    exact ne_of_gt (div_pos d.T_pos hNp)
  have hstep' : (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (u k.succ - u k.castSucc)) + Bavg = Qavg := by
    simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell] using hstep
  have hpair := abstractEulerCellPairing
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d) hpiv (u k.succ) (u k.castSucc)
    Bavg Qavg
    (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (u k.succ) t (u k.succ)
        ∂PParabolic.FunctionSpaces.timeMeasure d.T)
    (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d) t (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T)
    hstep' hBavg hQavg htau
  exact hpair

private theorem eulerCellEquationPairingSource {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (k : Fin N)
    (hstep : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k) :
    (‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u k.succ)‖ ^ 2 -
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u k.castSucc)‖ ^ 2 +
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u k.succ) -
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (u k.castSucc)‖ ^ 2) / 2 +
      ∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (u k.succ) t (u k.succ)
          ∂PParabolic.FunctionSpaces.timeMeasure d.T =
      ∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d) t
          (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hqint : Integrable
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    have hm : MemLp
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) := Lp.memLp _
    exact hm.integrable p.dual.q_one_lt.le
  have hbint : Integrable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (u k.succ))
      (PParabolic.FunctionSpaces.timeMeasure d.T) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB_integrable d epsilon he (u k.succ)
  have hqavg := eulerCellAverageApply d N hN
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) hqint k (u k.succ)
  have hbavg := eulerCellAverageApply d N hN
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (u k.succ)) hbint k (u k.succ)
  have hpiv := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot_pairing d
  have htau : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN ≠ 0 := by
    have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    dsimp [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau]
    exact ne_of_gt (div_pos d.T_pos hNp)
  have hstep' : (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (u k.succ - u k.castSucc)) +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k := by
    simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell] using hstep
  have hBavg := (show PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k
      (u k.succ) = (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ *
        ∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (u k.succ) t (u k.succ)
            ∂PParabolic.FunctionSpaces.timeMeasure d.T from by
        simpa only [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage] using hbavg)
  have hQavg := (show PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k (u k.succ) = (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ *
        ∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
          PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d) t (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T from hqavg)
  exact abstractEulerCellEnergy (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d) hpiv (u k.succ) (u k.castSucc)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k)
    (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (u k.succ) t (u k.succ)
        ∂PParabolic.FunctionSpaces.timeMeasure d.T)
    (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d) t (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T)
    hstep' hBavg hQavg htau

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellEnergyIdentity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (k : Fin N)
    (hstep : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k) :
    ((‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u k.succ)‖ ^ 2 -
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u k.castSucc)‖ ^ 2 +
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u k.succ) -
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (u k.castSucc)‖ ^ 2) / 2) +
      ∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (u k.succ) t (u k.succ)
          ∂PParabolic.FunctionSpaces.timeMeasure d.T =
    ∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d) t
          (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T :=
  Wiener.Resolutivity.Obstacle.eulerCellEquationPairingSource d epsilon he N hN u k hstep

private theorem eulerCellEnergyIdentity_of_stagedCellOperator {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (hcell : ∃ u : Fin (N + 1) → d.V,
      u 0 = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerU0 d ∧
      ∀ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k) :
    ∃ u : Fin (N + 1) → d.V,
      u 0 = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerU0 d ∧
      ∀ k : Fin N,
        ((‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              (u k.succ)‖ ^ 2 -
            ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              (u k.castSucc)‖ ^ 2 +
            ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              (u k.succ) -
              PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
                (u k.castSucc)‖ ^ 2) / 2) +
          ∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (u k.succ) t (u k.succ)
              ∂PParabolic.FunctionSpaces.timeMeasure d.T =
          ∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d) t
              (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  obtain ⟨u, hu0, hsteps⟩ := hcell
  refine ⟨u, hu0, ?_⟩
  intro k
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellEnergyIdentity d epsilon he N hN u k (hsteps k)

private theorem eulerEnergyCombine (energy lower operator load : ℝ)
    (hbound : lower ≤ operator) (heq : energy + operator = load) :
    energy + lower ≤ load := by
  linarith only [hbound, heq]

private theorem eulerAEProductSections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) {P : PParabolic.Space n × ℝ → Prop}
    (hP : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, P y) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, P (x,t) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance
  exact Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.timeMeasure d.T)
      (ν := PParabolic.FunctionSpaces.spatialMeasure d.D)).quasiMeasurePreserving.ae hP)

private theorem eulerForcingSourcePairing {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (v : d.V) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d) t v =
      ∫ x, d.q (x,t) * PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
  have hq : (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (d.q : PParabolic.Space n × ℝ → ℝ) := by
    change (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d : PParabolic.Space n × ℝ → ℝ) =ᵐ[
      (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)] (d.q : PParabolic.Space n × ℝ → ℝ)
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct_ae d
  have hs := eulerAEProductSections d hq
  have hp := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection_source d
  change PParabolic.Existence.Internal.sourceA6ResidualPairing p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) at hp
  filter_upwards [hs, hp] with t hqtime hpair
  rw [hpair v]
  apply integral_congr_ae
  filter_upwards [hqtime, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_graph_value_eq_pValue p
    (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v] with x hqx hv
  rw [hqx, hv]

private theorem eulerGraphPoincare {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : d.V,
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ≤
        C * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ := by
  let _ : NeZero n := ⟨Nat.ne_of_gt d.dimension_pos⟩
  obtain ⟨C, hC, hP⟩ := PParabolic.FunctionSpaces.ZeroTraceClass.exists_value_poincare_constant p
    (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)
  refine ⟨C, hC, ?_⟩
  intro v
  change ‖v.val.fst.val.fst‖ ≤ C * ‖v.val.fst.val.snd‖
  exact hP v.val.fst

private theorem eulerPoincareYoung {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (cp : ℝ) (hcp : 0 < cp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : d.V) (B : ℝ), 0 ≤ B →
      B * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ≤
      cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val +
      ((p.val * (cp / 2)) ^ (-p.conjugate / p.val) / p.conjugate) *
        (C * B) ^ p.conjugate := by
  obtain ⟨C, hC, hP⟩ := eulerGraphPoincare d
  refine ⟨C, hC, ?_⟩
  intro v B hB
  have hpq : p.val.HolderConjugate p.conjugate := by
    exact Real.HolderConjugate.conjExponent p.one_lt
  have hbase := mul_le_mul_of_nonneg_left (hP v) hB
  have hy := PParabolic.Analysis.Internal.young_epsilon_reciprocal_power p.val p.conjugate (cp / 2)
    ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ (C * B) hpq (by linarith)
    (norm_nonneg _) (mul_nonneg hC hB)
  have he : B * (C * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖) =
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ * (C * B) := by ring
  rw [he] at hbase
  exact hbase.trans hy

private theorem eulerNormLpEqIntegralRpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {p : ℝ} (hp : 0 < p)
    (hf : AEStronglyMeasurable f μ) :
    (eLpNorm f (.ofReal p) μ).toReal = (∫ x, ‖f x‖ ^ p ∂μ) ^ (1 / p) := by
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal
    (by simp [hp.not_ge]) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le, one_div]

private theorem eulerLpHolder {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p : PParabolic.Exponent) (f : Lp ℝ p.dual.q μ) (g : Lp ℝ p.q μ) :
    (∫ x, |f x| * |g x| ∂μ) ≤ ‖f‖ * ‖g‖ := by
  have hpq : p.conjugate.HolderConjugate p.val := p.real_holder_conjugate.symm
  have hf : MemLp (fun x => f x) (ENNReal.ofReal p.conjugate) μ := by
    simpa only [PParabolic.Exponent.dual_q] using Lp.memLp f
  have hg : MemLp (fun x => g x) (ENNReal.ofReal p.val) μ := Lp.memLp g
  have h := integral_mul_norm_le_Lp_mul_Lq hpq hf hg
  rw [← eulerNormLpEqIntegralRpow hpq.pos hf.aestronglyMeasurable,
    ← eulerNormLpEqIntegralRpow hpq.symm.pos hg.aestronglyMeasurable] at h
  have hfn : (eLpNorm (fun x => f x) (ENNReal.ofReal p.conjugate) μ).toReal = ‖f‖ := by
    simpa only [PParabolic.Exponent.dual_q] using (Lp.norm_def f).symm
  have hgn : (eLpNorm (fun x => g x) (ENNReal.ofReal p.val) μ).toReal = ‖g‖ := by
    simpa only [PParabolic.Exponent.q] using (Lp.norm_def g).symm
  rw [hfn, hgn] at h
  simpa only [Real.norm_eq_abs] using h

private theorem eulerSpatialAbsorption {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (cp : ℝ) (hcp : 0 < cp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : d.V) (f : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)),
      (∫ x, |f x| * |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ≤
      cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val +
      ((p.val * (cp / 2)) ^ (-p.conjugate / p.val) / p.conjugate) *
        (C * ‖f‖) ^ p.conjugate := by
  obtain ⟨C, hC, hY⟩ := eulerPoincareYoung d cp hcp
  refine ⟨C, hC, ?_⟩
  intro v f
  exact (eulerLpHolder (PParabolic.FunctionSpaces.spatialMeasure d.D) p f
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v)).trans (hY v ‖f‖ (norm_nonneg _))

private theorem eulerLpHolderRaw {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p : PParabolic.Exponent) (f : α → ℝ) (hf : MemLp f p.dual.q μ) (g : Lp ℝ p.q μ) :
    (∫ x, |f x| * |g x| ∂μ) ≤ (eLpNorm f p.dual.q μ).toReal * ‖g‖ := by
  have h := eulerLpHolder μ p (hf.toLp f) g
  have he : (∫ x, |(hf.toLp f) x| * |g x| ∂μ) =
      ∫ x, |f x| * |g x| ∂μ := by
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  rw [he, Lp.norm_toLp] at h
  exact h

private theorem eulerLoadSections_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      MemLp (fun x => |d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t))
        p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  have hq : MemLp (fun y : PParabolic.Space n × ℝ => d.q y) p.dual.q
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct_memLp d).mono_exponent le_top
  have hqsec := PParabolic.Analysis.Internal.ae_memLp_sections p.dual hq
  filter_upwards [hqsec, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime_ae d] with t hqt ht
  have hc := ht.2.2.mono_exponent (p := p.dual.q) le_top
  change MemLp ((fun x : PParabolic.Space n => ‖d.q (x,t)‖) +
    (fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t))) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)
  exact hqt.norm.add hc

private theorem eulerLoadHolder {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (v : d.V) : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (∫ x, (|d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)) *
        |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ≤
      (eLpNorm (fun x => |d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t))
        p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal *
          ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ := by
  filter_upwards [eulerLoadSections_memLp d] with t ht
  have h := eulerLpHolderRaw (PParabolic.FunctionSpaces.spatialMeasure d.D) p
    (fun x => |d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)) ht
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v)
  have heq : (∫ x, |(|d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t))| *
        |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D) =
      ∫ x, (|d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)) *
        |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
    apply integral_congr_ae
    filter_upwards [] with x
    rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (le_max_right _ _))]
  rw [heq] at h
  exact h

private theorem eulerLoadAbsorption {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (cp : ℝ) (hcp : 0 < cp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : d.V, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (∫ x, (|d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)) *
        |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ≤
      cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val +
      ((p.val * (cp / 2)) ^ (-p.conjugate / p.val) / p.conjugate) *
        (C * (eLpNorm (fun x => |d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t))
          p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal) ^ p.conjugate := by
  obtain ⟨C, hC, hy⟩ := eulerPoincareYoung d cp hcp
  refine ⟨C, hC, ?_⟩
  intro v
  filter_upwards [eulerLoadHolder d v] with t h
  exact h.trans (hy v _ ENNReal.toReal_nonneg)

private theorem eulerLoadProductBound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      |d.q y| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y ≤ M := by
  obtain ⟨H, hH, hr⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction_ae_bound d
  refine ⟨‖d.q‖ + H, add_nonneg (norm_nonneg _) hH, ?_⟩
  have hq : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖d.q y‖ ≤ ‖d.q‖ := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), ‖d.q y‖ ≤ ‖d.q‖
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_q_ae_bound d
  have hr' : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y‖ ≤ H := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)),
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y‖ ≤ H
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact hr
  filter_upwards [hq, hr'] with y hqy hry
  have hres : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y ≤ H := (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs] using hry)
  have hcoeff : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y ≤ H := by
    change max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 ≤ H
    exact max_le hres hH
  have hqabs : |d.q y| ≤ ‖d.q‖ := by simpa only [Real.norm_eq_abs] using hqy
  exact add_le_add hqabs hcoeff

private theorem eulerLoadSectionNormBound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (eLpNorm (fun x => |d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t))
        p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ≤ K := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  obtain ⟨M, hM, hbound⟩ := eulerLoadProductBound d
  let K := (eLpNorm (fun _ : PParabolic.Space n => M) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal
  refine ⟨K, ENNReal.toReal_nonneg, ?_⟩
  have hsections := eulerAEProductSections d hbound
  filter_upwards [hsections, eulerLoadSections_memLp d] with t ht hm
  have hmono : eLpNorm (fun x => |d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t))
      p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D) ≤
      eLpNorm (fun _ : PParabolic.Space n => M) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
    apply eLpNorm_mono_ae_real hm.aestronglyMeasurable
    filter_upwards [ht] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg _) (le_max_right _ _))]
    exact hx
  exact ENNReal.toReal_mono (memLp_const M).eLpNorm_ne_top hmono

private theorem eulerLoadAbsorptionUniform {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (cp : ℝ) (hcp : 0 < cp) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : d.V, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (∫ x, (|d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)) *
        |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ≤
      cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val + K := by
  obtain ⟨C, hC, hY⟩ := eulerLoadAbsorption d cp hcp
  obtain ⟨M, hM, hMbound⟩ := eulerLoadSectionNormBound d
  let A : ℝ := (p.val * (cp / 2)) ^ (-p.conjugate / p.val) / p.conjugate
  have hA : 0 ≤ A := div_nonneg (Real.rpow_nonneg (mul_nonneg p.pos.le (by linarith)) _)
    (le_of_lt (lt_trans zero_lt_one p.one_lt_conjugate))
  refine ⟨A * (C * M) ^ p.conjugate,
    mul_nonneg hA (Real.rpow_nonneg (mul_nonneg hC hM) _), ?_⟩
  intro v
  filter_upwards [hY v, hMbound] with t hy hm
  have hpow : (C * (eLpNorm (fun x => |d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t))
      p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal) ^ p.conjugate ≤ (C * M) ^ p.conjugate :=
    Real.rpow_le_rpow (mul_nonneg hC ENNReal.toReal_nonneg)
      (mul_le_mul_of_nonneg_left hm hC) (le_of_lt (lt_trans zero_lt_one p.one_lt_conjugate))
  exact hy.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow hA))

private theorem eulerLoadTimesIntegrable {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (v : d.V) :
    Integrable (fun t => ∫ x, (|d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)) *
      |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
      ∂PParabolic.FunctionSpaces.spatialMeasure d.D) (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  have hq : MemLp (fun y : PParabolic.Space n × ℝ => d.q y) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct_memLp d).mono_exponent le_top
  have hc : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d).mono_exponent le_top
  have hf : MemLp (fun y : PParabolic.Space n × ℝ => |d.q y| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y)
      p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change MemLp ((fun y : PParabolic.Space n × ℝ => ‖d.q y‖) + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)
      p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    exact hq.norm.add hc
  have hv : MemLp (fun y : PParabolic.Space n × ℝ => |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1|) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    simpa only [Real.norm_eq_abs] using
      ((Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v)).norm.comp_fst (PParabolic.FunctionSpaces.timeMeasure d.T))
  have hprod := hf.integrable_mul hv
  change Integrable _ ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)) at hprod
  exact hprod.integral_prod_right

private theorem eulerLoadAbsorptionCell {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (cp : ℝ) (hcp : 0 < cp) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (v : d.V) (N : ℕ) (hN : 1 ≤ N) (k : Fin N),
      (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        ∫ x, (|d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)) *
          |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D
        ∂PParabolic.FunctionSpaces.timeMeasure d.T) ≤
      ∫ _t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val + K ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  obtain ⟨K, hK, hY⟩ := eulerLoadAbsorptionUniform d cp hcp
  refine ⟨K, hK, ?_⟩
  intro v N hN k
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hL := (eulerLoadTimesIntegrable d v).mono_measure
    (Measure.restrict_le_self (s := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k))
  have hR : Integrable (fun _t : ℝ => cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val + K)
      ((PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k)) := integrable_const _
  exact integral_mono_ae hL hR (ae_restrict_of_ae (hY v))

/-- A load constant chosen from domain and coefficient controls before the data. -/
private theorem eulerUniformLoadCell {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (center : PParabolic.Space n) (radius cp QH : ℝ) (hcp : 0 < cp) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (d : PParabolic.ShiftedObstacleData n p), d.center = center → d.radius = radius →
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, |d.q y| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y ≤ QH) →
      ∀ (v : d.V) (N : ℕ) (hN : 1 ≤ N) (k : Fin N),
        (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
          ∫ x, (|d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)) *
            |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D
          ∂PParabolic.FunctionSpaces.timeMeasure d.T) ≤
        ∫ _t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
          cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val + K ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  obtain ⟨C, hC, hP⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformGraphPoincare hn p center radius
  let M := (eLpNorm (fun _ : PParabolic.Space n => QH) p.dual.q
    (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain center radius))).toReal
  let Y := (p.val * (cp / 2)) ^ (-p.conjugate / p.val) / p.conjugate
  have hY : 0 ≤ Y := div_nonneg (Real.rpow_nonneg (mul_nonneg p.pos.le (by linarith)) _)
    (le_of_lt (lt_trans zero_lt_one p.one_lt_conjugate))
  refine ⟨Y * (C * M) ^ p.conjugate,
    mul_nonneg hY (Real.rpow_nonneg (mul_nonneg hC ENNReal.toReal_nonneg) _), ?_⟩
  intro d hc hr hprod v N hN k
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hmu : PParabolic.FunctionSpaces.spatialMeasure d.D = PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain center radius) := by
    change PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius) = _
    rw [hc, hr]
  have hsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (eLpNorm (fun x => |d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t))
        p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ≤ M := by
    filter_upwards [eulerAEProductSections d hprod, eulerLoadSections_memLp d] with t ht hm
    have hmono : eLpNorm (fun x => |d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t))
        p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D) ≤
        eLpNorm (fun _ : PParabolic.Space n => QH) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
      apply eLpNorm_mono_ae_real hm.aestronglyMeasurable
      filter_upwards [ht] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg _) (le_max_right _ _))]
      exact hx
    have h := ENNReal.toReal_mono (memLp_const QH).eLpNorm_ne_top hmono
    simpa only [M, hmu] using h
  have hpoint : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (∫ x, (|d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)) *
        |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
        ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ≤
      cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val + Y * (C * M) ^ p.conjugate := by
    filter_upwards [eulerLoadHolder d v, hsec] with t hh hm
    let L := (eLpNorm (fun x => |d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t))
      p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal
    have hL : 0 ≤ L := ENNReal.toReal_nonneg
    have hpq : p.val.HolderConjugate p.conjugate := Real.HolderConjugate.conjExponent p.one_lt
    have hbase := mul_le_mul_of_nonneg_left (hP d hc hr v) hL
    have hy := PParabolic.Analysis.Internal.young_epsilon_reciprocal_power p.val p.conjugate (cp / 2)
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ (C * L) hpq (by linarith)
      (norm_nonneg _) (mul_nonneg hC hL)
    have he : L * (C * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖) =
        ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ * (C * L) := by ring
    rw [he] at hbase
    have hpow : (C * L) ^ p.conjugate ≤ (C * M) ^ p.conjugate :=
      Real.rpow_le_rpow (mul_nonneg hC hL) (mul_le_mul_of_nonneg_left hm hC)
        (le_of_lt (lt_trans zero_lt_one p.one_lt_conjugate))
    exact hh.trans (hbase.trans (hy.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow hY))))
  have hL := (eulerLoadTimesIntegrable d v).mono_measure
    (Measure.restrict_le_self (s := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k))
  have hR : Integrable (fun _t : ℝ => cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val +
      Y * (C * M) ^ p.conjugate)
      ((PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k)) := integrable_const _
  exact integral_mono_ae hL hR (ae_restrict_of_ae hpoint)

private theorem eulerForcingBound_ae {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (v : d.V) : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d) t v ≤
      ∫ x, (|d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)) *
        |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  have hq : MemLp (fun y : PParabolic.Space n × ℝ => d.q y) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct_memLp d).mono_exponent le_top
  have hqsec := PParabolic.Analysis.Internal.ae_memLp_sections p.dual hq
  have hv := Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v)
  filter_upwards [eulerForcingSourcePairing d v, hqsec, eulerLoadSections_memLp d]
    with t hpair hqt hload
  rw [hpair]
  have hleft := hqt.integrable_mul hv
  have hright := hload.integrable_mul hv.norm
  apply integral_mono_ae hleft hright
  filter_upwards [] with x
  calc
    d.q (x,t) * PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x ≤
      |d.q (x,t)| * |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| := by
          simpa only [abs_mul] using le_abs_self (d.q (x,t) *
            PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (le_max_right _ _)) (abs_nonneg _)

private theorem eulerForcingBound_cell {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (v : d.V) (N : ℕ) (hN : 1 ≤ N) (k : Fin N) :
    (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d) t v ∂PParabolic.FunctionSpaces.timeMeasure d.T) ≤
    ∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
      ∫ x, (|d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)) *
        |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D
      ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let F := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)
  have hF : Integrable F (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    have hm : MemLp F p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) := Lp.memLp _
    exact hm.integrable p.dual.q_one_lt.le
  have hleft := (eulerIntegrableEval v F _ hF).mono_measure
    (Measure.restrict_le_self (s := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k))
  have hright := (eulerLoadTimesIntegrable d v).mono_measure
    (Measure.restrict_le_self (s := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k))
  exact integral_mono_ae hleft hright (ae_restrict_of_ae (eulerForcingBound_ae d v))

private theorem eulerCellEnergyAndLoad {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (k : Fin N)
    (hstep : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k) :
    ((‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u k.succ)‖ ^ 2 -
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u k.castSucc)‖ ^ 2 +
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u k.succ) - PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.castSucc)‖ ^ 2) / 2) +
      (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (u k.succ) t (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T) ≤
      ∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        ∫ x, (|d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)) *
          |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ) x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D
        ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  have heq := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellEnergyIdentity d epsilon he N hN u k hstep
  have hbound := eulerForcingBound_cell d (u k.succ) N hN k
  exact heq.le.trans hbound

private def eulerCellDefect {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (cp Cp : ℝ) (v : d.V) (N : ℕ) (hN : 1 ≤ N) (k : Fin N) : ℝ :=
  ∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
    ∫ x, (cp * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x‖ ^ p.val -
      Cp * (‖d.aExtension (x,t)‖ ^ p.val + (d.delta : ℝ) ^ p.val)) -
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t) * |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D
    ∂PParabolic.FunctionSpaces.timeMeasure d.T

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellKnotEnergy {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (u : Fin (N+1) → d.V) (k : Fin N) : ℝ :=
  (‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (u k.succ)‖^2 -
    ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (u k.castSucc)‖^2 +
    ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (u k.succ) - PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.castSucc)‖^2) / 2

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellPhysicalLoad {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (v : d.V) (N : ℕ) (hN : 1 ≤ N) (k : Fin N) : ℝ :=
  ∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
    ∫ x, (|d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)) *
      |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D
    ∂PParabolic.FunctionSpaces.timeMeasure d.T

private theorem eulerCellEnergyDefect {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) (k : Fin N) (cp Cp : ℝ)
    (hstep : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k)
    (hlo : eulerCellDefect d cp Cp (u k.succ) N hN k ≤
      ∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (u k.succ) t (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellKnotEnergy d N u k + eulerCellDefect d cp Cp (u k.succ) N hN k ≤
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellPhysicalLoad d (u k.succ) N hN k := by
  have hhi := eulerCellEnergyAndLoad d epsilon he N hN u k hstep
  exact (add_le_add le_rfl hlo).trans hhi

private theorem eulerForcingAbsBound_ae {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (v : d.V) : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d) t v ≤
      ∫ x, |d.q (x,t)| *
        |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  have hq : MemLp (fun y : PParabolic.Space n × ℝ => d.q y) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct_memLp d).mono_exponent le_top
  have hqsec := PParabolic.Analysis.Internal.ae_memLp_sections p.dual hq
  have hv := Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v)
  filter_upwards [eulerForcingSourcePairing d v, hqsec]
    with t hpair hqt
  rw [hpair]
  have hleft := hqt.integrable_mul hv
  have hright := hqt.norm.integrable_mul hv.norm
  apply integral_mono_ae hleft hright
  filter_upwards [] with x
  calc
    d.q (x,t) * PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x ≤
      |d.q (x,t)| * |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| := by
          simpa only [abs_mul] using le_abs_self (d.q (x,t) *
            PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x)


private theorem eulerAbsForcingTimesIntegrable {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (v : d.V) :
    Integrable (fun t => ∫ x, |d.q (x,t)| *
      |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
      ∂PParabolic.FunctionSpaces.spatialMeasure d.D) (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  have hq : MemLp (fun y : PParabolic.Space n × ℝ => d.q y) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct_memLp d).mono_exponent le_top
  have hv : MemLp (fun y : PParabolic.Space n × ℝ => |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1|) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    simpa only [Real.norm_eq_abs] using
      ((Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v)).norm.comp_fst (PParabolic.FunctionSpaces.timeMeasure d.T))
  have hprod := hq.norm.integrable_mul hv
  change Integrable _ ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)) at hprod
  simpa only [Pi.mul_apply, Real.norm_eq_abs] using hprod.integral_prod_right

private theorem eulerForcingAbsBound_cell {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (v : d.V) (N : ℕ) (hN : 1 ≤ N) (k : Fin N) :
    (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d) t v ∂PParabolic.FunctionSpaces.timeMeasure d.T) ≤
    ∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
      ∫ x, |d.q (x,t)| * |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D
      ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let F := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)
  have hF : Integrable F (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    have hm : MemLp F p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) := Lp.memLp _
    exact hm.integrable p.dual.q_one_lt.le
  have hleft := (eulerIntegrableEval v F _ hF).mono_measure
    (Measure.restrict_le_self (s := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k))
  have hright := (eulerAbsForcingTimesIntegrable d v).mono_measure
    (Measure.restrict_le_self (s := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k))
  exact integral_mono_ae hleft hright (ae_restrict_of_ae (eulerForcingAbsBound_ae d v))

private theorem eulerCellEnergyDefectSharp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) (k : Fin N) (cp Cp : ℝ)
    (hstep : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k)
    (hlo : eulerCellDefect d cp Cp (u k.succ) N hN k ≤
      ∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (u k.succ) t (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellKnotEnergy d N u k + eulerCellDefect d cp Cp (u k.succ) N hN k ≤
      ∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        ∫ x, |d.q (x,t)| * |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ) x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D
        ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  have heq := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellEnergyIdentity d epsilon he N hN u k hstep
  have hq := eulerForcingAbsBound_cell d (u k.succ) N hN k
  exact ((add_le_add le_rfl hlo).trans_eq heq).trans hq

private theorem eulerIntegralSplit {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f g h : α × β → ℝ) (hf : Integrable f (μ.prod ν))
    (hg : Integrable g (μ.prod ν)) (hh : Integrable h (μ.prod ν)) :
    (∫ t, ∫ x, (f (x,t) - g (x,t)) - h (x,t) ∂μ ∂ν) =
      (∫ t, ∫ x, f (x,t) ∂μ ∂ν) -
      (∫ t, ∫ x, g (x,t) ∂μ ∂ν) -
      (∫ t, ∫ x, h (x,t) ∂μ ∂ν) := by
  calc
    _ = ∫ y, (f y - g y) - h y ∂μ.prod ν :=
      (integral_prod_symm _ ((hf.sub hg).sub hh)).symm
    _ = (∫ y, f y ∂μ.prod ν) - (∫ y, g y ∂μ.prod ν) -
        (∫ y, h y ∂μ.prod ν) := by
      have h1 := integral_sub (hf.sub hg) hh
      have h2 := integral_sub hf hg
      simpa only [Pi.sub_apply, h2] using h1
    _ = _ := by rw [integral_prod_symm _ hf, integral_prod_symm _ hg, integral_prod_symm _ hh]

private theorem eulerCellDefect_split {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (cp Cp : ℝ) (v : d.V) (N : ℕ) (hN : 1 ≤ N) (k : Fin N) :
    eulerCellDefect d cp Cp v N hN k =
      (∫ _t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        ∫ x, cp * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure d.D
        ∂PParabolic.FunctionSpaces.timeMeasure d.T) -
      (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        ∫ x, Cp * (‖d.aExtension (x,t)‖ ^ p.val + (d.delta : ℝ) ^ p.val)
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) -
      (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        ∫ x, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t) * |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D
        ∂PParabolic.FunctionSpaces.timeMeasure d.T) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := (PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k)
  have hgrad : MemLp (fun y : PParabolic.Space n × ℝ => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v y.1)
      p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := (Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v)).comp_fst _
  have hG : Integrable (fun y : PParabolic.Space n × ℝ => cp * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v y.1‖ ^ p.val)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    have h := hgrad.integrable_norm_rpow (PParabolic.Exponent.q_ne_zero p) p.q_lt_top.ne
    simpa only [PParabolic.Exponent.q_toReal] using h.const_mul cp
  have hA : Integrable (fun y : PParabolic.Space n × ℝ => Cp * (‖d.aExtension y‖ ^ p.val +
      (d.delta : ℝ) ^ p.val)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    have h := (eulerAExtensionProduct_memLp d).integrable_norm_rpow
      (PParabolic.Exponent.q_ne_zero p) p.q_lt_top.ne
    have ha : Integrable (fun y => ‖d.aExtension y‖ ^ p.val) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
      simpa only [PParabolic.Exponent.q_toReal] using h
    exact (ha.add (integrable_const _)).const_mul Cp
  have hc : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d).mono_exponent le_top
  have hv : MemLp (fun y : PParabolic.Space n × ℝ => |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1|) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    simpa only [Real.norm_eq_abs] using
      ((Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v)).norm.comp_fst (PParabolic.FunctionSpaces.timeMeasure d.T))
  have hH := hc.integrable_mul hv
  have hle : μ.prod ν ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    change (PParabolic.FunctionSpaces.spatialMeasure d.D).prod ((PParabolic.FunctionSpaces.timeMeasure d.T).restrict _) ≤
      (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have h := eulerIntegralSplit μ ν
    (fun y => cp * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v y.1‖ ^ p.val)
    (fun y => Cp * (‖d.aExtension y‖ ^ p.val + (d.delta : ℝ) ^ p.val))
    (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y * |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1|)
    (hG.mono_measure hle) (hA.mono_measure hle) (hH.mono_measure hle)
  exact h

private theorem eulerGradientSpatialIntegral {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (cp : ℝ) (v : d.V) :
    (∫ x, cp * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure d.D) =
      cp * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val := by
  rw [integral_const_mul]
  have h := PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_lp (q := p.q) p.q_lt_top.ne
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v)
  simpa only [PParabolic.Exponent.q_toReal] using congrArg (fun r : ℝ => cp * r) h

private theorem eulerGradientCellIntegral {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (cp : ℝ) (v : d.V) (N : ℕ) (hN : 1 ≤ N) (k : Fin N) :
    (∫ _t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
      ∫ x, cp * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure d.D
      ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
    ∫ _t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
      cp * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  rw [eulerGradientSpatialIntegral]

private theorem eulerCell_restrict_volume {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (k : Fin N) :
    (PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k) =
      volume.restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k) := by
  have hn : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have htau : 0 < PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN := div_pos d.T_pos hn
  have hmul : (N : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN = d.T := by
    dsimp [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau]
    field_simp
  have hnum : ((k.val + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast k.isLt
  have hup : ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN ≤ d.T := by
    rw [← hmul]
    exact mul_le_mul_of_nonneg_right hnum htau.le
  have hsub : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k ⊆ Set.Ioc (0 : ℝ) d.T := by
    intro t ht
    change (k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN < t ∧
      t ≤ ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN at ht
    exact ⟨lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) htau.le) ht.1,
      ht.2.trans hup⟩
  have hm : MeasurableSet (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k) := by
    unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell
    exact measurableSet_Ioc
  rw [PParabolic.FunctionSpaces.timeMeasure, restrict_Ioo_eq_restrict_Ioc,
    Measure.restrict_restrict hm, Set.inter_eq_self_of_subset_left hsub]

private theorem eulerCellIntegral_const {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (k : Fin N) (c : ℝ) :
    (∫ _t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k, c ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * c := by
  have hn : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have htau : 0 < PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN := div_pos d.T_pos hn
  have hsub : (((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN -
      (k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN := by
    push_cast
    ring
  rw [eulerCell_restrict_volume, integral_const]
  simp only [Measure.real, Measure.restrict_apply_univ, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell, Real.volume_Ioc,
    hsub, ENNReal.toReal_ofReal htau.le, smul_eq_mul]

private theorem eulerGradientCellIntegralExact {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (cp : ℝ) (v : d.V) (N : ℕ) (hN : 1 ≤ N) (k : Fin N) :
    (∫ _t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
      ∫ x, cp * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure d.D
      ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * (cp * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val) := by
  rw [eulerGradientCellIntegral, eulerCellIntegral_const]

private theorem eulerIntegralAdd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f g : α × β → ℝ) (hf : Integrable f (μ.prod ν))
    (hg : Integrable g (μ.prod ν)) :
    (∫ t, ∫ x, f (x,t) + g (x,t) ∂μ ∂ν) =
      (∫ t, ∫ x, f (x,t) ∂μ ∂ν) + (∫ t, ∫ x, g (x,t) ∂μ ∂ν) := by
  calc
    _ = ∫ y, f y + g y ∂μ.prod ν := (integral_prod_symm _ (hf.add hg)).symm
    _ = (∫ y, f y ∂μ.prod ν) + (∫ y, g y ∂μ.prod ν) := by
      simpa only [Pi.add_apply] using integral_add hf hg
    _ = _ := by rw [integral_prod_symm _ hf, integral_prod_symm _ hg]

private theorem eulerCellPhysicalLoad_split {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (v : d.V) (N : ℕ) (hN : 1 ≤ N) (k : Fin N) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellPhysicalLoad d v N hN k =
      (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        ∫ x, |d.q (x,t)| * |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D
        ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        ∫ x, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t) * |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D
        ∂PParabolic.FunctionSpaces.timeMeasure d.T) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := (PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k)
  have hq : MemLp (fun y : PParabolic.Space n × ℝ => d.q y) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct_memLp d).mono_exponent le_top
  have hc : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d).mono_exponent le_top
  have hv : MemLp (fun y : PParabolic.Space n × ℝ => |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1|) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    simpa only [Real.norm_eq_abs] using
      ((Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v)).norm.comp_fst (PParabolic.FunctionSpaces.timeMeasure d.T))
  have hQ := hq.norm.integrable_mul hv
  change Integrable (fun y : PParabolic.Space n × ℝ => ‖d.q y‖ *
    |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1|)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) at hQ
  have hH := hc.integrable_mul hv
  change Integrable (fun y : PParabolic.Space n × ℝ => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y *
    |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1|)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) at hH
  have hle : μ.prod ν ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    change (PParabolic.FunctionSpaces.spatialMeasure d.D).prod ((PParabolic.FunctionSpaces.timeMeasure d.T).restrict _) ≤
      (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have h := eulerIntegralAdd μ ν
    (fun y => |d.q y| * |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1|)
    (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y * |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v y.1|)
    (by simpa only [Real.norm_eq_abs] using hQ.mono_measure hle)
    (hH.mono_measure hle)
  calc
    _ = ∫ t, ∫ x,
      |d.q (x,t)| * |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t) * |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards [] with t
      apply integral_congr_ae
      filter_upwards [] with x
      ring
    _ = _ := h

private theorem eulerRearrangeDefect (E G A H Q : ℝ)
    (h : E + (G - A - H) ≤ Q) : E + G ≤ A + (Q + H) := by
  linarith only [h]

private theorem eulerDisplayedCellEstimate {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) (k : Fin N) (cp Cp : ℝ)
    (hstep : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k)
    (hlo : eulerCellDefect d cp Cp (u k.succ) N hN k ≤
      ∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (u k.succ) t (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellKnotEnergy d N u k +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * (cp * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ)‖ ^ p.val) ≤
      (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        ∫ x, Cp * (‖d.aExtension (x,t)‖ ^ p.val + (d.delta : ℝ) ^ p.val)
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellPhysicalLoad d (u k.succ) N hN k := by
  have h := eulerCellEnergyDefectSharp d epsilon he N hN u k cp Cp hstep hlo
  rw [eulerCellDefect_split, eulerGradientCellIntegralExact] at h
  rw [eulerCellPhysicalLoad_split]
  exact eulerRearrangeDefect _ _ _ _ _ h

private theorem eulerAbsorbScalars (E τ cp G A L K : ℝ)
    (h : E + τ * (cp * G) ≤ A + L)
    (hL : L ≤ τ * (cp / 2 * G + K)) :
    E + τ * (cp / 2 * G) ≤ A + τ * K := by
  nlinarith only [h, hL]

private theorem eulerAbsorbedCellEstimate {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (cp Cp K : ℝ) (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) (k : Fin N)
    (hstep : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k)
    (hlo : eulerCellDefect d cp Cp (u k.succ) N hN k ≤
      ∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (u k.succ) t (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T)
    (hload : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellPhysicalLoad d (u k.succ) N hN k ≤
      ∫ _t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ)‖ ^ p.val + K ∂PParabolic.FunctionSpaces.timeMeasure d.T) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellKnotEnergy d N u k +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * (cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ)‖ ^ p.val) ≤
      (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        ∫ x, Cp * (‖d.aExtension (x,t)‖ ^ p.val + (d.delta : ℝ) ^ p.val)
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * K := by
  have hd := eulerDisplayedCellEstimate d epsilon he N hN u k cp Cp hstep hlo
  rw [eulerCellIntegral_const] at hload
  exact eulerAbsorbScalars _ _ _ _ _ _ _ hd hload

private theorem eulerPrefixRearrange (a b j v l : ℝ)
    (h : (a-b+j)/2 + v ≤ l) : a/2 + j/2 + v ≤ b/2 + l := by
  linarith only [h]

private theorem eulerAbsorbedFinitePrefixes {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (cp Cp K : ℝ) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V)
    (hbudget : ∀ k : Fin N,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellKnotEnergy d N u k +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * (cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ)‖ ^ p.val) ≤
      (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        ∫ x, Cp * (‖d.aExtension (x,t)‖ ^ p.val + (d.delta : ℝ) ^ p.val)
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * K) :
    ∀ j : Fin (N+1),
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u j)‖^2 / 2 +
      (∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j,
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ) -
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (u k.castSucc)‖^2 / 2) +
      (∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * (cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ)‖ ^ p.val)) ≤
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u 0)‖^2 / 2 +
      ∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j,
        ((∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
          ∫ x, Cp * (‖d.aExtension (x,t)‖ ^ p.val + (d.delta : ℝ) ^ p.val)
            ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * K) := by
  apply PParabolic.Existence.Internal.Replacement.finite_energy_prefix
  intro k
  exact eulerPrefixRearrange _ _ _ _ _ (hbudget k)

private theorem eulerBackgroundProductBound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Cp : ℝ) (hCp : 0 ≤ Cp) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      Cp * (‖d.aExtension y‖ ^ p.val + (d.delta : ℝ) ^ p.val) ≤ M := by
  have hcont : ContinuousOn d.aExtension (closure d.Q) :=
    d.aExtension_smooth.continuousOn.mono d.aNeighborhood_contains_closedCylinder
  obtain ⟨C, hC, hbound⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.continuous_norm_bound_of_cData_closure d
    (fun y => ‖d.aExtension y‖) hcont.norm
  refine ⟨Cp * (C ^ p.val + (d.delta : ℝ) ^ p.val),
    mul_nonneg hCp (add_nonneg (Real.rpow_nonneg hC _)
      (Real.rpow_nonneg d.delta.coe_nonneg _)), ?_⟩
  have hself : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, y ∈ d.Q := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), y ∈ d.Q
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact self_mem_ae_restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d).measurableSet
  filter_upwards [hself] with y hy
  have ha : ‖d.aExtension y‖ ≤ C := by
    simpa only [Real.norm_eq_abs, abs_norm] using hbound y (subset_closure hy)
  exact mul_le_mul_of_nonneg_left
    (add_le_add (Real.rpow_le_rpow (norm_nonneg _) ha p.pos.le) le_rfl) hCp

private theorem eulerBackgroundProductIntegrable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Cp : ℝ) :
    Integrable (fun y : PParabolic.Space n × ℝ => Cp *
      (‖d.aExtension y‖ ^ p.val + (d.delta : ℝ) ^ p.val)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  have h := (eulerAExtensionProduct_memLp d).integrable_norm_rpow
    (PParabolic.Exponent.q_ne_zero p) p.q_lt_top.ne
  have ha : Integrable (fun y => ‖d.aExtension y‖ ^ p.val) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    simpa only [PParabolic.Exponent.q_toReal] using h
  exact (ha.add (integrable_const _)).const_mul Cp

private theorem eulerBackgroundCellBound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Cp : ℝ) (hCp : 0 ≤ Cp) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ) (hN : 1 ≤ N) (k : Fin N),
      (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        ∫ x, Cp * (‖d.aExtension (x,t)‖ ^ p.val + (d.delta : ℝ) ^ p.val)
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) ≤
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * B := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  obtain ⟨M, hM, hb⟩ := eulerBackgroundProductBound d Cp hCp
  refine ⟨(PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ * M,
    mul_nonneg ENNReal.toReal_nonneg hM, ?_⟩
  intro N hN k
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := (PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k)
  have hle : μ.prod ν ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    change (PParabolic.FunctionSpaces.spatialMeasure d.D).prod ((PParabolic.FunctionSpaces.timeMeasure d.T).restrict _) ≤
      (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have hf := (eulerBackgroundProductIntegrable d Cp).mono_measure hle
  have hc : Integrable (fun _ : PParabolic.Space n × ℝ => M) (μ.prod ν) := integrable_const _
  have hm := integral_mono_ae hf hc (Filter.Eventually.filter_mono (ae_mono hle) hb)
  rw [integral_prod_symm _ hf, integral_prod_symm _ hc] at hm
  have hconst : (∫ _t : ℝ, ∫ _x : PParabolic.Space n, M ∂μ ∂ν) =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * (μ.real Set.univ * M) := by
    simp only [integral_const, smul_eq_mul]
    have h := eulerCellIntegral_const d N hN k (μ.real Set.univ * M)
    simpa only [integral_const, smul_eq_mul] using h
  rw [hconst] at hm
  exact hm

/-- A background cell bound whose constant is fixed by the domain and data controls. -/
private theorem eulerUniformBackgroundCell {n : ℕ} (p : PParabolic.Exponent)
    (center : PParabolic.Space n) (radius A Delta Cp : ℝ) (hA : 0 ≤ A)
    (hDelta : 0 ≤ Delta) (hCp : 0 ≤ Cp) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (d : PParabolic.ShiftedObstacleData n p),
      d.center = center → d.radius = radius → (d.delta : ℝ) ≤ Delta →
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖d.aExtension y‖ ≤ A) →
      ∀ (N : ℕ) (hN : 1 ≤ N) (k : Fin N),
        (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
          ∫ x, Cp * (‖d.aExtension (x,t)‖ ^ p.val + (d.delta : ℝ) ^ p.val)
            ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) ≤
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * B := by
  let M := Cp * (A ^ p.val + Delta ^ p.val)
  have hM : 0 ≤ M := mul_nonneg hCp (add_nonneg (Real.rpow_nonneg hA _)
    (Real.rpow_nonneg hDelta _))
  refine ⟨(PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain center radius)).real Set.univ * M,
    mul_nonneg ENNReal.toReal_nonneg hM, ?_⟩
  intro d hc hr hdel ha N hN k
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hb : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      Cp * (‖d.aExtension y‖ ^ p.val + (d.delta : ℝ) ^ p.val) ≤ M := by
    filter_upwards [ha] with y hy
    exact mul_le_mul_of_nonneg_left
      (add_le_add (Real.rpow_le_rpow (norm_nonneg _) hy p.pos.le)
        (Real.rpow_le_rpow d.delta.coe_nonneg hdel p.pos.le)) hCp
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := (PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k)
  have hle : μ.prod ν ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    change (PParabolic.FunctionSpaces.spatialMeasure d.D).prod ((PParabolic.FunctionSpaces.timeMeasure d.T).restrict _) ≤
      (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have hf := (eulerBackgroundProductIntegrable d Cp).mono_measure hle
  have hconst : Integrable (fun _ : PParabolic.Space n × ℝ => M) (μ.prod ν) := integrable_const _
  have hm := integral_mono_ae hf hconst (Filter.Eventually.filter_mono (ae_mono hle) hb)
  rw [integral_prod_symm _ hf, integral_prod_symm _ hconst] at hm
  have hcell : (∫ _t : ℝ, ∫ _x : PParabolic.Space n, M ∂μ ∂ν) =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * (μ.real Set.univ * M) := by
    simp only [integral_const, smul_eq_mul]
    have h := eulerCellIntegral_const d N hN k (μ.real Set.univ * M)
    simpa only [integral_const, smul_eq_mul] using h
  rw [hcell] at hm
  have hmu : μ = PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain center radius) := by
    change PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius) = _
    rw [hc, hr]
  rw [← hmu]
  exact hm

private theorem eulerFiniteBudgetBound {N : ℕ} (τ B : ℝ) (hτ : 0 ≤ τ) (hB : 0 ≤ B)
    (L : Fin N → ℝ) (hL : ∀ k, L k ≤ τ * B) (j : Fin (N+1)) :
    (∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, L k) ≤ (N : ℝ) * τ * B := by
  calc
    _ ≤ ∑ _k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, τ * B :=
      Finset.sum_le_sum (fun k _ => hL k)
    _ ≤ ∑ _k : Fin N, τ * B :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => mul_nonneg hτ hB)
    _ = (N : ℝ) * τ * B := by simp [mul_assoc]

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerKnotHalf {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (u : Fin (N+1) → d.V) (j : Fin (N+1)) : ℝ :=
  ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u j)‖^2 / 2

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerJumpHalf {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (u : Fin (N+1) → d.V) (k : Fin N) : ℝ :=
  ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ) -
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.castSucc)‖^2 / 2

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGradCell {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (cp : ℝ) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (k : Fin N) : ℝ :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * (cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ)‖ ^ p.val)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellKnotEnergy_generic_bridge {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (u : Fin (N + 1) → d.V) (k : Fin N) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellKnotEnergy d N u k =
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy
        (↑d : PParabolic.RotheData n p) N u k := by
  rfl

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerKnotHalf_generic_bridge {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (u : Fin (N + 1) → d.V) (j : Fin (N + 1)) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerKnotHalf d N u j = PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf
      (↑d : PParabolic.RotheData n p) N u j := by
  rfl

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerJumpHalf_generic_bridge {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (u : Fin (N + 1) → d.V) (k : Fin N) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerJumpHalf d N u k = PParabolic.Existence.Internal.Existence.Rothe.eulerJumpHalf
      (↑d : PParabolic.RotheData n p) N u k := by
  rfl

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGradCell_generic_bridge {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (cp : ℝ) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (k : Fin N) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGradCell d cp N hN u k =
      PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell
        (↑d : PParabolic.RotheData n p) cp N hN u k := by
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGradCell PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell
  rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau_eq_eulerTau]
  rfl

set_option maxHeartbeats 500000 in
private theorem eulerUniformFinitePrefixes {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (cp Cp K B : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V)
    (hbudget : ∀ k : Fin N,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellKnotEnergy d N u k +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * (cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ)‖ ^ p.val) ≤
      (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        ∫ x, Cp * (‖d.aExtension (x,t)‖ ^ p.val + (d.delta : ℝ) ^ p.val)
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * K)
    (hbackground : ∀ k : Fin N,
      (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        ∫ x, Cp * (‖d.aExtension (x,t)‖ ^ p.val + (d.delta : ℝ) ^ p.val)
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * B) :
    ∀ j : Fin (N+1),
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u j)‖^2 / 2 +
      (∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j,
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ) -
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (u k.castSucc)‖^2 / 2) +
      (∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * (cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ)‖ ^ p.val)) ≤
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u 0)‖^2 / 2 +
        d.T * (B + K) := by
  have hbudget' : ∀ k : Fin N,
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellKnotEnergy
          (↑d : PParabolic.RotheData n p) N u k +
        PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell
          (↑d : PParabolic.RotheData n p) cp N hN u k ≤
        PParabolic.Existence.Internal.Existence.Rothe.eulerTau (↑d : PParabolic.RotheData n p)
          N hN * (B + K) := by
    intro k
    have he := hbudget k
    change PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellKnotEnergy d N u k + PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGradCell d cp N hN u k ≤ _ at he
    rw [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellKnotEnergy_generic_bridge, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGradCell_generic_bridge,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau_eq_eulerTau] at he
    have hb := hbackground k
    rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau_eq_eulerTau] at hb
    calc
      _ ≤ (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
          ∫ x, Cp * (‖d.aExtension (x,t)‖ ^ p.val + (d.delta : ℝ) ^ p.val)
            ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          PParabolic.Existence.Internal.Existence.Rothe.eulerTau (↑d : PParabolic.RotheData n p)
            N hN * K := he
      _ ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerTau (↑d : PParabolic.RotheData n p)
            N hN * B +
          PParabolic.Existence.Internal.Existence.Rothe.eulerTau (↑d : PParabolic.RotheData n p)
            N hN * K := add_le_add hb le_rfl
      _ = _ := by ring
  have hgeneric := PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyPrefixes
    (d := (↑d : PParabolic.RotheData n p)) cp (B + K)
    (add_nonneg hB hK) N hN u hbudget'
  intro j
  have h := hgeneric j
  simpa only [PParabolic.ShiftedObstacleData.toEvolutionData_T, ← PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerKnotHalf_generic_bridge,
    ← PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerJumpHalf_generic_bridge, ← PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGradCell_generic_bridge,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerKnotHalf, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerJumpHalf, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGradCell] using h

private theorem eulerBoundsOfPrefixes {N : ℕ} (A : Fin (N+1) → ℝ)
    (J V : Fin N → ℝ) (W : ℝ) (hA : ∀ j, 0 ≤ A j) (hJ : ∀ k, 0 ≤ J k)
    (hV : ∀ k, 0 ≤ V k)
    (hpref : ∀ j, A j + (∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, J k) +
      (∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, V k) ≤ W) :
    (∀ j, A j ≤ W) ∧ (∑ k : Fin N, J k) ≤ W ∧ (∑ k : Fin N, V k) ≤ W := by
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerBoundsOfPrefixes A J V W hA hJ hV hpref

private theorem eulerSourceBoundsOfPrefixes {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (cp : ℝ) (hcp : 0 ≤ cp) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (W : ℝ)
    (hpref : ∀ j : Fin (N+1), PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerKnotHalf d N u j +
      (∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerJumpHalf d N u k) +
      (∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGradCell d cp N hN u k) ≤ W) :
    (∀ j, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerKnotHalf d N u j ≤ W) ∧
      (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerJumpHalf d N u k) ≤ W ∧
      (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGradCell d cp N hN u k) ≤ W := by
  apply eulerBoundsOfPrefixes (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerKnotHalf d N u) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerJumpHalf d N u)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGradCell d cp N hN u) W
  · intro j
    unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerKnotHalf
    positivity
  · intro k
    unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerJumpHalf
    positivity
  · intro k
    unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGradCell
    have htau : 0 ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN := (div_pos d.T_pos (by exact_mod_cast hN)).le
    exact mul_nonneg htau (mul_nonneg (div_nonneg hcp (by norm_num))
      (Real.rpow_nonneg (norm_nonneg _) _))
  · exact hpref

private def eulerCellBackground {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Cp : ℝ) (N : ℕ) (hN : 1 ≤ N) (k : Fin N) : ℝ :=
  ∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
    ∫ x, Cp * (‖d.aExtension (x,t)‖ ^ p.val + (d.delta : ℝ) ^ p.val)
      ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T

private theorem eulerAbsorbedSequence {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (cp Cp K : ℝ) (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V)
    (hstep : ∀ k : Fin N,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k)
    (hlo : ∀ k : Fin N, eulerCellDefect d cp Cp (u k.succ) N hN k ≤
      ∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (u k.succ) t (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T)
    (hload : ∀ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellPhysicalLoad d (u k.succ) N hN k ≤
      ∫ _t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ)‖ ^ p.val + K ∂PParabolic.FunctionSpaces.timeMeasure d.T) :
    ∀ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellKnotEnergy d N u k + PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGradCell d cp N hN u k ≤
      eulerCellBackground d Cp N hN k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * K := by
  intro k
  exact eulerAbsorbedCellEstimate d cp Cp K epsilon he N hN u k (hstep k) (hlo k) (hload k)

private theorem eulerSequencePrefixes {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (cp Cp K B : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V)
    (hstep : ∀ k : Fin N,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k)
    (hlo : ∀ k : Fin N, eulerCellDefect d cp Cp (u k.succ) N hN k ≤
      ∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (u k.succ) t (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T)
    (hload : ∀ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellPhysicalLoad d (u k.succ) N hN k ≤
      ∫ _t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ)‖ ^ p.val + K ∂PParabolic.FunctionSpaces.timeMeasure d.T)
    (hbackground : ∀ k : Fin N,
      eulerCellBackground d Cp N hN k ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * B) :
    ∀ j : Fin (N+1), PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerKnotHalf d N u j +
      (∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerJumpHalf d N u k) +
      (∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGradCell d cp N hN u k) ≤
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerKnotHalf d N u 0 + d.T * (B + K) := by
  have hbudget := eulerAbsorbedSequence d cp Cp K epsilon he N hN u hstep hlo hload
  exact eulerUniformFinitePrefixes d cp Cp K B hK hB N hN u hbudget hbackground

private theorem eulerSequenceBudgets {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (cp Cp K B : ℝ) (hcp : 0 ≤ cp) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V)
    (hstep : ∀ k : Fin N,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k)
    (hlo : ∀ k : Fin N, eulerCellDefect d cp Cp (u k.succ) N hN k ≤
      ∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (u k.succ) t (u k.succ) ∂PParabolic.FunctionSpaces.timeMeasure d.T)
    (hload : ∀ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellPhysicalLoad d (u k.succ) N hN k ≤
      ∫ _t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ)‖ ^ p.val + K ∂PParabolic.FunctionSpaces.timeMeasure d.T)
    (hbackground : ∀ k : Fin N,
      eulerCellBackground d Cp N hN k ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * B) (hu0 : u 0 = 0) :
    (∀ j, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerKnotHalf d N u j ≤ d.T * (B + K)) ∧
      (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerJumpHalf d N u k) ≤ d.T * (B + K) ∧
      (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGradCell d cp N hN u k) ≤ d.T * (B + K) := by
  apply eulerSourceBoundsOfPrefixes d cp hcp N hN u (d.T * (B + K))
  intro j
  have h := eulerSequencePrefixes d cp Cp K B hK hB epsilon he N hN u
    hstep hlo hload hbackground j
  have hz : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerKnotHalf d N u 0 = 0 := by
    unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerKnotHalf
    rw [hu0, map_zero, norm_zero]
    norm_num
  rw [hz, zero_add] at h
  exact h

private theorem eulerBudgetsFromProviders {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (cp Cp K B : ℝ) (hcp : 0 ≤ cp) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V)
    (hu0 : u 0 = 0)
    (hstep : ∀ k : Fin N,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k)
    (hcoerc : ∀ v : d.V, ∀ k : Fin N, eulerCellDefect d cp Cp v N hN k ≤
      ∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v t v ∂PParabolic.FunctionSpaces.timeMeasure d.T)
    (hload : ∀ v : d.V, ∀ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellPhysicalLoad d v N hN k ≤
      ∫ _t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val + K ∂PParabolic.FunctionSpaces.timeMeasure d.T)
    (hbackground : ∀ k : Fin N,
      eulerCellBackground d Cp N hN k ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * B) :
    (∀ j, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerKnotHalf d N u j ≤ d.T * (B + K)) ∧
      (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerJumpHalf d N u k) ≤ d.T * (B + K) ∧
      (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGradCell d cp N hN u k) ≤ d.T * (B + K) := by
  apply eulerSequenceBudgets d cp Cp K B hcp hK hB epsilon he N hN u hstep
  · intro k
    exact hcoerc (u k.succ) k
  · intro k
    exact hload (u k.succ) k
  · exact hbackground
  · exact hu0

private theorem eulerGraphAffineConvexity {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / 2 *
        ∑ k : Fin N, (‖u k.castSucc‖ ^ p.val + ‖u k.succ‖ ^ p.val) := by
  have h := PParabolic.Existence.Internal.Evolution.integral_rpow_affineProfile_le_adjacent_sharp p d.T_pos hN u
  simpa only [PParabolic.FunctionSpaces.Internal.Evolution.uniformStep, sub_zero, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau] using h

private theorem eulerBudgetsForProductionSequence {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (cp Cp K B : ℝ) (hcp : 0 ≤ cp) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (hcoerc : ∀ v : d.V, ∀ k : Fin N, eulerCellDefect d cp Cp v N hN k ≤
      ∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v t v ∂PParabolic.FunctionSpaces.timeMeasure d.T)
    (hload : ∀ v : d.V, ∀ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellPhysicalLoad d v N hN k ≤
      ∫ _t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val + K ∂PParabolic.FunctionSpaces.timeMeasure d.T)
    (hbackground : ∀ k : Fin N,
      eulerCellBackground d Cp N hN k ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * B) :
    ∃ u : Fin (N+1) → d.V, u 0 = 0 ∧
      (∀ k : Fin N,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k) ∧
      (∀ j, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerKnotHalf d N u j ≤ d.T * (B + K)) ∧
      (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerJumpHalf d N u k) ≤ d.T * (B + K) ∧
      (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGradCell d cp N hN u k) ≤ d.T * (B + K) := by
  have hex := @PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_exists_scheme n p d epsilon he N hN
  rcases hex with ⟨u, hu0, hstep⟩
  refine ⟨u, hu0, hstep, ?_⟩
  exact eulerBudgetsFromProviders d cp Cp K B hcp hK hB epsilon he N hN u hu0
    hstep hcoerc hload hbackground

private theorem eulerUniformAfterCoercivity {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (cp Cp : ℝ) (hcp : 0 < cp) (hCp : 0 < Cp)
    (hcoerc : ∀ (epsilon : ℝ) (he : 0 < epsilon) (v : d.V)
      (N : ℕ) (hN : 1 ≤ N) (k : Fin N), eulerCellDefect d cp Cp v N hN k ≤
        ∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v t v ∂PParabolic.FunctionSpaces.timeMeasure d.T) :
    ∃ K B : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ ∀ (epsilon : ℝ) (he : 0 < epsilon)
      (N : ℕ) (hN : 1 ≤ N), ∃ u : Fin (N+1) → d.V, u 0 = 0 ∧
      (∀ k : Fin N,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k) ∧
      (∀ j, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerKnotHalf d N u j ≤ d.T * (B + K)) ∧
      (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerJumpHalf d N u k) ≤ d.T * (B + K) ∧
      (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGradCell d cp N hN u k) ≤ d.T * (B + K) := by
  have hloadEx := @eulerLoadAbsorptionCell n p d cp hcp
  have hbackgroundEx := @eulerBackgroundCellBound n p d Cp hCp.le
  rcases hloadEx with ⟨K, hK, hload⟩
  rcases hbackgroundEx with ⟨B, hB, hbackground⟩
  refine ⟨K, B, hK, hB, ?_⟩
  intro epsilon he N hN
  apply eulerBudgetsForProductionSequence d cp Cp K B hcp.le hK hB epsilon he N hN
  · intro v k
    exact hcoerc epsilon he v N hN k
  · intro v k
    exact hload v N hN k
  · intro k
    exact hbackground N hN k

/-- Uniform Euler cell and energy budgets for all data with fixed source controls. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformControlledEnergy (p : PParabolic.Exponent) :
    ∃ cp Cp : ℝ, 0 < cp ∧ 0 < Cp ∧ ∀ {n : ℕ} (_hn : 1 ≤ n)
      (center : PParabolic.Space n) (radius A Delta QH : ℝ) (_hA : 0 ≤ A) (_hDelta : 0 ≤ Delta),
    ∃ K B : ℝ, 0 ≤ K ∧ 0 ≤ B ∧
      ∀ (d : PParabolic.ShiftedObstacleData n p), d.center = center → d.radius = radius → (d.delta : ℝ) ≤ Delta →
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖d.aExtension y‖ ≤ A) →
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, |d.q y| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y ≤ QH) →
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
      ∃ u : Fin (N+1) → d.V, u 0 = 0 ∧
      (∀ k : Fin N,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k) ∧
      (∀ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellKnotEnergy d N u k +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * (cp * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ)‖ ^ p.val) ≤
        (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
          ∫ x, Cp * (‖d.aExtension (x,t)‖ ^ p.val + (d.delta : ℝ) ^ p.val)
            ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellPhysicalLoad d (u k.succ) N hN k) ∧
      (∀ j, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerKnotHalf d N u j ≤ d.T * (B + K)) ∧
      (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerJumpHalf d N u k) ≤ d.T * (B + K) ∧
      (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGradCell d cp N hN u k) ≤ d.T * (B + K) := by
  have hcoerc0 := Wiener.Resolutivity.Obstacle.eulerCellCoercivityIntegral p
  obtain ⟨cp, Cp, hcp, hCp, hcoerc⟩ := hcoerc0
  refine ⟨cp, Cp, hcp, hCp, ?_⟩
  intro n hn center radius A Delta QH hA hDelta
  have hload0 := Wiener.Resolutivity.Obstacle.eulerUniformLoadCell hn p center radius cp QH hcp
  obtain ⟨K, hK, hload⟩ := hload0
  have hbackground0 := Wiener.Resolutivity.Obstacle.eulerUniformBackgroundCell p center radius A Delta Cp hA hDelta hCp.le
  obtain ⟨B, hB, hbackground⟩ := hbackground0
  refine ⟨K, B, hK, hB, ?_⟩
  intro d hc hr hdel ha hprod epsilon he N hN
  have hseq := Wiener.Resolutivity.Obstacle.eulerBudgetsForProductionSequence d cp Cp K B hcp.le hK hB epsilon he N hN
    (fun v k => hcoerc d epsilon he v N hN k)
    (fun v k => hload d hc hr hprod v N hN k)
    (fun k => hbackground d hc hr hdel ha N hN k)
  obtain ⟨u, hu0, hstep, hknot, hjump, hgrad⟩ := hseq
  refine ⟨u, hu0, hstep, ?_, hknot, hjump, hgrad⟩
  intro k
  exact Wiener.Resolutivity.Obstacle.eulerDisplayedCellEstimate d epsilon he N hN u k cp Cp (hstep k)
    (hcoerc d epsilon he (u k.succ) N hN k)

private theorem eulerUniformSourceEnergy (p : PParabolic.Exponent) :
    ∃ cp Cp : ℝ, 0 < cp ∧ 0 < Cp ∧ ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p),
    ∃ K B : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ ∀ (epsilon : ℝ) (he : 0 < epsilon)
      (N : ℕ) (hN : 1 ≤ N), ∃ u : Fin (N+1) → d.V, u 0 = 0 ∧
      (∀ k : Fin N,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k) ∧
      (∀ j, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerKnotHalf d N u j ≤ d.T * (B + K)) ∧
      (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerJumpHalf d N u k) ≤ d.T * (B + K) ∧
      (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGradCell d cp N hN u k) ≤ d.T * (B + K) := by
  have hex := eulerCellCoercivityIntegral p
  rcases hex with ⟨cp, Cp, hcp, hCp, hc⟩
  refine ⟨cp, Cp, hcp, hCp, ?_⟩
  intro n d
  apply eulerUniformAfterCoercivity d cp Cp hcp hCp
  intro epsilon he v N hN k
  exact hc d epsilon he v N hN k

private theorem eulerRpowSum (r a b : ℝ) (hr : 0 < r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ r ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
  have h : a + b ≤ 2 * max a b := by
    have h1 := le_max_left a b
    have h2 := le_max_right a b
    linarith
  have hm : (max a b) ^ r ≤ a ^ r + b ^ r := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg ha r)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hb r)
  calc
    (a + b) ^ r ≤ (2 * max a b) ^ r := Real.rpow_le_rpow (by positivity) h hr.le
    _ = (2 : ℝ) ^ r * (max a b) ^ r := by rw [Real.mul_rpow (by norm_num) (by positivity)]
    _ ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) :=
      mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg (by norm_num) _)

private theorem eulerGraphPowerControl {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : d.V,
      ‖v‖ ^ p.val ≤ C * (‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val +
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ^ p.val) := by
  obtain ⟨A, hA, hgraph⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_graph_gradient_bound d
  let C : ℝ := (2 : ℝ) ^ p.val * max (A ^ p.val) 1
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg (by norm_num) _) (le_trans zero_le_one (le_max_right _ _))
  refine ⟨C, hC, ?_⟩
  intro v
  let g := ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖
  let h := ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖
  have hg : 0 ≤ g := norm_nonneg _
  have hh : 0 ≤ h := norm_nonneg _
  have hb : ‖v‖ ^ p.val ≤ (A*g+h) ^ p.val :=
    Real.rpow_le_rpow (norm_nonneg _) (hgraph v) p.pos.le
  have hs := eulerRpowSum p.val (A*g) h p.pos (mul_nonneg hA.le hg) hh
  have hmul : (A*g) ^ p.val = A ^ p.val * g ^ p.val := Real.mul_rpow hA.le hg
  rw [hmul] at hs
  have hmax0 : 0 ≤ max (A ^ p.val) 1 := le_trans zero_le_one (le_max_right _ _)
  have hleft := mul_le_mul_of_nonneg_right (le_max_left (A ^ p.val) 1)
    (Real.rpow_nonneg hg p.val)
  have hright := mul_le_mul_of_nonneg_right (le_max_right (A ^ p.val) 1)
    (Real.rpow_nonneg hh p.val)
  have hparts : A ^ p.val * g ^ p.val + h ^ p.val ≤
      max (A ^ p.val) 1 * (g ^ p.val + h ^ p.val) := by
    nlinarith only [hleft, hright]
  have htwo : 0 ≤ (2 : ℝ) ^ p.val := Real.rpow_nonneg (by norm_num) _
  have hscale := mul_le_mul_of_nonneg_left hparts htwo
  dsimp [C]
  calc
    _ ≤ (A*g+h) ^ p.val := hb
    _ ≤ (2 : ℝ) ^ p.val * (A ^ p.val * g ^ p.val + h ^ p.val) := hs
    _ ≤ (2 : ℝ) ^ p.val * (max (A ^ p.val) 1 * (g ^ p.val + h ^ p.val)) := hscale
    _ = _ := by ring

private theorem eulerGraphPowerWeightedSum {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (C τ : ℝ) (hτ : 0 ≤ τ) (N : ℕ) (u : Fin (N+1) → d.V)
    (hpoint : ∀ v : d.V,
      ‖v‖ ^ p.val ≤ C * (‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val +
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ^ p.val)) :
    (∑ k : Fin N, τ * ‖u k.succ‖ ^ p.val) ≤
      C * ((∑ k : Fin N, τ * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ)‖ ^ p.val) +
        ∑ k : Fin N, τ * ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ)‖ ^ p.val) := by
  have hs : (∑ k : Fin N, τ * ‖u k.succ‖ ^ p.val) ≤
      ∑ k : Fin N, τ * (C * (‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ)‖ ^ p.val +
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ)‖ ^ p.val)) := by
    apply Finset.sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_left (hpoint _) hτ
  calc
    _ ≤ _ := hs
    _ = _ := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring

private theorem eulerPowerFromSquare (p x W : ℝ) (hp : 0 ≤ p) (hx : 0 ≤ x)
    (hbound : x ^ 2 ≤ W) : x ^ p ≤ W ^ (p / 2) := by
  have hpdiv : 0 ≤ p / 2 := div_nonneg hp (by norm_num : (0 : ℝ) ≤ 2)
  have h := Real.rpow_le_rpow (sq_nonneg x) hbound hpdiv
  have he : (x ^ 2) ^ (p / 2) = x ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    congr 1
    ring
  rw [he] at h
  exact h

private theorem eulerWeightedKnotPowerBound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (W : ℝ)
    (hbound : ∀ j : Fin (N+1),
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u j)‖ ^ 2 ≤ W) :
    (∑ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN *
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ)‖ ^ p.val) ≤
      d.T * W ^ (p.val / 2) := by
  have htau : 0 ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN := (div_pos d.T_pos (by exact_mod_cast hN)).le
  have hs : (∑ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN *
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ)‖ ^ p.val) ≤
      ∑ _k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * W ^ (p.val / 2) := by
    apply Finset.sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_left
      (eulerPowerFromSquare p.val _ W p.pos.le (norm_nonneg _) (hbound k.succ)) htau
  have hNτ : (N : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN = d.T := by
    have hn : (0 : ℝ) < N := by exact_mod_cast hN
    dsimp [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau]
    field_simp
  calc
    _ ≤ _ := hs
    _ = (N : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * W ^ (p.val / 2) := by simp [mul_assoc]
    _ = _ := by rw [hNτ]

private theorem eulerWeightedGradientBound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (cp W : ℝ) (hcp : 0 < cp) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V)
    (hgrad : (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGradCell d cp N hN u k) ≤ W) :
    (∑ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN *
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ)‖ ^ p.val) ≤ W / (cp / 2) := by
  have ha : 0 < cp / 2 := by linarith
  apply (le_div_iff₀ ha).2
  calc
    (∑ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN *
        ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ)‖ ^ p.val) * (cp / 2) =
      ∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGradCell d cp N hN u k := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGradCell
        ring
    _ ≤ W := hgrad

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGraphWeightedBudget {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (C cp W : ℝ) (hC : 0 ≤ C) (hcp : 0 < cp) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V)
    (hpoint : ∀ v : d.V,
      ‖v‖ ^ p.val ≤ C * (‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val +
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ^ p.val))
    (hknots : ∀ j : Fin (N+1), PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerKnotHalf d N u j ≤ W)
    (hgrad : (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGradCell d cp N hN u k) ≤ W) :
    (∑ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * ‖u k.succ‖ ^ p.val) ≤
      C * (W / (cp / 2) + d.T * (2 * W) ^ (p.val / 2)) := by
  have htau : 0 ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN := (div_pos d.T_pos (by exact_mod_cast hN)).le
  have hk (j : Fin (N+1)) :
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u j)‖ ^ 2 ≤ 2 * W := by
    have h := hknots j
    unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerKnotHalf at h
    linarith only [h]
  have hh := Wiener.Resolutivity.Obstacle.eulerWeightedKnotPowerBound d N hN u (2 * W) hk
  have hg := Wiener.Resolutivity.Obstacle.eulerWeightedGradientBound d cp W hcp N hN u hgrad
  have hs := Wiener.Resolutivity.Obstacle.eulerGraphPowerWeightedSum d C (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) htau N u hpoint
  exact hs.trans (mul_le_mul_of_nonneg_left (add_le_add hg hh) hC)

private theorem eulerUniformSourceGraphEnergy (p : PParabolic.Exponent) :
    ∃ cp Cp : ℝ, 0 < cp ∧ 0 < Cp ∧ ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p),
      ∃ K B C : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
        ∃ u : Fin (N+1) → d.V, u 0 = 0 ∧
        (∀ k : Fin N,
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
                (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k) ∧
        (∀ j, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerKnotHalf d N u j ≤ d.T * (B + K)) ∧
        (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerJumpHalf d N u k) ≤ d.T * (B + K) ∧
        (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGradCell d cp N hN u k) ≤ d.T * (B + K) ∧
        (∑ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * ‖u k.succ‖ ^ p.val) ≤
          C * ((d.T * (B + K)) / (cp / 2) +
            d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) := by
  have he := eulerUniformSourceEnergy p
  rcases he with ⟨cp, Cp, hcp, hCp, he⟩
  refine ⟨cp, Cp, hcp, hCp, ?_⟩
  intro n d
  have hd := he d
  rcases hd with ⟨K, B, hK, hB, hd⟩
  have hc := eulerGraphPowerControl d
  rcases hc with ⟨C, hC, hc⟩
  refine ⟨K, B, C, hK, hB, hC, ?_⟩
  intro epsilon hp N hN
  have hu := hd epsilon hp N hN
  rcases hu with ⟨u, hu0, hstep, hknots, hjump, hgrad⟩
  refine ⟨u, hu0, hstep, hknots, hjump, hgrad, ?_⟩
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGraphWeightedBudget d C cp (d.T * (B + K)) hC hcp N hN u hc hknots hgrad

private theorem eulerAdjacentZeroKnots {E : Type*} [NormedAddCommGroup E]
    (p : PParabolic.Exponent) {N : ℕ} (u : Fin (N+1) → E) (hu0 : u 0 = 0) :
    (∑ k : Fin N, (‖u k.castSucc‖ ^ p.val + ‖u k.succ‖ ^ p.val)) ≤
      2 * ∑ k : Fin N, ‖u k.succ‖ ^ p.val := by
  let f : Fin (N+1) → ℝ := fun i => ‖u i‖ ^ p.val
  have hzero : f 0 = 0 := by simp [f, hu0, p.pos.ne']
  have hbal : (∑ k : Fin N, f k.castSucc) + f (Fin.last N) =
      f 0 + ∑ k : Fin N, f k.succ := by
    calc
      _ = ∑ i : Fin (N+1), f i := (Fin.sum_univ_castSucc _).symm
      _ = _ := Fin.sum_univ_succ _
  have hleft : (∑ k : Fin N, f k.castSucc) ≤ ∑ k : Fin N, f k.succ := by
    rw [hzero] at hbal
    have hlast : 0 ≤ f (Fin.last N) := Real.rpow_nonneg (norm_nonneg _) _
    linarith only [hbal, hlast]
  change (∑ k : Fin N, (f k.castSucc + f k.succ)) ≤ 2 * ∑ k : Fin N, f k.succ
  rw [Finset.sum_add_distrib]
  linarith only [hleft]

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGraphAffineBoundByRightKnots {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (hu0 : u 0 = 0) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      ∑ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * ‖u k.succ‖ ^ p.val := by
  have htau : 0 ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN := (div_pos d.T_pos (by exact_mod_cast hN)).le
  have h := Wiener.Resolutivity.Obstacle.eulerGraphAffineConvexity d N hN u
  have hsum := Wiener.Resolutivity.Obstacle.eulerAdjacentZeroKnots p u hu0
  have hscaled := mul_le_mul_of_nonneg_left hsum (div_nonneg htau (by norm_num : (0:ℝ) ≤ 2))
  calc
    _ ≤ _ := h
    _ ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / 2 * (2 * ∑ k : Fin N, ‖u k.succ‖ ^ p.val) := hscaled
    _ = _ := by rw [← Finset.mul_sum]; ring

private theorem eulerAffineAlgebra {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x y : E) (θ : ℝ) :
    x + θ • (y - x) = (1 - θ) • x + θ • y := by
  rw [sub_smul, one_smul, smul_sub]
  abel

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerHatPath_eq_graphAffine {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val =
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
  rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt_eq_eulerHatPathExt]
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerHatPath_eq_graphAffine
    (↑d : PParabolic.RotheData n p) N hN u t

private theorem eulerInclusionNorm_le {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (v : d.V) : ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ≤ ‖v‖ := by
  change ‖v.val.snd‖ ≤ ‖v‖
  rw [PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v]
  exact le_add_of_nonneg_left (norm_nonneg _)

private theorem eulerSourceHatHIntegralBound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (hu0 : u 0 = 0) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      ∑ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * ‖u k.succ‖ ^ p.val := by
  let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let F : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T → ℝ := fun t =>
    ‖j (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u t)‖ ^ p.val
  have hcont : Continuous F := by
    dsimp [F]
    exact (j.continuous.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_affineProfile d.T_pos hN u)).norm.rpow_const
      (fun _ => Or.inr p.pos.le)
  have hI := PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeMeasure_of_continuous_closed F hcont
  have hHat : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val‖ ^ p.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
    apply hI.congr
    exact Filter.Eventually.of_forall fun t => by
      change ‖j (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))‖ ^ p.val = _
      exact congrArg (fun x : d.H => ‖x‖ ^ p.val)
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerHatPath_eq_graphAffine d N hN u t).symm
  have hG := PParabolic.FunctionSpaces.Internal.Evolution.integrable_rpow_affineProfile p d.T_pos hN u
  have hcomp : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
    ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
    apply integral_mono_ae hHat hG
    filter_upwards [] with t
    calc
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val‖ ^ p.val =
          ‖j (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))‖ ^ p.val :=
        congrArg (fun x : d.H => ‖x‖ ^ p.val) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerHatPath_eq_graphAffine d N hN u t)
      _ ≤ _ := Real.rpow_le_rpow (norm_nonneg _) (eulerInclusionNorm_le d _) p.pos.le
  exact hcomp.trans (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGraphAffineBoundByRightKnots d N hN u hu0)


private theorem eulerUniformSourceAffineEnergy (p : PParabolic.Exponent) :
    ∃ cp Cp : ℝ, 0 < cp ∧ 0 < Cp ∧ ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p),
      ∃ K B C : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
        ∃ u : Fin (N+1) → d.V, u 0 = 0 ∧
        (∀ k : Fin N,
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
                (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k) ∧
        (∀ j, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerKnotHalf d N u j ≤ d.T * (B + K)) ∧
        (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerJumpHalf d N u k) ≤ d.T * (B + K) ∧
        (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGradCell d cp N hN u k) ≤ d.T * (B + K) ∧
        (∑ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * ‖u k.succ‖ ^ p.val) ≤
          C * ((d.T * (B + K)) / (cp / 2) +
            d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          C * ((d.T * (B + K)) / (cp / 2) +
            d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          C * ((d.T * (B + K)) / (cp / 2) +
            d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) := by
  have he := eulerUniformSourceGraphEnergy p
  rcases he with ⟨cp, Cp, hcp, hCp, he⟩
  refine ⟨cp, Cp, hcp, hCp, ?_⟩
  intro n d
  have hd := he d
  rcases hd with ⟨K, B, C, hK, hB, hC, hd⟩
  refine ⟨K, B, C, hK, hB, hC, ?_⟩
  intro epsilon hp N hN
  have hu := hd epsilon hp N hN
  rcases hu with ⟨u, hu0, hstep, hknots, hjump, hgrad, hgraph⟩
  refine ⟨u, hu0, hstep, hknots, hjump, hgrad, hgraph, ?_, ?_⟩
  · exact (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGraphAffineBoundByRightKnots d N hN u hu0).trans hgraph
  · exact (eulerSourceHatHIntegralBound d N hN u hu0).trans hgraph


private theorem eulerSourceBar_eq_step {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN (fun k => u k.succ) t := by
  obtain ⟨k, hk⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell_cover d N hN t
  have hcell : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos hN k.castSucc).val < t.val ∧
      t.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos hN k.succ).val := by
    simpa only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_val, Fin.val_castSucc, Fin.val_succ,
      zero_add, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep, sub_zero, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell, Set.mem_Ioc] using hk
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell d.T_pos hN _ k t hcell]
  exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarSource_cell d N hN u k ⟨t.val, ⟨t.property.1, t.property.2.le⟩⟩ hk

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceInterpolationIdentity {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val -
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val)‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / 3 * ∑ k : Fin N,
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ) -
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.castSucc)‖ ^ 2 := by
  let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  have hi := PParabolic.Existence.Internal.Evolution.affine_step_squared_integral 0 d.T d.T_pos N hN (fun k => j (u k))
  have heq : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val - j (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val)‖ ^ 2
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN (fun k => j (u k))
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
          PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN (fun k => j (u k.succ)) t‖ ^ 2
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
    apply integral_congr_ae
    filter_upwards [] with t
    have ha := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerHatPath_eq_graphAffine d N hN u t
    have hb := Wiener.Resolutivity.Obstacle.eulerSourceBar_eq_step d N hN u t
    have hc := PParabolic.FunctionSpaces.Internal.Evolution.map_affineProfile j d.T_pos hN u
      (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    have hs : j (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val) =
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN (fun k => j (u k.succ)) t := by
      rw [hb]
      rfl
    exact congrArg₂ (fun a b : d.H => ‖a - b‖ ^ 2) (ha.trans hc) hs
  rw [heq]
  simpa only [PParabolic.FunctionSpaces.Internal.Evolution.uniformStep, sub_zero, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau] using hi


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceBarGraphIntegral {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
      ∑ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * ‖u k.succ‖ ^ p.val := by
  calc
    _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN (fun k => u k.succ) t‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t =>
        congrArg (fun v : d.V => ‖v‖ ^ p.val) (Wiener.Resolutivity.Obstacle.eulerSourceBar_eq_step d N hN u t)
    _ = _ := by
      rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile]
      simp only [PParabolic.FunctionSpaces.Internal.Evolution.uniformStep, sub_zero, ← Finset.mul_sum, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau]

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceInterpolationBound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (B : ℝ)
    (hB : (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerJumpHalf d N u k) ≤ B) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val -
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val)‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / 3 * (2 * B) := by
  rw [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceInterpolationIdentity d N hN u]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg
    (div_pos d.T_pos (by exact_mod_cast hN)).le (by norm_num))
  have heq : (∑ k : Fin N,
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ) -
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.castSucc)‖ ^ 2) =
      2 * ∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerJumpHalf d N u k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerJumpHalf]
    ring
  rw [heq]
  linarith



theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceBarGraphMemLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  have he : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN (fun k => u k.succ) :=
    Filter.Eventually.of_forall (Wiener.Resolutivity.Obstacle.eulerSourceBar_eq_step d N hN u)
  exact (memLp_congr_ae he).mpr
    (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile d.T_pos hN (fun k => u k.succ) p.q)

private theorem eulerSourceHatHMemLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  have he : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      (fun t => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN (fun k => j (u k))
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
    filter_upwards [] with t
    exact (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerHatPath_eq_graphAffine d N hN u t).trans
      (PParabolic.FunctionSpaces.Internal.Evolution.map_affineProfile j d.T_pos hN u _)
  exact (memLp_congr_ae he).mpr
    (PParabolic.Existence.Internal.Evolution.memLp_affineProfile d.T_pos hN (fun k => j (u k)) p.q)


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformSourceDualEnergy (p : PParabolic.Exponent) :
    ∃ cp Cp : ℝ, 0 < cp ∧ 0 < Cp ∧ ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p),
      ∃ K B C D E F : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ E ∧ 0 ≤ F ∧
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
        ∃ u : Fin (N+1) → d.V, u 0 = 0 ∧
        (∀ k : Fin N,
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
                (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k) ∧
        (∀ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellKnotEnergy d N u k +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * (cp * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ)‖ ^ p.val) ≤
          (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
            ∫ x, Cp * (‖d.aExtension (x,t)‖ ^ p.val + (d.delta : ℝ) ^ p.val)
              ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellPhysicalLoad d (u k.succ) N hN k) ∧
        (∀ j, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerKnotHalf d N u j ≤ d.T * (B + K)) ∧
        (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerJumpHalf d N u k) ≤ d.T * (B + K) ∧
        (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGradCell d cp N hN u k) ≤ d.T * (B + K) ∧
        (∑ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * ‖u k.succ‖ ^ p.val) ≤
          C * ((d.T * (B + K)) / (cp / 2) +
            d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) ∧
        MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val)
          p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ∧
        MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
          PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val =
            PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          C * ((d.T * (B + K)) / (cp / 2) +
            d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          D * (d.T + C * ((d.T * (B + K)) / (cp / 2) +
            d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))) ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          E * (d.T + C * ((d.T * (B + K)) / (cp / 2) +
            d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))) ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDStepNorm d N hN u t.val ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          (2 : ℝ) ^ p.conjugate *
            ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm d t.val ^ p.conjugate
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) + F *
              (d.T + C * ((d.T * (B + K)) / (cp / 2) +
                d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)))) ∧
        (∀ t : Set.Ioc (0 : ℝ) d.T,
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDSource d N hN u t =
            PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDualDifference d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPSource d N hN
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
                (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) t)
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBSource d epsilon he N hN u t)) := by
  have he := Wiener.Resolutivity.Obstacle.eulerCellCoercivityIntegral p
  rcases he with ⟨cp, Cp, hcp, hCp, hcoerc⟩
  refine ⟨cp, Cp, hcp, hCp, ?_⟩
  intro n d
  have hc : ∀ (epsilon : ℝ) (he : 0 < epsilon) (v : d.V)
      (N : ℕ) (hN : 1 ≤ N) (k : Fin N), Wiener.Resolutivity.Obstacle.eulerCellDefect d cp Cp v N hN k ≤
        ∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v t v ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
    intro epsilon he v N hN k
    exact hcoerc d epsilon he v N hN k
  have hd := Wiener.Resolutivity.Obstacle.eulerUniformAfterCoercivity d cp Cp hcp hCp hc
  rcases hd with ⟨K, B, hK, hB, hd⟩
  have hgc := Wiener.Resolutivity.Obstacle.eulerGraphPowerControl d
  rcases hgc with ⟨C, hC, hgc⟩
  have hdg := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarIntegralGrowth d
  rcases hdg with ⟨D, hD, hdg⟩
  have hbg := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarIntegralGrowth d
  rcases hbg with ⟨E, hE, hbg⟩
  have hdd := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDStepIntegralGrowth d
  rcases hdd with ⟨F, hF, hdd⟩
  refine ⟨K, B, C, D, E, F, hK, hB, hC, hD, hE, hF, ?_⟩
  intro epsilon hp N hN
  have hu := hd epsilon hp N hN
  rcases hu with ⟨u, hu0, hstep, hknots, hjump, hgrad⟩
  have hgraph := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGraphWeightedBudget d C cp (d.T * (B + K)) hC hcp N hN u hgc hknots hgrad
  have hcell : ∀ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellKnotEnergy d N u k +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * (cp * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ)‖ ^ p.val) ≤
      (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        ∫ x, Cp * (‖d.aExtension (x,t)‖ ^ p.val + (d.delta : ℝ) ^ p.val)
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) + PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellPhysicalLoad d (u k.succ) N hN k := by
    intro k
    exact Wiener.Resolutivity.Obstacle.eulerDisplayedCellEstimate d epsilon hp N hN u k cp Cp (hstep k)
      (hc epsilon hp (u k.succ) N hN k)
  refine ⟨u, hu0, hstep, hcell, hknots, hjump, hgrad, hgraph,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceBarGraphMemLp d N hN u,
    PParabolic.Existence.Internal.Evolution.memLp_affineProfile d.T_pos hN u p.q,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerHatPath_eq_graphAffine d N hN u, ?_⟩
  have hbar := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceBarGraphIntegral d N hN u
  have hbarbound : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      C * ((d.T * (B + K)) / (cp / 2) + d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) := by
    rw [hbar]
    exact hgraph
  have hsum : d.T + (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      d.T + C * ((d.T * (B + K)) / (cp / 2) + d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) := by
    linarith only [hbarbound]
  have hs : (∀ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon hp N hN u k = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k) := hstep
  have hdd' := hdd epsilon hp N hN u hs
  have h2 : 0 ≤ (2 : ℝ) ^ p.conjugate := Real.rpow_nonneg (by norm_num) _
  have hbound := mul_le_mul_of_nonneg_left hsum hF
  have hqsum : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm d t.val ^ p.conjugate
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) +
      F * (d.T + (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) ≤
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm d t.val ^ p.conjugate
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) +
      F * (d.T + C * ((d.T * (B + K)) / (cp / 2) +
        d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))) := by
    linarith only [hbound]
  have hderiv := hdd'.trans (mul_le_mul_of_nonneg_left hqsum h2)
  refine ⟨(PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGraphAffineBoundByRightKnots d N hN u hu0).trans hgraph,
    (hdg epsilon hp N hN u).trans (mul_le_mul_of_nonneg_left hsum hD),
    (hbg epsilon hp N hN u).trans (mul_le_mul_of_nonneg_left hsum hE), hderiv, ?_⟩
  intro t
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDerivativeIdentity d epsilon hp N hN u hs t

private theorem eulerLoadNormSplit {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p : PParabolic.Exponent) (f g : α → ℝ) (hf : MemLp f p.dual.q μ)
    (hg : MemLp g p.dual.q μ) :
    (eLpNorm (f + g) p.dual.q μ).toReal ≤
      (eLpNorm f p.dual.q μ).toReal + (eLpNorm g p.dual.q μ).toReal := by
  have h := eLpNorm_add_le (show 1 ≤ p.dual.q from Fact.out) (f := f) (g := g) (μ := μ)
  have hfinite : eLpNorm f p.dual.q μ + eLpNorm g p.dual.q μ ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩
  have hm := ENNReal.toReal_mono hfinite h
  simpa only [ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top] using hm

private theorem eulerSourceLoadNormSplit {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (eLpNorm (fun x => |d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t))
        p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ≤
      (eLpNorm (fun x => d.q (x,t)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal +
      (eLpNorm (fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t))
        p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  have hq : MemLp (fun y : PParabolic.Space n × ℝ => d.q y) p.dual.q
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct_memLp d).mono_exponent le_top
  filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p.dual hq, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime_ae d] with t hqt ht
  have hc := ht.2.2.mono_exponent (p := p.dual.q) le_top
  have h := eulerLoadNormSplit (PParabolic.FunctionSpaces.spatialMeasure d.D) p
    (fun x => ‖d.q (x,t)‖) (fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)) hqt.norm hc
  change (eLpNorm (fun x => ‖d.q (x,t)‖ + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t))
    p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ≤
    (eLpNorm (fun x => ‖d.q (x,t)‖) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal + _ at h
  rw [eLpNorm_norm _ hqt.aestronglyMeasurable] at h
  simpa only [Real.norm_eq_abs] using h

private theorem eulerSourceLoadAbsorptionSplit {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (cp : ℝ) (hcp : 0 < cp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : d.V, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (∫ x, (|d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)) *
        |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ≤
      cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val + C *
        ((eLpNorm (fun x => d.q (x,t)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate +
         (eLpNorm (fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t))
           p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate) := by
  obtain ⟨C, hC, hload⟩ := eulerLoadAbsorption d cp hcp
  let A : ℝ := (p.val * (cp / 2)) ^ (-p.conjugate / p.val) / p.conjugate
  have hp : 0 < p.conjugate := div_pos p.pos (sub_pos.mpr p.one_lt)
  have hA : 0 ≤ A := div_nonneg (Real.rpow_nonneg
    (mul_nonneg p.pos.le (div_nonneg hcp.le (by norm_num))) _) hp.le
  refine ⟨A * C ^ p.conjugate * (2 : ℝ) ^ p.conjugate, by positivity, ?_⟩
  intro v
  filter_upwards [hload v, eulerSourceLoadNormSplit d] with t hv hs
  let q := (eLpNorm (fun x => d.q (x,t)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal
  let h := (eLpNorm (fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t))
    p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal
  let z := (eLpNorm (fun x => |d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t))
    p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal
  have hz : 0 ≤ z := ENNReal.toReal_nonneg
  have hq : 0 ≤ q := ENNReal.toReal_nonneg
  have hh : 0 ≤ h := ENNReal.toReal_nonneg
  have hs' : z ≤ q + h := hs
  have hpow : (C * z) ^ p.conjugate ≤ C ^ p.conjugate *
      ((2 : ℝ) ^ p.conjugate * (q ^ p.conjugate + h ^ p.conjugate)) := by
    calc
      _ ≤ (C * (q + h)) ^ p.conjugate :=
        Real.rpow_le_rpow (mul_nonneg hC hz) (mul_le_mul_of_nonneg_left hs' hC) hp.le
      _ = C ^ p.conjugate * (q + h) ^ p.conjugate := Real.mul_rpow hC (add_nonneg hq hh)
      _ ≤ _ := mul_le_mul_of_nonneg_left (eulerRpowSum p.conjugate q h hp hq hh)
        (Real.rpow_nonneg hC _)
  have hm := mul_le_mul_of_nonneg_left hpow hA
  change _ ≤ cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val + A * (C * z) ^ p.conjugate at hv
  change _ ≤ cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val +
    A * C ^ p.conjugate * (2 : ℝ) ^ p.conjugate * (q ^ p.conjugate + h ^ p.conjugate)
  nlinarith only [hv, hm]

private theorem eulerTimeLpNormBound {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (μ : Measure α) (p : PParabolic.Exponent) (f : α → E)
    (hf : MemLp f p.q μ) (B : ℝ)
    (hB : (∫ x, ‖f x‖ ^ p.val ∂μ) ≤ B) :
    ‖hf.toLp f‖ ≤ B ^ (1 / p.val) := by
  rw [Lp.norm_toLp, toReal_eLpNorm]
  change lpNorm f (.ofReal p.val) μ ≤ B ^ (1 / p.val)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp [p.pos.not_ge])
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal p.pos.le]
  simpa only [one_div] using Real.rpow_le_rpow
    (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    hB (div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) p.pos.le)


private theorem eulerSourceBarGraphNormBound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (B : ℝ)
    (hB : (∑ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * ‖u k.succ‖ ^ p.val) ≤ B) :
    ∃ hf : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T),
      ‖hf.toLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val)‖ ≤ B ^ (1 / p.val) := by
  let hf := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceBarGraphMemLp d N hN u
  refine ⟨hf, eulerTimeLpNormBound _ p _ hf B ?_⟩
  rw [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceBarGraphIntegral d N hN u]
  exact hB

private theorem eulerSourceHatGraphNormBound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (B : ℝ)
    (hB : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ B) :
    ∃ hf : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
        PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T),
      ‖hf.toLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
        PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))‖ ≤
        B ^ (1 / p.val) := by
  let hf := PParabolic.Existence.Internal.Evolution.memLp_affineProfile d.T_pos hN u p.q
  exact ⟨hf, eulerTimeLpNormBound _ p _ hf B hB⟩

private theorem eulerSectionNormPowerIntegrable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (p : PParabolic.Exponent) (f : α × β → ℝ)
    (hf : MemLp f p.q (μ.prod ν)) :
    Integrable (fun t => (eLpNorm (fun x => f (x,t)) p.q μ).toReal ^ p.val) ν := by
  have hpow := hf.norm_rpow (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
  have hprod : Integrable (fun y : α × β => ‖f y‖ ^ p.val) (μ.prod ν) := by
    apply memLp_one_iff_integrable.mp
    simpa only [PParabolic.Exponent.q_toReal] using hpow
  have houter : Integrable (fun t => ∫ x, ‖f (x,t)‖ ^ p.val ∂μ) ν := by
    refine hprod.integral_norm_prod_right.congr ?_
    filter_upwards [] with t
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  apply houter.congr
  filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p hf] with t ht
  have hnorm : (eLpNorm (fun x => f (x,t)) p.q μ).toReal =
      (∫ x, ‖f (x,t)‖ ^ p.val ∂μ) ^ (1 / p.val) := by
    rw [toReal_eLpNorm]
    change lpNorm (fun x => f (x,t)) (.ofReal p.val) μ = _
    rw [lpNorm_eq_integral_norm_rpow_toReal (by simp [p.pos.not_ge])
      ENNReal.ofReal_ne_top ht.aestronglyMeasurable, ENNReal.toReal_ofReal p.pos.le, one_div]
  rw [hnorm, one_div, Real.rpow_inv_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    p.pos.ne']


private theorem eulerIntegrateSplitLoad {μ : Measure ℝ} [IsFiniteMeasure μ]
    (s : Set ℝ) (L Q H : ℝ → ℝ) (A C τ : ℝ) (hC : 0 ≤ C)
    (hL : Integrable L (μ.restrict s)) (hQ : Integrable Q μ) (hH : Integrable H μ)
    (hY : ∀ᵐ t ∂μ, L t ≤ A + C * (Q t + H t))
    (hconst : (∫ _ in s, A ∂μ) = τ * A) :
    (∫ t in s, L t ∂μ) ≤ τ * A + C * ∫ t in s, (1 + Q t + H t) ∂μ := by
  have hsum : Integrable (fun t => (1 : ℝ) + Q t + H t) μ :=
    ((integrable_const 1).add hQ).add hH
  have hR := (integrable_const A).add (hsum.const_mul C)
  have hm := integral_mono_ae hL (hR.mono_measure Measure.restrict_le_self)
    (ae_restrict_of_ae (hY.mono fun t ht => by
      have hs : Q t + H t ≤ 1 + Q t + H t := by linarith
      exact ht.trans (add_le_add (le_refl A) (mul_le_mul_of_nonneg_left hs hC))))
  simp only [Pi.add_apply] at hm
  rw [integral_add (integrable_const _) ((hsum.const_mul C).mono_measure Measure.restrict_le_self),
    integral_const_mul, hconst] at hm
  exact hm

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceLoadAbsorptionSplitCell {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (cp : ℝ) (hcp : 0 < cp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : d.V) (N : ℕ) (hN : 1 ≤ N) (k : Fin N),
      (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        ∫ x, (|d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)) *
          |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D
        ∂PParabolic.FunctionSpaces.timeMeasure d.T) ≤
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * (cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val) + C *
        (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
          (1 + (eLpNorm (fun x => d.q (x,t)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate +
            (eLpNorm (fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t))
              p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate) ∂PParabolic.FunctionSpaces.timeMeasure d.T) := by
  obtain ⟨C, hC, hY⟩ := Wiener.Resolutivity.Obstacle.eulerSourceLoadAbsorptionSplit d cp hcp
  refine ⟨C, hC, ?_⟩
  intro v N hN k
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hq : MemLp (fun y : PParabolic.Space n × ℝ => d.q y) p.dual.q
      ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)) :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct_memLp d).mono_exponent le_top
  have hh : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d) p.dual.q
      ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)) :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d).mono_exponent le_top
  have hqi := Wiener.Resolutivity.Obstacle.eulerSectionNormPowerIntegrable p.dual _ hq
  have hhi := Wiener.Resolutivity.Obstacle.eulerSectionNormPowerIntegrable p.dual _ hh
  let Q := fun t : ℝ => (eLpNorm (fun x => d.q (x,t)) p.dual.q
    (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate
  let H := fun t : ℝ => (eLpNorm (fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)) p.dual.q
    (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate
  have hL := (Wiener.Resolutivity.Obstacle.eulerLoadTimesIntegrable d v).mono_measure
    (Measure.restrict_le_self (s := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k))
  apply Wiener.Resolutivity.Obstacle.eulerIntegrateSplitLoad (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k)
    (fun t => ∫ x, (|d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)) *
      |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D)
    Q H (cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val) C
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) hC hL hqi hhi
  · exact hY v
  · exact Wiener.Resolutivity.Obstacle.eulerCellIntegral_const d N hN k _

private theorem eulerUniformLoadAbsorption {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (center : PParabolic.Space n) (radius cp : ℝ) (hcp : 0 < cp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : PParabolic.ShiftedObstacleData n p), d.center = center → d.radius = radius →
      ∀ v : d.V, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (∫ x, (|d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)) *
        |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ≤
      cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val +
      ((p.val * (cp / 2)) ^ (-p.conjugate / p.val) / p.conjugate) *
        (C * (eLpNorm (fun x => |d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t))
          p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal) ^ p.conjugate := by
  obtain ⟨C, hC, hP⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformGraphPoincare hn p center radius
  refine ⟨C, hC, ?_⟩
  intro d hc hr v
  filter_upwards [eulerLoadHolder d v] with t ht
  let L := (eLpNorm (fun x => |d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t))
    p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hpq : p.val.HolderConjugate p.conjugate := Real.HolderConjugate.conjExponent p.one_lt
  have hbase := mul_le_mul_of_nonneg_left (hP d hc hr v) hL
  have hy := PParabolic.Analysis.Internal.young_epsilon_reciprocal_power p.val p.conjugate (cp / 2)
    ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ (C * L) hpq (by linarith)
    (norm_nonneg _) (mul_nonneg hC hL)
  have he : L * (C * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖) =
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ * (C * L) := by ring
  rw [he] at hbase
  exact ht.trans (hbase.trans hy)

private theorem eulerUniformSourceLoadAbsorptionSplit {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (center : PParabolic.Space n) (radius cp : ℝ) (hcp : 0 < cp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : PParabolic.ShiftedObstacleData n p), d.center = center → d.radius = radius → ∀ v : d.V, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (∫ x, (|d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)) *
        |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ≤
      cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val + C *
        ((eLpNorm (fun x => d.q (x,t)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate +
         (eLpNorm (fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t))
           p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate) := by
  have hprovider := eulerUniformLoadAbsorption hn p center radius cp hcp
  obtain ⟨C, hC, hload⟩ := hprovider
  let A : ℝ := (p.val * (cp / 2)) ^ (-p.conjugate / p.val) / p.conjugate
  have hp : 0 < p.conjugate := div_pos p.pos (sub_pos.mpr p.one_lt)
  have hA : 0 ≤ A := div_nonneg (Real.rpow_nonneg
    (mul_nonneg p.pos.le (div_nonneg hcp.le (by norm_num))) _) hp.le
  refine ⟨A * C ^ p.conjugate * (2 : ℝ) ^ p.conjugate, by positivity, ?_⟩
  intro d hc hr v
  filter_upwards [hload d hc hr v, eulerSourceLoadNormSplit d] with t hv hs
  let q := (eLpNorm (fun x => d.q (x,t)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal
  let h := (eLpNorm (fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t))
    p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal
  let z := (eLpNorm (fun x => |d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t))
    p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal
  have hz : 0 ≤ z := ENNReal.toReal_nonneg
  have hq : 0 ≤ q := ENNReal.toReal_nonneg
  have hh : 0 ≤ h := ENNReal.toReal_nonneg
  have hs' : z ≤ q + h := hs
  have hpow : (C * z) ^ p.conjugate ≤ C ^ p.conjugate *
      ((2 : ℝ) ^ p.conjugate * (q ^ p.conjugate + h ^ p.conjugate)) := by
    calc
      _ ≤ (C * (q + h)) ^ p.conjugate :=
        Real.rpow_le_rpow (mul_nonneg hC hz) (mul_le_mul_of_nonneg_left hs' hC) hp.le
      _ = C ^ p.conjugate * (q + h) ^ p.conjugate := Real.mul_rpow hC (add_nonneg hq hh)
      _ ≤ _ := mul_le_mul_of_nonneg_left (eulerRpowSum p.conjugate q h hp hq hh)
        (Real.rpow_nonneg hC _)
  have hm := mul_le_mul_of_nonneg_left hpow hA
  change _ ≤ cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val + A * (C * z) ^ p.conjugate at hv
  change _ ≤ cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val +
    A * C ^ p.conjugate * (2 : ℝ) ^ p.conjugate * (q ^ p.conjugate + h ^ p.conjugate)
  nlinarith only [hv, hm]


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformSourceLoadAbsorptionSplitCell {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (center : PParabolic.Space n) (radius cp : ℝ) (hcp : 0 < cp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : PParabolic.ShiftedObstacleData n p), d.center = center → d.radius = radius → ∀ (v : d.V) (N : ℕ) (hN : 1 ≤ N) (k : Fin N),
      (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
        ∫ x, (|d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)) *
          |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D
        ∂PParabolic.FunctionSpaces.timeMeasure d.T) ≤
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * (cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val) + C *
        (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
          (1 + (eLpNorm (fun x => d.q (x,t)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate +
            (eLpNorm (fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t))
              p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate) ∂PParabolic.FunctionSpaces.timeMeasure d.T) := by
  have hprovider := Wiener.Resolutivity.Obstacle.eulerUniformSourceLoadAbsorptionSplit hn p center radius cp hcp
  obtain ⟨C, hC, hY⟩ := hprovider
  refine ⟨C, hC, ?_⟩
  intro d hc hr v N hN k
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hq : MemLp (fun y : PParabolic.Space n × ℝ => d.q y) p.dual.q
      ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)) :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct_memLp d).mono_exponent le_top
  have hh : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d) p.dual.q
      ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)) :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d).mono_exponent le_top
  have hqi := Wiener.Resolutivity.Obstacle.eulerSectionNormPowerIntegrable p.dual _ hq
  have hhi := Wiener.Resolutivity.Obstacle.eulerSectionNormPowerIntegrable p.dual _ hh
  let Q := fun t : ℝ => (eLpNorm (fun x => d.q (x,t)) p.dual.q
    (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate
  let H := fun t : ℝ => (eLpNorm (fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)) p.dual.q
    (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate
  have hL := (Wiener.Resolutivity.Obstacle.eulerLoadTimesIntegrable d v).mono_measure
    (Measure.restrict_le_self (s := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k))
  apply Wiener.Resolutivity.Obstacle.eulerIntegrateSplitLoad (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k)
    (fun t => ∫ x, (|d.q (x,t)| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)) *
      |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D)
    Q H (cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val) C
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) hC hL hqi hhi
  · exact hY d hc hr v
  · exact Wiener.Resolutivity.Obstacle.eulerCellIntegral_const d N hN k _

end Wiener.Resolutivity.Obstacle

end
