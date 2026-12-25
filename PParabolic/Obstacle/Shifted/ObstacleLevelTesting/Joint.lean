/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import PParabolic.Analysis.Exponent
import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates
import PParabolic.FunctionSpaces.ParabolicSobolev.SourceGraph
import Mathlib.Analysis.Normed.Module.Basic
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

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9JointModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

private theorem c9Joint_ae_product_to_cylinder {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) {f g : PParabolic.Space n × ℝ → ℝ}
    (h : f =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] g) :
    f =ᵐ[volume.restrict d.Q] g := by
  rw [PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
  exact h

private theorem c9Joint_cap_product_bounds {epsilon h s : ℝ}
    (he : 0 < epsilon) (hh : 0 ≤ h) (hs : -epsilon ≤ s) :
    let reaction := h * min (max (-s) 0 / epsilon) 1
    0 ≤ reaction ∧ reaction ≤ h ∧
      -epsilon * h ≤ reaction * s ∧ reaction * s ≤ 0 := by
  dsimp only
  by_cases hs0 : 0 ≤ s
  · have hreac : h * min (max (-s) 0 / epsilon) 1 = 0 := by
      simp [max_eq_right (by linarith : -s ≤ 0)]
    rw [hreac]
    refine ⟨by norm_num, hh, ?_, by norm_num⟩
    have hnonneg : 0 ≤ epsilon * h := mul_nonneg he.le hh
    linarith
  · have hsneg : s < 0 := lt_of_not_ge hs0
    have hneg : 0 ≤ -s := le_of_lt (neg_pos.mpr hsneg)
    have hratio : -s / epsilon ≤ 1 := by
      apply (div_le_one he).2
      linarith
    have hratio0 : 0 ≤ -s / epsilon := div_nonneg hneg he.le
    have hreaction : h * min (max (-s) 0 / epsilon) 1 = h * (-s / epsilon) := by
      rw [max_eq_left hneg, min_eq_left hratio]
    rw [hreaction]
    constructor
    · exact mul_nonneg hh hratio0
    · constructor
      · exact mul_le_of_le_one_right hh (by simpa using hratio)
      · constructor
        · have hsSq : s ^ 2 ≤ epsilon ^ 2 := by nlinarith [sq_nonneg (s + epsilon)]
          have hsqdiv : s ^ 2 / epsilon ≤ epsilon := by
            apply (div_le_iff₀ he).2
            nlinarith [hsSq]
          have hmul : h * (s ^ 2 / epsilon) ≤ h * epsilon :=
            mul_le_mul_of_nonneg_left hsqdiv hh
          have hlow : -(epsilon * h) ≤ -(h * (s ^ 2 / epsilon)) := by
            nlinarith [hmul]
          calc
            -epsilon * h ≤ -(h * (s ^ 2 / epsilon)) := by nlinarith [hlow]
            _ = h * (-s / epsilon) * s := by field_simp [ne_of_gt he]
        · have hprod : h * (-s / epsilon) * s ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hh hratio0) (le_of_lt hsneg)
          exact hprod

private theorem c9Joint_cap_beta_bounds {α : Type*} {epsilon : ℝ}
    (he : 0 < epsilon) (h : α → ℝ) (x : α) (s : ℝ)
    (hh : 0 ≤ h x) (hs : -epsilon ≤ s) :
    0 ≤ -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h x s) ∧
      -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h x s) ≤ h x ∧
      -epsilon * h x ≤ -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h x s) * s ∧
      -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h x s) * s ≤ 0 := by
  have hReaction : -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h x s) =
      h x * min (max (-s) 0 / epsilon) 1 := by
    rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta_eq_source]
    ring
  rcases c9Joint_cap_product_bounds he hh hs with ⟨h0, h1, h2, h3⟩
  exact ⟨by simpa only [hReaction] using h0,
    by simpa only [hReaction] using h1,
    by simpa only [hReaction] using h2,
    by simpa only [hReaction] using h3⟩

/-- The obstacle equation with jointly represented value and gradient maps,
assuming the path, value, and localized-energy clauses of the barrier
construction (`hStep1`). -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_capped_penalty_step2_joint
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (_hP : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x)
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (_hG : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val t) x)
    (u : d.X)
    (hStep1 : ∃ v : d.X, ∃ V : ℝ → d.H,
      ContinuousOn V (Set.Icc 0 d.T) ∧
      V 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        V t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T v t) ∧
      (∀ᵐ y ∂volume.restrict d.Q,
        P v y = max (d.psiExtension y - P u y - epsilon) 0) ∧
      (∀ t, 0 ≤ t → t ≤ d.T →
        (1 / 2 : ℝ) * ‖V t‖ ^ 2 +
            ∫ y in (d.D ×ˢ Set.Ioo 0 t),
              if P v y > 0 then
                inner ℝ
                  (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
                      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y) -
                    PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y))
                  (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - G u y)
              else 0 ∂volume =
          ∫ y in (d.D ×ˢ Set.Ioo 0 t),
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y -
              max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y ∂volume ∧
          ∫ y in (d.D ×ˢ Set.Ioo 0 t),
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y -
              max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y ∂volume ≤ 0)) :
    (∀ᵐ y ∂(volume.restrict d.Q),
      P u y ≥ d.psiExtension y - epsilon) ∧
      (∀ᵐ y ∂(volume.restrict d.Q),
        0 ≤ -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
          (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (P u y - d.psiExtension y)) ∧
        -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
          (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (P u y - d.psiExtension y)) ≤
            max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 ∧
        -epsilon * max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 ≤
          -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
            (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
            (P u y - d.psiExtension y)) * (P u y - d.psiExtension y) ∧
        -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
          (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (P u y - d.psiExtension y)) * (P u y - d.psiExtension y) ≤ 0) := by
  obtain ⟨v, V, _hVcont, _hV0, hVtime, hVvalue, hStep1Energy⟩ := hStep1
  have hδsing : p.val ≤ 2 → 0 < d.delta := by
    intro hp
    have hrange := d.delta_range
    rw [if_pos hp] at hrange
    exact hrange.1
  have hδdeg : 2 < p.val → d.delta = 0 := by
    intro hp
    have hrange := d.delta_range
    rw [if_neg (not_le_of_gt hp)] at hrange
    exact hrange
  have hEnergyNonneg : ∀ t, 0 ≤ t → t ≤ d.T →
      0 ≤ ∫ y in (d.D ×ˢ Set.Ioo 0 t),
        if P v y > 0 then
          inner ℝ
            (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
                (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y) -
              PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y))
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - G u y)
        else 0 ∂volume := by
    intro t ht0 htT
    apply integral_nonneg_of_ae
    let Qt : Set (PParabolic.Space n × ℝ) := d.D ×ˢ Set.Ioo 0 t
    have hQt : MeasurableSet Qt := by
      dsimp [Qt]
      exact (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius).measurableSet.prod measurableSet_Ioo
    have hmem : ∀ᵐ y ∂(volume.restrict Qt), y ∈ Qt := self_mem_ae_restrict hQt
    filter_upwards [hmem] with y hy
    have hyQ : y ∈ d.Q := by
      change y.1 ∈ d.D ∧ y.2 ∈ Set.Ioo 0 d.T
      change y.1 ∈ d.D ∧ y.2 ∈ Set.Ioo 0 t at hy
      exact ⟨hy.1, ⟨hy.2.1, lt_of_lt_of_le hy.2.2 htT⟩⟩
    by_cases hv : P v y > 0
    · rw [if_pos hv]
      by_cases heq : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y = G u y
      · have hzero : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - G u y = 0 := sub_eq_zero.mpr heq
        simp [hzero]
      · have hmono := (PParabolic.Existence.Internal.shiftedFlux_strict_mono d.dimension_pos p d.delta
          hδsing hδdeg (d.aExtension y) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y) (G u y) heq)
        have hmono0 : 0 ≤ inner ℝ
            (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y) -
              PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y))
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - G u y) := by
          change 0 ≤ inner ℝ
            (PParabolic.Existence.Internal.shiftedFlux p d.delta (fun _ : Unit => d.aExtension y) ()
                (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y) -
              PParabolic.Existence.Internal.shiftedFlux p d.delta (fun _ : Unit => d.aExtension y) () (G u y)) _
          exact hmono.le
        change 0 ≤ inner ℝ
          (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y) -
            PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y))
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - G u y)
        exact hmono0
    · rw [if_neg hv]
      norm_num
  have hVzero : ∀ t, 0 ≤ t → t ≤ d.T → V t = 0 := by
    intro t ht0 htT
    rcases hStep1Energy t ht0 htT with ⟨hidentity, hrhs⟩
    have henergy := hEnergyNonneg t ht0 htT
    have hnorm : ‖V t‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖V t‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  have htimeValueZero :
      (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T v : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] 0 := by
    have hmem : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, t ∈ Set.Ioo 0 d.T :=
      self_mem_ae_restrict measurableSet_Ioo
    filter_upwards [hVtime, hmem] with t hv htI
    calc
      _ = V t := hv.symm
      _ = 0 := hVzero t (by linarith [htI.1]) (by linarith [htI.2])
  have hvZeroX : v = 0 := by
    apply (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_spec p hD d.T).1
    have hzeroPath :
        (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T (0 : d.X) : ℝ → d.H) =ᵐ[
          PParabolic.FunctionSpaces.timeMeasure d.T] 0 := by
      rw [ContinuousLinearMap.map_zero]
      exact (Lp.coeFn_zero d.H p.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    have htimeEq := htimeValueZero.trans hzeroPath.symm
    exact Lp.ext htimeEq
  have hPVzero : P v = 0 := by rw [hvZeroX]; exact P.map_zero
  have hPVzeroAE : (P v : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] 0 := by
    rw [hPVzero]
    exact Lp.coeFn_zero ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
  have hPVzeroQ : (P v : PParabolic.Space n × ℝ → ℝ) =ᵐ[volume.restrict d.Q] 0 :=
    Wiener.Resolutivity.Obstacle.c9Joint_ae_product_to_cylinder d hPVzeroAE
  have hbarrier : ∀ᵐ y ∂(volume.restrict d.Q),
      P u y ≥ d.psiExtension y - epsilon := by
    filter_upwards [hVvalue, hPVzeroQ] with y hy hv
    have hmax : max (d.psiExtension y - P u y - epsilon) 0 = 0 := by
      calc
        _ = P v y := hy.symm
        _ = 0 := by simpa using hv
    have hle : d.psiExtension y - P u y - epsilon ≤ 0 := by
      calc
        _ ≤ max (d.psiExtension y - P u y - epsilon) 0 := le_max_left _ _
        _ = 0 := hmax
    linarith
  constructor
  · exact hbarrier
  · filter_upwards [hbarrier] with y hy
    have hh' : 0 ≤ max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 := le_max_right _ _
    have hs : -epsilon ≤ P u y - d.psiExtension y := by linarith
    exact Wiener.Resolutivity.Obstacle.c9Joint_cap_beta_bounds he
      (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
      (P u y - d.psiExtension y) hh' hs

/-- The joint-map version has the output proposition required by the obstacle
equation theorem. -/
private theorem cData_capped_penalty_step2_joint_output_eq
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : d.X) :
    ((∀ᵐ y ∂(volume.restrict d.Q),
      P u y ≥ d.psiExtension y - epsilon) ∧
      (∀ᵐ y ∂(volume.restrict d.Q),
        0 ≤ -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
          (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (P u y - d.psiExtension y)) ∧
        -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
          (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (P u y - d.psiExtension y)) ≤
            max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 ∧
        -epsilon * max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 ≤
          -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
            (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
            (P u y - d.psiExtension y)) * (P u y - d.psiExtension y) ∧
        -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
          (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (P u y - d.psiExtension y)) * (P u y - d.psiExtension y) ≤ 0)) =
    ((∀ᵐ y ∂(volume.restrict d.Q),
      P u y ≥ d.psiExtension y - epsilon) ∧
      (∀ᵐ y ∂(volume.restrict d.Q),
        0 ≤ -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
          (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (P u y - d.psiExtension y)) ∧
        -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
          (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (P u y - d.psiExtension y)) ≤
            max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 ∧
        -epsilon * max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 ≤
          -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
            (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
            (P u y - d.psiExtension y)) * (P u y - d.psiExtension y) ∧
        -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
          (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (P u y - d.psiExtension y)) * (P u y - d.psiExtension y) ≤ 0)) := rfl

end Wiener.Resolutivity.Obstacle
end
