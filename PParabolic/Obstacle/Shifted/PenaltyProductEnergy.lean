/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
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

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158Module {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158Finite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (volume.restrict d.Q) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_finite d

/-- The L¹ product estimate for the tested penalized equations, for the fixed C data and
the same capped reaction and value representative used by penalty estimates. -/
private theorem cData_C12_step1_product_bound
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hPsource : ∀ (v : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P v (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (v.val t) x)
    (epsilon : ℕ → ℝ) (hepsilon : ∀ k, 0 < epsilon k)
    (hepsilon_zero : Tendsto epsilon atTop (𝓝 0))
    (u : ℕ → d.X)
    (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H)
    (hC7 : ∀ k, ContinuousOn (U k) (Set.Icc 0 d.T) ∧
      U k 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        U k t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u k) t) ∧
      (∀ (w : d.V) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, du k t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              d.T (u k) t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      (∀ w : d.X,
        (∫ t, du k t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          ∫ y, (inner ℝ
            (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d ((u k).val y.2) y.1))
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.val y.2) y.1) +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
              (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
              (P (u k) y - d.psiExtension y) * P w y)
            ∂volume.restrict d.Q =
          ∫ y, d.q y * P w y ∂volume.restrict d.Q))
    (hC9 : (∀ (v : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P v (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (v.val t) x) →
      ∀ k, 0 < epsilon k →
      (ContinuousOn (U k) (Set.Icc 0 d.T) ∧ U k 0 = 0 ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
          U k t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u k) t) ∧
        (∀ (w : d.V) (φ : ℝ → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo 0 d.T →
          (∫ t, du k t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
            -(∫ t, inner ℝ
              (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
                d.T (u k) t)
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
              deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
        (∀ w : d.X,
          (∫ t, du k t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
            ∫ y, (inner ℝ
              (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
                (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d ((u k).val y.2) y.1))
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.val y.2) y.1) +
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
                (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
                (P (u k) y - d.psiExtension y) * P w y)
              ∂volume.restrict d.Q =
            ∫ y, d.q y * P w y ∂volume.restrict d.Q)) →
      (∀ᵐ y ∂(volume.restrict d.Q),
        P (u k) y ≥ d.psiExtension y - epsilon k) ∧
      (∀ᵐ y ∂(volume.restrict d.Q),
        0 ≤ -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
          (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (P (u k) y - d.psiExtension y)) ∧
        -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
          (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (P (u k) y - d.psiExtension y)) ≤ max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 ∧
        -epsilon k * max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 ≤
          -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
            (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
            (P (u k) y - d.psiExtension y)) *
              (P (u k) y - d.psiExtension y) ∧
        -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
          (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (P (u k) y - d.psiExtension y)) *
              (P (u k) y - d.psiExtension y) ≤ 0)) :
    ∃ h₁ : Lp ℝ 1 (volume.restrict d.Q),
      (h₁ : PParabolic.Space n × ℝ → ℝ) =ᵐ[volume.restrict d.Q]
        (fun y => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
      ∃ g : ℕ → Lp ℝ 1 (volume.restrict d.Q),
        (∀ k, (g k : PParabolic.Space n × ℝ → ℝ) =ᵐ[volume.restrict d.Q]
          fun y =>
            -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
              (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
              (P (u k) y - d.psiExtension y)) *
                (P (u k) y - d.psiExtension y)) ∧
        (∀ k, ‖g k‖ ≤ epsilon k * ‖h₁‖) ∧
        Tendsto (fun k => ‖g k‖) atTop (𝓝 0) := by
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict d.Q
  let h : PParabolic.Space n × ℝ → ℝ := fun y => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0
  have hMeasure : μ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    change volume.restrict d.Q = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
    simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure] using PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d
  have hhInf : MemLp h ∞ μ := by
    change MemLp (max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d ·) 0) ∞ (volume.restrict d.Q)
    exact (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction_memLp d).1.pos_part
  have hhOne : MemLp h 1 μ := hhInf.mono_exponent (by norm_num)
  have hLimitNorm : Tendsto (fun k => epsilon k *
      ‖hhOne.toLp h‖) atTop (𝓝 0) := by
    simpa [mul_zero] using hepsilon_zero.mul_const ‖hhOne.toLp h‖
  let f (k : ℕ) : PParabolic.Space n × ℝ → ℝ := fun y =>
    -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k) h y
      (P (u k) y - d.psiExtension y)) *
        (P (u k) y - d.psiExtension y)
  have hBounds : ∀ k, ∀ᵐ y ∂μ,
      ‖f k y‖ ≤ epsilon k * ‖h y‖ := by
    intro k
    have hC9k := hC9 hPsource k (hepsilon k) (hC7 k)
    have hC9product : ∀ᵐ y ∂μ,
        0 ≤ -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k) h y
          (P (u k) y - d.psiExtension y)) ∧
        -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k) h y
          (P (u k) y - d.psiExtension y)) ≤ h y ∧
        -epsilon k * h y ≤ f k y ∧ f k y ≤ 0 := by
      simpa only [f] using hC9k.2
    filter_upwards [hC9product] with y hy
    have hlow : -epsilon k * h y ≤ f k y := hy.2.2.1
    have hupp : f k y ≤ 0 := hy.2.2.2
    have hnorm : ‖f k y‖ = -f k y := by
      rw [Real.norm_eq_abs, abs_of_nonpos hupp]
    calc
      ‖f k y‖ = -f k y := hnorm
      _ ≤ epsilon k * h y := by linarith
      _ = epsilon k * ‖h y‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  have hProductMem : ∀ k, MemLp (f k) 1 μ := by
    intro k
    have hPmeas : AEStronglyMeasurable (P (u k)) μ := by
      rw [hMeasure]
      exact Lp.aestronglyMeasurable (P (u k))
    have hPsimeas : AEStronglyMeasurable d.psiExtension μ :=
      d.psiExtension_smooth.continuous.aestronglyMeasurable
    have hDiff : AEStronglyMeasurable
        (fun y => P (u k) y - d.psiExtension y) μ := hPmeas.sub hPsimeas
    have hCapContinuous : Continuous
        (fun s : ℝ => min (max (-s) 0 / epsilon k) 1) := by
      exact ((continuous_neg.max continuous_const).div_const (epsilon k)).min
        continuous_const
    have hCap : AEStronglyMeasurable
        (fun y => min (max (-(P (u k) y - d.psiExtension y)) 0 /
          epsilon k) 1) μ := hCapContinuous.comp_aestronglyMeasurable hDiff
    have hReaction : AEStronglyMeasurable
        (fun y => -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k) h y
          (P (u k) y - d.psiExtension y))) μ := by
      have hformula :
          (fun y => -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k) h y
            (P (u k) y - d.psiExtension y))) =
          (fun y => h y * min (max (-(P (u k) y - d.psiExtension y)) 0 /
            epsilon k) 1) := by
        funext y
        calc
          -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k) h y
              (P (u k) y - d.psiExtension y)) =
              -(-h y * min (max (-(P (u k) y - d.psiExtension y)) 0 /
                epsilon k) 1) := by
                  exact congrArg Neg.neg
                    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta_eq_source (epsilon k) h y
                      (P (u k) y - d.psiExtension y))
          _ = h y * min (max (-(P (u k) y - d.psiExtension y)) 0 /
                epsilon k) 1 := by ring
      rw [hformula]
      have hhAesm : AEStronglyMeasurable h μ := by
        exact (continuous_id.max continuous_const).comp_aestronglyMeasurable
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction_aestronglyMeasurable d)
      exact hhAesm.mul hCap
    have hfMeas : AEStronglyMeasurable (f k) μ := by
      exact hReaction.mul hDiff
    exact MemLp.of_le_mul hhOne hfMeas (hBounds k)
  have hNormBound : ∀ k,
      ‖(hProductMem k).toLp (f k)‖ ≤ epsilon k * ‖hhOne.toLp h‖ := by
    intro k
    have hENorm := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hProductMem k).aestronglyMeasurable (hBounds k) (1 : ℝ≥0∞)
    have hfinite : ENNReal.ofReal (epsilon k) * eLpNorm h 1 μ ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hhOne.eLpNorm_ne_top
    have hreal := ENNReal.toReal_mono hfinite hENorm
    rw [Lp.norm_toLp, Lp.norm_toLp]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hepsilon k).le] at hreal
    exact hreal
  refine ⟨hhOne.toLp h, hhOne.coeFn_toLp, fun k => (hProductMem k).toLp (f k),
    ?_, hNormBound, ?_⟩
  · intro k
    exact (hProductMem k).coeFn_toLp
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      hLimitNorm (fun _ => norm_nonneg _) hNormBound

end Wiener.Resolutivity.Obstacle

end
