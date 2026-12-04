/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.API.DirichletValueEmbedding
import PParabolic.Analysis.MeasureTheory.LpDualPairing
import PParabolic.Analysis.MeasureTheory.LpPowerLimits

/-! Terminal time pairings for global zero-trace profiles. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace PParabolic.FunctionSpaces.Evolution

/-- For a pair of global zero-trace Dirichlet profiles in `Lᵖ`, the
weighted value-space inner product is integrable on `(T, 2 * T]` for
every `T ≥ 1`, and its integral tends to zero as `T → ∞`. The weight
may have either sign and has absolute value at most `1/T` on the
window. -/
theorem tendsto_weighted_inner_integral_terminal_zero
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    {D : Set (Space n)} (hDopen : IsOpen D) (hDbdd : Bornology.IsBounded D)
    (f g : ℝ → FunctionSpaces.DirichletSpace hn p hDopen hDbdd)
    (hf : MemLp f p.q volume) (hg : MemLp g p.q volume)
    (ζ' : ℝ → ℝ → ℝ)
    (hζmeas : ∀ T, Measurable (ζ' T))
    (hζbound : ∀ T, 1 ≤ T → ∀ t ∈ Ioc T (2 * T), |ζ' T t| ≤ T⁻¹) :
    let hEnergy : IsEnergyExponent n p := by
      unfold IsEnergyExponent
      have hnreal : 2 ≤ (n : ℝ) := by exact_mod_cast hn
      have hden : 0 < (n : ℝ) + 2 := by linarith
      have hfrac : 2 * (n : ℝ) / ((n : ℝ) + 2) < 2 := by
        apply (div_lt_iff₀ hden).2
        nlinarith
      exact hfrac.trans hp
    let J : FunctionSpaces.DirichletSpace hn p hDopen hDbdd →L[ℝ]
      FunctionSpaces.ValueLp D :=
        PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap hEnergy
    (∀ T, 1 ≤ T → Integrable
      (fun t => ζ' T t * inner ℝ (J (f t)) (J (g t)))
      (volume.restrict (Ioc T (2 * T)))) ∧
    Tendsto (fun T => ∫ t, ζ' T t * inner ℝ
      (J (f t)) (J (g t))
      ∂volume.restrict (Ioc T (2 * T))) atTop (𝓝 0) := by
  let J : FunctionSpaces.DirichletSpace hn p hDopen hDbdd →L[ℝ]
      FunctionSpaces.ValueLp D :=
    PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap
      (show IsEnergyExponent n p from by
        unfold IsEnergyExponent
        simpa only [Exponent.q_toReal] using
          (PParabolic.energy_exponent_of_two_lt (n := n) (q := p.q)
            (by simpa only [Exponent.q_toReal] using hp)))
  have htailf := PParabolic.tendsto_eLpNorm_restrict_Ioi_atTop_zero f hf
  have htailg := PParabolic.tendsto_eLpNorm_restrict_Ioi_atTop_zero g hg
  have htailfReal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htailf
  have htailgReal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htailg
  let B : ℝ → ℝ := fun T => ‖J‖ ^ 2 *
    (eLpNorm f p.q (volume.restrict (Ioi T))).toReal *
    (eLpNorm g p.q (volume.restrict (Ioi T))).toReal
  have hB : Tendsto B atTop (𝓝 0) := by
    dsimp [B]
    simpa using (tendsto_const_nhds.mul htailfReal).mul htailgReal
  constructor
  · intro T hT
    have h := PParabolic.Analysis.abs_integral_weighted_inner_le_tail
      p hp J f g hf hg (ζ' T) (hζmeas T) T hT (hζbound T hT)
    exact h.1
  · apply Metric.tendsto_atTop.2
    intro ε hε
    have hBsmall : ∀ᶠ T in atTop, B T < ε := hB.eventually (Iio_mem_nhds hε)
    have hfinal : ∀ᶠ T in atTop,
        dist (∫ t, ζ' T t * inner ℝ (J (f t)) (J (g t))
          ∂volume.restrict (Ioc T (2 * T))) 0 < ε := by
      filter_upwards [eventually_ge_atTop (1 : ℝ), hBsmall] with T hT hsmall
      have hest := PParabolic.Analysis.abs_integral_weighted_inner_le_tail
        p hp J f g hf hg (ζ' T) (hζmeas T) T hT (hζbound T hT)
      have hcoef : T ^ (-2 / p.val) ≤ 1 := by
        rw [show -2 / p.val = -(2 / p.val) by ring, Real.rpow_neg (by linarith : 0 ≤ T)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hT (by positivity))
      have hbound :
          |∫ t, ζ' T t * inner ℝ (J (f t)) (J (g t))
            ∂volume.restrict (Ioc T (2 * T))| ≤ B T := by
        dsimp [B]
        calc
          _ ≤ ‖J‖ ^ 2 * (eLpNorm f p.q (volume.restrict (Ioi T))).toReal *
              (eLpNorm g p.q (volume.restrict (Ioi T))).toReal * T ^ (-2 / p.val) := hest.2
          _ ≤ ‖J‖ ^ 2 * (eLpNorm f p.q (volume.restrict (Ioi T))).toReal *
              (eLpNorm g p.q (volume.restrict (Ioi T))).toReal * 1 :=
            mul_le_mul_of_nonneg_left hcoef (by positivity)
          _ = _ := by ring
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt hbound hsmall
    exact Filter.eventually_atTop.1 hfinal

end PParabolic.FunctionSpaces.Evolution

end
