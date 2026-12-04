/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.FunctionSpaces.Sobolev.ZeroTracePoincare
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses

import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! An L² bound for supported smooth spatial slices by their Lᵖ gradient. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology ContDiff


namespace PParabolic.FunctionSpaces.Internal

set_option linter.style.haveILetI false in
/-- AKP: zero-trace
Poincare followed by finite-volume embedding gives one spatial `L²` bound for
all compactly supported smooth slices on a fixed reference domain. -/
theorem exists_smooth_slice_L2_le_gradient
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) :
    ∃ C_D : ℝ, 0 ≤ C_D ∧
      ∀ (φ : PParabolic.Space n → ℝ)
        (_hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (_hcφ : HasCompactSupport φ)
        (_hsφ : tsupport φ ⊆ D.carrier),
        (eLpNorm φ 2 (PParabolic.FunctionSpaces.spatialMeasure D.carrier)).toReal ≤
          C_D * (eLpNorm (fun x => PParabolic.HilbertVec.ofVec
            (fun i => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)))
            p.q (PParabolic.FunctionSpaces.spatialMeasure D.carrier)).toReal := by
  classical
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨C₀, hC₀, hPoincare⟩ :=
    PParabolic.FunctionSpaces.W10pFunction.Internal.exists_zeroTrace_poincare_constant
      D.geometry.1 D.geometry.2.2.1 p
  let μ : Measure (PParabolic.Space n) :=
    PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let r : ℝ := 1 / 2 - 1 / p.val
  have hr : 0 < r := by
    dsimp [r]
    have hp0 : 0 < p.val := lt_trans zero_lt_two hp
    have hinv : 1 / p.val < 1 / 2 := one_div_lt_one_div_of_lt zero_lt_two hp
    linarith
  let C_D : ℝ := C₀ * (μ Set.univ).toReal ^ r
  have hCD : 0 ≤ C_D := by
    dsimp [C_D]
    positivity
  refine ⟨C_D, hCD, ?_⟩
  intro φ _hφ _hcφ _hsφ
  let u : PParabolic.FunctionSpaces.W10pFunction D.carrier p.q :=
    { toW1pFunction :=
        { toFun := φ
          grad := fun x i =>
            (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)
          memLp := (_hφ.continuous.memLp_of_hasCompactSupport _hcφ).restrict D.carrier
          gradMemLp := fun i =>
            (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient
              (D := D.carrier) p _hφ _hcφ).eval_piLp i
          hasWeakGradient :=
            PParabolic.FunctionSpaces.Internal.hasWeakGradientOn_supportedSmooth
              _hφ _hcφ _hsφ }
      approx := fun _ => φ
      approx_smooth := fun _ => _hφ
      approx_hasCompactSupport := fun _ => _hcφ
      approx_support_subset := fun _ => _hsφ
      tendsto_approx := by
        simpa only [sub_self, eLpNorm_zero'] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
      tendsto_approx_grad := fun _ => by
        simpa only [sub_self, eLpNorm_zero'] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0)) }
  letI : IsFiniteMeasure μ := by
    dsimp [μ, PParabolic.FunctionSpaces.spatialMeasure]
    exact isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  have hμfinite : μ Set.univ < ⊤ := measure_lt_top μ Set.univ
  have hμreal : μ Set.univ ≠ ⊤ := ne_of_lt hμfinite
  have hφLp : MemLp φ p.q μ := u.toW1pFunction.memLp
  have hP := hPoincare u
  have hP' : (eLpNorm φ p.q μ).toReal ≤
      C₀ * (eLpNorm (fun x => PParabolic.HilbertVec.ofVec
        (fun i => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)))
        p.q μ).toReal := by
    simpa only [u, μ, PParabolic.FunctionSpaces.spatialMeasure] using hP
  have hExp : (2 : ℝ≥0∞) ≤ p.q := by
    have hpENN : (2 : ℝ≥0∞) < p.q := by
      rw [PParabolic.Exponent.q]
      exact ENNReal.ofNat_lt_ofReal.2 hp
    exact hpENN.le
  have hEmbed := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := μ) (f := φ) hExp hφLp.aestronglyMeasurable
  have hLp2 : MemLp φ 2 μ := hφLp.mono_exponent hExp
  have hRpowFinite : (μ Set.univ) ^
      (1 / (2 : ℝ≥0∞).toReal - 1 / p.q.toReal) < ⊤ := by
    apply ENNReal.rpow_lt_top_of_nonneg
    · have hinv : 1 / p.val ≤ 1 / 2 :=
        one_div_le_one_div_of_le zero_lt_two hp.le
      rw [PParabolic.Exponent.q_toReal]
      have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [htwo]
      linarith
    · exact hμreal
  have hEmbedReal : (eLpNorm φ 2 μ).toReal ≤
      (eLpNorm φ p.q μ).toReal * (μ Set.univ).toReal ^ r := by
    have hRhsFinite : eLpNorm φ p.q μ *
        (μ Set.univ) ^ (1 / (2 : ℝ≥0∞).toReal - 1 / p.q.toReal) ≠ ⊤ :=
      ENNReal.mul_ne_top hφLp.eLpNorm_ne_top hRpowFinite.ne
    have htoReal := ENNReal.toReal_mono hRhsFinite hEmbed
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      PParabolic.Exponent.q_toReal] at htoReal
    norm_num [r] at htoReal ⊢
    exact htoReal
  calc
    (eLpNorm φ 2 μ).toReal ≤
        (eLpNorm φ p.q μ).toReal * (μ Set.univ).toReal ^ r := hEmbedReal
    _ ≤ C₀ * (eLpNorm (fun x => PParabolic.HilbertVec.ofVec
          (fun i => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)))
          p.q μ).toReal * (μ Set.univ).toReal ^ r := by
      exact mul_le_mul_of_nonneg_right hP' (Real.rpow_nonneg (ENNReal.toReal_nonneg) _)
    _ = C_D * (eLpNorm (fun x => PParabolic.HilbertVec.ofVec
          (fun i => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)))
          p.q μ).toReal := by
      dsimp [C_D]
      ring

end PParabolic.FunctionSpaces.Internal

end
