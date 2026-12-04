/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Operator.Euler.Equation
public import PParabolic.FunctionSpaces.TimeDependent.KernelConvolution

import PParabolic.Equation.Operator.Euler.FluxPairing
import PParabolic.Analysis.ConjugateExponent
import PParabolic.Equation.Evolution.FluxProductBounds
import PParabolic.FunctionSpaces.TimeDependent.TimeConvolution.ProductLp

/-! Flux pairings with twice-smoothed gradient fields.-/

public section

open MeasureTheory
open scoped ENNReal

namespace PParabolic.Equation.LocalEnergy.Weak

/-- Hölder, the flux norm
power identity, and two joint convolution contractions bound the full-line
flux pairing when its flux and convolution input are the same field.-/
theorem integral_pFlux_inner_double_timeConvolution_smul_le
    {n : ℕ} (D : Set (Space n)) (p : Exponent) (κ : ℝ → ℝ)
    (hκc : Continuous κ) (hκs : HasCompactSupport κ)
    (hκnonneg : ∀ s, 0 ≤ κ s) (hκmass : ∫ s, κ s = 1)
    (F : Space n × ℝ → HilbertVec n)
    (hF : MemLp F p.q ((volume.restrict D).prod (volume : Measure ℝ)))
    (χ : ℝ → ℝ) (hχ : Measurable χ) (hχbound : ∀ t, ‖χ t‖ ≤ 1) :
    ∫ z, inner ℝ (Equation.pFlux p (F z))
      (FunctionSpaces.Evolution.timeKernelConvolutionVector κ
        (fun y => χ y.2 • FunctionSpaces.Evolution.timeKernelConvolutionVector κ F y) z)
      ∂((volume.restrict D).prod (volume : Measure ℝ)) ≤
    ∫ z, ‖F z‖ ^ p.val ∂((volume.restrict D).prod (volume : Measure ℝ)) := by
  let μ : Measure (Space n) := volume.restrict D
  let F₁ := FunctionSpaces.Evolution.timeKernelConvolutionVector κ F
  let F₂ : Space n × ℝ → HilbertVec n := fun z => χ z.2 • F₁ z
  let F₃ := FunctionSpaces.Evolution.timeKernelConvolutionVector κ F₂
  have hF₃ := FunctionSpaces.Evolution.memLp_double_timeConvolution_smul_and_eLpNorm_le
    D p κ hκc hκs hκnonneg hκmass F hF χ hχ hχbound
  have hA : MemLp (fun z => Equation.pFlux p (F z)) p.dual.q (μ.prod volume) := by
    simpa only [Exponent.dual_q] using Equation.Internal.memLp_pFlux p hF
  have hPair : Integrable (fun z => inner ℝ (Equation.pFlux p (F z)) (F₃ z))
      (μ.prod volume) := Equation.Internal.integrable_pFlux_inner p hF hF₃.1
  have hNormPair : Integrable (fun z => ‖Equation.pFlux p (F z)‖ * ‖F₃ z‖)
      (μ.prod volume) := @MemLp.integrable_mul (Space n × ℝ) _
        (μ.prod volume) ℝ _ p.dual.q p.q
        (fun z => ‖Equation.pFlux p (F z)‖) (fun z => ‖F₃ z‖)
        hA.norm hF₃.1.norm p.holder_conjugate.symm
  have hPoint : ∀ z, inner ℝ (Equation.pFlux p (F z)) (F₃ z) ≤
      ‖Equation.pFlux p (F z)‖ * ‖F₃ z‖ := by
    intro z
    calc
      inner ℝ (Equation.pFlux p (F z)) (F₃ z) ≤
          |inner ℝ (Equation.pFlux p (F z)) (F₃ z)| := le_abs_self _
      _ = ‖inner ℝ (Equation.pFlux p (F z)) (F₃ z)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖Equation.pFlux p (F z)‖ * ‖F₃ z‖ := norm_inner_le_norm _ _
  have hPairLe :
      (∫ z, inner ℝ (Equation.pFlux p (F z)) (F₃ z) ∂(μ.prod volume)) ≤
        ∫ z, ‖Equation.pFlux p (F z)‖ * ‖F₃ z‖ ∂(μ.prod volume) :=
    integral_mono hPair hNormPair hPoint
  have hHolder := integral_mul_norm_le_Lp_mul_Lq
    (p.real_holder_conjugate.symm)
    (by simpa only [Exponent.dual_q] using hA) hF₃.1
  let M : ℝ := ∫ z, ‖F z‖ ^ p.val ∂(μ.prod volume)
  let N : ℝ := ∫ z, ‖F₃ z‖ ^ p.val ∂(μ.prod volume)
  have hM : 0 ≤ M := integral_nonneg (fun z => Real.rpow_nonneg (norm_nonneg _) _)
  have hN : 0 ≤ N := integral_nonneg (fun z => Real.rpow_nonneg (norm_nonneg _) _)
  have hNroot : N ^ p.val⁻¹ ≤ M ^ p.val⁻¹ := by
    rcases hF₃ with ⟨hF₃mem, hF₃normle⟩
    have hF₃norm := hF₃mem.eLpNorm_eq_integral_rpow_norm
      p.q_ne_zero p.q_lt_top.ne
    have hFnorm := hF.eLpNorm_eq_integral_rpow_norm
      p.q_ne_zero p.q_lt_top.ne
    change eLpNorm F₃ p.q (μ.prod volume) ≤ eLpNorm F p.q (μ.prod volume) at hF₃normle
    rw [hF₃norm, hFnorm, p.q_toReal] at hF₃normle
    change ENNReal.ofReal (N ^ p.val⁻¹) ≤ ENNReal.ofReal (M ^ p.val⁻¹) at hF₃normle
    exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hM _)).mp hF₃normle
  have hMexp : p.conjugate⁻¹ + p.val⁻¹ = 1 :=
    p.real_holder_conjugate.symm.inv_add_inv_eq_one
  have hHolderBound : M ^ p.conjugate⁻¹ * N ^ p.val⁻¹ ≤ M := by
    by_cases hMzero : M = 0
    · have hNrootZero : N ^ p.val⁻¹ = 0 := by
        have hle := hNroot
        rw [hMzero, Real.zero_rpow (ne_of_gt (inv_pos.mpr p.pos))] at hle
        exact le_antisymm hle (Real.rpow_nonneg hN _)
      simp [hMzero, hNrootZero]
    · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hMzero)
      calc
        M ^ p.conjugate⁻¹ * N ^ p.val⁻¹ ≤
            M ^ p.conjugate⁻¹ * M ^ p.val⁻¹ :=
          mul_le_mul_of_nonneg_left hNroot (Real.rpow_nonneg hM _)
        _ = M := by
          rw [← Real.rpow_add hMpos, hMexp, Real.rpow_one]
  have hFluxIntegral :
      ∫ z, ‖Equation.pFlux p (F z)‖ ^ p.conjugate ∂(μ.prod volume) = M := by
    simp_rw [Equation.Internal.norm_pFlux_rpow_conjugate]
    rfl
  calc
    _ ≤ ∫ z, ‖Equation.pFlux p (F z)‖ * ‖F₃ z‖ ∂(μ.prod volume) := hPairLe
    _ ≤ ((∫ z, ‖Equation.pFlux p (F z)‖ ^ p.conjugate ∂(μ.prod volume)) ^
          p.conjugate⁻¹) * N ^ p.val⁻¹ := by
        simpa [N, p.q_toReal] using hHolder
    _ = M ^ p.conjugate⁻¹ * N ^ p.val⁻¹ := by rw [hFluxIntegral]
    _ ≤ M := hHolderBound
    _ = ∫ z, ‖F z‖ ^ p.val ∂(μ.prod volume) := rfl

end PParabolic.Equation.LocalEnergy.Weak
