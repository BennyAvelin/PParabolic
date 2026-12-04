/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Degenerate.WindowEnergy
public import PParabolic.Regularity.Moser.Degenerate.SobolevInput
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Degenerate
end Wiener.LocalEnergy.Moser.Degenerate


/-! Uniform nonlinear Sobolev energies for the physical cutoffs. -/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal

namespace Wiener.LocalEnergy.Moser.Degenerate

/-- Both nonlinear energies of the actual cutoff are bounded by a finite
quantity from the original source, uniformly in interior terminal time. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.exists_window_summary_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : PParabolic.Space n × ℝ → ℝ)
      (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p (PParabolic.euclideanBall 2) 0 1 v g →
      ∀ M : ℝ,
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 2) 0 1, 1 ≤ v y ∧ v y ≤ M) →
      ∀ sigma rho eps c : ℝ, 0 ≤ sigma → sigma < rho → rho ≤ 1 →
      1 ≤ eps → PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyBottom sigma rho < c → c < 1 →
      let B := ENNReal.ofReal (C*(1+eps)^(2*p.val)/(rho-sigma)^p.val *
        (∫ y, v y^(p.val-1+eps) ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure rho))
      (essSup (fun t => ∫⁻ x in PParabolic.euclideanBall (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyRadius sigma rho),
        ‖PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.localizedPower p.val eps v (PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCutoff sigma rho) (x,t)‖ₑ^
          (p.val*(1+eps)/(p.val-1+eps)))
        (volume.restrict (Ioo (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyBottom sigma rho) c)) ≤ B) ∧
      (∫⁻ y, ENNReal.ofReal
        (‖PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.localizedGradient p.val eps v g (PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCutoff sigma rho) y‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyRadius sigma rho))
          (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyBottom sigma rho) c) ≤ B := by
  obtain ⟨CE, hCE, henergy⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.exists_energy_summary_constant n hn p hp
  obtain ⟨CK, hCK, hcutoff⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.exists_degenerateCutoff_bound p
  refine ⟨CE*CK, mul_pos hCE hCK, ?_⟩
  intro v g H M hrange sigma rho eps c hs hsr hr heps hc hc1
  have hrad : 1+sigma < 1+rho := by linarith only [hsr]
  have hrad0 : 0 ≤ 1+sigma := by linarith only [hs]
  have htime : (1-rho)/2 < (1-sigma)/2 := by linarith only [hsr]
  have hbottom : 0 < PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyBottom sigma rho :=
    lt_of_le_of_lt (by linarith only [hr]) (PParabolic.Regularity.Internal.LocalEnergy.Moser.lt_cutoffInteriorBottom htime)
  let U : Set (PParabolic.Space n) := PParabolic.euclideanBall (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyRadius sigma rho)
  let phi : PParabolic.Space n × ℝ → ℝ := PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCutoff sigma rho
  let omega := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyBottom sigma rho) c
  have hspace : closure U ⊆ PParabolic.euclideanBall 2 := by
    apply (PParabolic.Regularity.Internal.LocalEnergy.Moser.closure_cutoffInteriorBall_subset hrad).trans
    intro x hx
    change PParabolic.spatialLength x < 2
    exact lt_of_lt_of_le (show PParabolic.spatialLength x < 1+rho from hx) (by linarith only [hr])
  have hUc := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.isCompact_closure_euclideanBall n (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyRadius sigma rho)
  have hU := PParabolic.Analysis.isOpen_euclideanBall (n := n) (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyRadius sigma rho)
  have hmeasure : omega ≤ PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure rho := by
    apply PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono
    · exact subset_closure.trans (PParabolic.Regularity.Internal.LocalEnergy.Moser.closure_cutoffInteriorBall_subset hrad)
    · intro t ht
      exact ⟨(PParabolic.Regularity.Internal.LocalEnergy.Moser.lt_cutoffInteriorBottom htime).trans ht.1, ht.2.trans hc1⟩
  have houter : PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) rho ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 2) 0 1 := by
    apply PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono
    · intro x hx
      change PParabolic.spatialLength x < 2
      exact lt_of_lt_of_le (show PParabolic.spatialLength x < 1+rho from hx) (by linarith only [hr])
    · intro t ht
      exact ⟨lt_of_le_of_lt (by linarith only [hr]) ht.1, ht.2⟩
  have hrout : ∀ᵐ y ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) rho, 1 ≤ v y ∧ v y ≤ M := ae_mono houter hrange
  have hrU : ∀ᵐ y ∂omega, 1 ≤ v y ∧ v y ≤ M := ae_mono hmeasure hrout
  let K := CK/(rho-sigma)^p.val
  have hK : 0 ≤ K := (div_pos hCK (Real.rpow_pos_of_pos (sub_pos.mpr hsr) _)).le
  let R := ∫⁻ y, ENNReal.ofReal (v y^(p.val-1+eps)*
    (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|)) ∂omega
  let I := ∫ y, v y^(p.val-1+eps) ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure rho
  have hR : R ≤ ENNReal.ofReal K*ENNReal.ofReal I := by
    have hpoint : (fun y => ENNReal.ofReal (v y^(p.val-1+eps)*
        (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|))) ≤ᵐ[omega]
        fun y => ENNReal.ofReal K*ENNReal.ofReal (v y^(p.val-1+eps)) := by
      filter_upwards [hrU] with y hy
      have hb : ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y| ≤ K := by
        have hk := hcutoff n sigma rho hs hsr hr y
        change _ ≤ CK/(rho-sigma)^p.val
        linarith only [hk]
      rw [← ENNReal.ofReal_mul hK]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hb
        (Real.rpow_nonneg (zero_le_one.trans hy.1) _)).trans_eq (mul_comm _ _))
    have hi : Integrable (fun y => v y^(p.val-1+eps)) (PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure rho) :=
      PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.source_power_integrable H.toHasLocalEnergy hrange hr (p.val-1+eps)
    have hv0 := hrout.mono (fun _ hy => Real.rpow_nonneg (zero_le_one.trans hy.1) (p.val-1+eps))
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal K*ENNReal.ofReal (v y^(p.val-1+eps)) ∂omega := lintegral_mono_ae hpoint
      _ = ENNReal.ofReal K*(∫⁻ y, ENNReal.ofReal (v y^(p.val-1+eps)) ∂omega) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal K*(∫⁻ y, ENNReal.ofReal (v y^(p.val-1+eps)) ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure rho) :=
        mul_le_mul_right (lintegral_mono' hmeasure le_rfl) _
      _ = _ := by rw [← ofReal_integral_eq_lintegral_ofReal hi hv0]
  obtain ⟨hEt, hG⟩ := henergy (PParabolic.euclideanBall 2) 0 1 v g (PParabolic.Analysis.isOpen_euclideanBall 2) H U
    hU hUc hspace (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyBottom sigma rho) c hbottom hc hc1 M hrange eps heps phi
    (PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_degenerateCutoff n sigma rho).contDiffOn
    (fun y _ => PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCutoff_bounds sigma rho y)
    (fun t _ => PParabolic.Regularity.Internal.LocalEnergy.Moser.tsupport_spaceTimeCutoff_slice_interior hrad0 hrad
      ((1-rho)/2) ((1-sigma)/2) t)
    (by
      obtain ⟨d, hd, hz⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff_bottom (n := n) (r := 1+sigma) (R := 1+rho) htime c
      exact ⟨d, hd, fun x _ t ht => hz x t ht⟩)
  have hcoef : 0 ≤ CE*(1+eps)^(2*p.val) :=
    mul_nonneg hCE.le (Real.rpow_nonneg (by linarith only [heps]) _)
  have hB : ENNReal.ofReal (CE*(1+eps)^(2*p.val))*R ≤
      ENNReal.ofReal ((CE*CK)*(1+eps)^(2*p.val)/(rho-sigma)^p.val*I) := by
    calc
      _ ≤ ENNReal.ofReal (CE*(1+eps)^(2*p.val))*(ENNReal.ofReal K*ENNReal.ofReal I) :=
        mul_le_mul_right hR _
      _ = _ := by
        rw [← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_mul hcoef]
        congr 1
        dsimp only [K]
        ring
  constructor
  · apply le_trans _ (hEt.trans hB)
    refine essSup_mono_ae ?_
    filter_upwards with t
    apply lintegral_mono
    intro x
    change ‖PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.localizedPower p.val eps v phi (x,t)‖ₑ^_ ≤ _
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
      (show 0 ≤ p.val*(1+eps)/(p.val-1+eps) from
        zero_le_one.trans (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.source_exponent_parameters hp (zero_lt_one.trans_le heps)).2.2.2.1.le)]
  · exact hG.trans hB

end Wiener.LocalEnergy.Moser.Degenerate
