/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Degenerate.WindowSummary
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Moser
public import PParabolic.Regularity.Moser.Cutoff.Exhaustion
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Degenerate
end Wiener.LocalEnergy.Moser.Degenerate


/-! The power-integral gain from the original weak-subsolution data. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff

namespace Wiener.LocalEnergy.Moser.Degenerate

/-- The source parabolic gain 2-1/kappa. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.iterationGain (n : ℕ) (p : PParabolic.Exponent) : ℝ :=
  1+(PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p-1)/PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p

/-- The degenerate Moser step, including top time one and outer radius one.
Every nonlinear, integrability, cutoff, and energy input is produced internally. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.exists_degenerate_step_constants (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ S E : ℝ, 1 ≤ S ∧ 1 ≤ E ∧ ∀ (v : PParabolic.Space n × ℝ → ℝ)
      (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (M : ℝ),
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p (PParabolic.euclideanBall 2) 0 1 v g →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 2) 0 1, 1 ≤ v y ∧ v y ≤ M) →
      ∀ sigma rho m : ℝ, 0 ≤ sigma → sigma < rho → rho ≤ 1 → p.val ≤ m →
      (∫⁻ y, ENNReal.ofReal (v y^(PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.iterationGain n p*m+(1-PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.iterationGain n p)*(p.val-2)))
        ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure sigma) ≤
        ENNReal.ofReal S * ENNReal.ofReal
          (E*m^(2*p.val)*(rho-sigma)^(-p.val)*
            (∫ y, v y^m ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure rho)) ^ PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.iterationGain n p := by
  obtain ⟨C, hC, henergy⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.exists_window_summary_constant n hn p hp
  obtain ⟨S, hS, hSob⟩ := PParabolic.FunctionSpaces.Internal.exists_moser_parabolic_sobolev_constant hn p
  refine ⟨(S:ℝ)+1, C+1, by linarith only [S.coe_nonneg], by linarith only [hC], ?_⟩
  intro v g M H hrange sigma rho m hs hsr hr hm
  let eps := m-p.val+1
  have heps : 1 ≤ eps := by dsimp only [eps]; linarith only [hm]
  have heps0 : 0 < eps := zero_lt_one.trans_le heps
  obtain ⟨_, hgamma, hb, hd, _, _, _, _, _, _⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.source_exponent_parameters hp heps0
  have hk : 1 < PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p := (PParabolic.FunctionSpaces.Internal.moser_sobolev_exponents_valid hn p).1
  let theta := (PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p-1)/PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p
  have htheta : 0 ≤ theta := (div_pos (sub_pos.mpr hk) (zero_lt_one.trans hk)).le
  let d := p.val*(1+eps)/(p.val-1+eps)
  have hd0 : 0 < d := zero_lt_one.trans hd
  have heq : p.val-1+eps = m := by dsimp only [eps]; ring
  have hnext : p.val-1+eps+(1+eps)*theta =
      PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.iterationGain n p*m+(1-PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.iterationGain n p)*(p.val-2) := by
    dsimp only [eps, PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.iterationGain, theta]
    ring
  let I := ∫ y, v y^m ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure rho
  have houter : PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) rho ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 2) 0 1 := by
    apply PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono
    · intro x hx
      change PParabolic.spatialLength x < 2
      exact lt_of_lt_of_le (show PParabolic.spatialLength x < 1+rho from hx) (by linarith only [hr])
    · intro t ht
      exact ⟨lt_of_le_of_lt (by linarith only [hr]) ht.1, ht.2⟩
  have hrout : ∀ᵐ y ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) rho, 1 ≤ v y ∧ v y ≤ M := ae_mono houter hrange
  have hI0 : 0 ≤ I := integral_nonneg_of_ae
    (hrout.mono (fun _ hy => Real.rpow_nonneg (zero_le_one.trans hy.1) _))
  have hSbound : (S:ℝ≥0∞) ≤ ENNReal.ofReal ((S:ℝ)+1) := by
    rw [ENNReal.ofReal_add S.coe_nonneg zero_le_one, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_one]
    exact le_self_add
  rw [show PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) sigma =
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (1+sigma)) ((1-sigma)/2) 1 from rfl, PParabolic.Regularity.Internal.LocalEnergy.Moser.lintegral_cylinder_top]
  apply iSup_le
  intro j
  let c := PParabolic.Regularity.Internal.LocalEnergy.Moser.terminalTime j
  let U : Set (PParabolic.Space n) := PParabolic.euclideanBall (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyRadius sigma rho)
  let a := PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyBottom sigma rho
  let phi : PParabolic.Space n × ℝ → ℝ := PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCutoff sigma rho
  let omega := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c
  let nu := volume.restrict (Ioo a c)
  let f := PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.localizedPower p.val eps v phi
  let grad := PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.localizedGradient p.val eps v g phi
  let B := ENNReal.ofReal (C*(1+eps)^(2*p.val)/(rho-sigma)^p.val*I)
  have hrad : 1+sigma < 1+rho := by linarith only [hsr]
  have hrad0 : 0 ≤ 1+sigma := by linarith only [hs]
  have hab : (1-rho)/2 < (1-sigma)/2 := by linarith only [hsr]
  have hbc : (1-sigma)/2 < c := (by linarith only [hs] : (1-sigma)/2 ≤ 1/2).trans_lt (PParabolic.Regularity.Internal.LocalEnergy.Moser.half_lt_terminalTime j)
  have hac : a < c := (PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorBottom_lt hab).trans hbc
  have hc1 : c < 1 := PParabolic.Regularity.Internal.LocalEnergy.Moser.terminalTime_lt_one j
  have ha0 : 0 < a := lt_of_le_of_lt (by linarith only [hr]) (PParabolic.Regularity.Internal.LocalEnergy.Moser.lt_cutoffInteriorBottom hab)
  have hU : IsOpen U := PParabolic.Analysis.isOpen_euclideanBall _
  have hUc : IsCompact (closure U) := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.isCompact_closure_euclideanBall n _
  have hUD : closure U ⊆ PParabolic.euclideanBall 2 := by
    apply (PParabolic.Regularity.Internal.LocalEnergy.Moser.closure_cutoffInteriorBall_subset hrad).trans
    intro x hx
    change PParabolic.spatialLength x < 2
    exact lt_of_lt_of_le (show PParabolic.spatialLength x < 1+rho from hx) (by linarith only [hr])
  have hmus : omega ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 2) 0 1 :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hUD) (fun _ ht => ⟨ha0.trans ht.1, ht.2.trans hc1⟩)
  have hrU : ∀ᵐ y ∂omega, 1 ≤ v y ∧ v y ≤ M := ae_mono hmus hrange
  have hv1 : ∀ᵐ y ∂omega, 1 ≤ v y := hrU.mono (fun _ hy => hy.1)
  have he := H.localEnergy U hU hUc hUD a c ha0 hac hc1
  have hphi : ContDiffOn ℝ ∞ phi (univ ×ˢ Ioo a c) := (PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_degenerateCutoff n sigma rho).contDiffOn
  have hslices := PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.localizedPower_w10_slices hn p hp H.toHasLocalEnergy hU hUc hUD
    ha0 hac hc1 heps0 hrange hphi
    (fun t _ => PParabolic.Regularity.Internal.LocalEnergy.Moser.tsupport_spaceTimeCutoff_slice_interior hrad0 hrad ((1-rho)/2) ((1-sigma)/2) t)
    (fun x t _ => (PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCutoff_bounds sigma rho (x,t)).1)
  obtain ⟨hEt, hGt⟩ := henergy v g H M hrange sigma rho eps c hs hsr hr heps hac hc1
  rw [heq] at hEt hGt
  have hBfin : B ≠ ⊤ := ENNReal.ofReal_ne_top
  have hR0 : 0 < PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyRadius sigma rho := PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorRadius_pos hrad0 hrad
  have hR2 : PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyRadius sigma rho ≤ 2 := by dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyRadius, PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorRadius]; linarith only [hsr, hr]
  have hM : essSup (fun t => ∫⁻ x in U, ‖f (x,t)‖ₑ^d) nu ≤ B := by
    simpa only [d, heq] using hEt
  have hSob := hSob (0 : PParabolic.Space n) (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyRadius sigma rho) hR0 hR2 d hd0 nu
    (fun t x => f (x,t)) (fun t x => grad (x,t))
  rw [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] at hSob
  have hSob := hSob hslices (ne_top_of_le_ne_top hBfin hM)
  obtain ⟨hphim, hdphim, _⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.cutoff_aestronglyMeasurable hU.measurableSet (hphi.of_le (by simp))
  have hvm := he.value_memLp.aestronglyMeasurable
  have hgm := he.gradient_memLp.aestronglyMeasurable
  have hvpow (r : ℝ) := PParabolic.Regularity.Internal.LocalEnergy.Power.aestronglyMeasurable_rpow_of_one_le hvm hv1 r
  have hpb := (Real.continuous_rpow_const (zero_le_one.trans hb.le)).comp_aestronglyMeasurable hphim
  have hpbm := (Real.continuous_rpow_const (sub_nonneg.mpr hb.le)).comp_aestronglyMeasurable hphim
  have hfm : AEStronglyMeasurable f omega := (hvpow _).mul hpb
  have hgradm : AEStronglyMeasurable grad omega :=
    ((((hvpow _).const_mul _).mul hpb).smul hgm).add ((((hvpow _).const_mul _).mul hpbm).smul hdphim)
  have hGradEq : (∫⁻ t, (∫⁻ x in U, ‖grad (x,t)‖ₑ^p.val) ∂nu) =
      ∫⁻ y, ENNReal.ofReal (‖grad y‖^p.val) ∂omega := by
    rw [← lintegral_prod_symm _ (hgradm.enorm.pow_const p.val)]
    apply lintegral_congr
    intro y
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]
  have hGrad : (∫⁻ t, (∫⁻ x in U, ‖grad (x,t)‖ₑ^p.val) ∂nu) ≤ B := by rw [hGradEq]; exact hGt
  have hFubini : (∫⁻ y, ‖f y‖ₑ^(p.val+d*theta) ∂omega) =
      ∫⁻ t, (∫⁻ x in U, ‖f (x,t)‖ₑ^(p.val+d*theta)) ∂nu := lintegral_prod_symm _ (hfm.enorm.pow_const _)
  have hPlateau : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) (1+sigma)) ((1-sigma)/2) c ≤ omega := by
    apply PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono
    · intro x hx
      change PParabolic.spatialLength x < PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyRadius sigma rho
      have hsR : 1+sigma < PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyRadius sigma rho := by dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyRadius, PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorRadius]; linarith only [hsr]
      exact lt_of_lt_of_le (show PParabolic.spatialLength x < 1+sigma from hx) hsR.le
    · intro t ht
      exact ⟨(PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorBottom_lt hab).trans ht.1, ht.2⟩
  have hhr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (1+sigma)) ((1-sigma)/2) c,
      1 ≤ v y ∧ y ∈ PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCylinder sigma := by
    have hraw : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (1+sigma)) ((1-sigma)/2) c,
        1 ≤ v y ∧ v y ≤ M := ae_mono (hPlateau.trans hmus) hrange
    have hmem : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) (1+sigma)) ((1-sigma)/2) c,
        y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (1+sigma)) ((1-sigma)/2) c := by
      rw [show PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (1+sigma)) ((1-sigma)/2) c =
        (volume.prod volume).restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (1+sigma)) ((1-sigma)/2) c) from Measure.prod_restrict _ _]
      exact ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall _).prod isOpen_Ioo).measurableSet
    filter_upwards [hraw, hmem] with y hy ht
    exact ⟨hy.1, ht.1, ht.2.1, ht.2.2.trans hc1⟩
  have hleft : (∫⁻ y, ENNReal.ofReal (v y^(PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.iterationGain n p*m+(1-PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.iterationGain n p)*(p.val-2)))
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (1+sigma)) ((1-sigma)/2) c) ≤
      ∫⁻ y, ‖f y‖ₑ^(p.val+d*theta) ∂omega := by
    calc
      _ = ∫⁻ y, ‖f y‖ₑ^(p.val+d*theta)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (1+sigma)) ((1-sigma)/2) c := by
        apply lintegral_congr_ae
        filter_upwards [hhr] with y hy
        exact (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.localizedPower_gain_enorm p hp heps0 htheta v phi y hy.1
          (PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCutoff_one hs hsr hy.2)).trans (congrArg ENNReal.ofReal (by rw [hnext])) |>.symm
      _ ≤ _ := lintegral_mono' hPlateau le_rfl
  have hBbig : B ≤ ENNReal.ofReal ((C+1)*m^(2*p.val)*(rho-sigma)^(-p.val)*I) := by
    apply ENNReal.ofReal_le_ofReal
    have hbase : 1+eps ≤ m := by dsimp only [eps]; linarith only [hp]
    have hpow := Real.rpow_le_rpow (by linarith only [heps] : 0 ≤ 1+eps) hbase (show 0 ≤ 2*p.val by positivity)
    rw [Real.rpow_neg (sub_pos.mpr hsr).le, ← div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ hI0
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (sub_pos.mpr hsr).le _)
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one) hpow (Real.rpow_nonneg (by linarith only [heps]) (2*p.val)) (by linarith only [hC])
  calc
    _ ≤ ∫⁻ y, ‖f y‖ₑ^(p.val+d*theta) ∂omega := hleft
    _ ≤ (S:ℝ≥0∞)*B^theta*B := by
      rw [hFubini]
      exact hSob.trans (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hM htheta)) hGrad)
    _ ≤ ENNReal.ofReal ((S:ℝ)+1)*B^theta*B := mul_le_mul_left (mul_le_mul_left hSbound _) _
    _ = ENNReal.ofReal ((S:ℝ)+1)*B^(PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.iterationGain n p) := by
      rw [show PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.iterationGain n p = theta+1 by dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.iterationGain, theta]; ring,
        ENNReal.rpow_add_of_nonneg _ _ htheta zero_le_one, ENNReal.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_right (ENNReal.rpow_le_rpow hBbig (by change 0 ≤ 1+theta; linarith only [htheta])) _

end Wiener.LocalEnergy.Moser.Degenerate
