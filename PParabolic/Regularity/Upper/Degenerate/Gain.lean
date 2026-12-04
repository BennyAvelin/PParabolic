/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Upper.Degenerate.Mass
public import PParabolic.Regularity.Upper.Degenerate.LinearEnergy
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Moser
public import PParabolic.Regularity.Moser.Cutoff.Exhaustion
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Upper
end Wiener.LocalEnergy.Upper
namespace Wiener.LocalEnergy.Upper.Degenerate
end Wiener.LocalEnergy.Upper.Degenerate


/-! The L¹ parabolic gain estimate for bounded degenerate weak subsolutions. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace Wiener.LocalEnergy.Upper.Degenerate
open Wiener.LocalEnergy.Moser
-- Selective aliases migrated to fully qualified resolved references.

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.theta (n : ℕ) (p : PParabolic.Exponent) : ℝ :=
  (PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p-1)/PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.theta_pos {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) : 0 < PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.theta n p := by
  have hk := (PParabolic.FunctionSpaces.Internal.moser_sobolev_exponents_valid hn p).1
  exact div_pos (sub_pos.mpr hk) (zero_lt_one.trans hk)

/-- For a weak subsolution on the unit cylinder with `1 ≤ v ≤ M` almost
everywhere, the integral with exponent `p.val + theta n p` is bounded by the
stated maximal-average and outer-integral terms. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.exists_qgain_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : PParabolic.Space n × ℝ → ℝ)
      (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p (PParabolic.euclideanBall 2) 0 1 v g →
      ∀ M : ℝ,
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 2) 0 1, 1 ≤ v y ∧ v y ≤ M) →
      ∀ sigma rho : ℝ, 0 ≤ sigma → sigma < rho → rho ≤ 1 →
      (∫ y, v y^(p.val+PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.theta n p) ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure sigma) ≤
      C * PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.maximalAverage v^(PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.theta n p) * (rho-sigma)^(-p.val) *
        (∫ y, v y^p.val ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure rho) := by
  obtain ⟨CE, hCE, henergy⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.exists_linear_energy_constant n hn p hp
  obtain ⟨CK, hCK, hcutoff⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.exists_degenerateCutoff_bound p
  obtain ⟨S, hS, hSobolev⟩ := PParabolic.FunctionSpaces.Internal.exists_moser_parabolic_sobolev_constant hn p
  let V := (volume (PParabolic.euclideanBall (n := n) 2)).toReal
  have hV : 0 < V := ENNReal.toReal_pos
    (PParabolic.Regularity.LocalEnergy.Moser.volume_euclideanBall_pos (by norm_num : (0:ℝ) < 2)).ne'
    (PParabolic.Regularity.Internal.LocalEnergy.Moser.volume_euclideanBall_lt_top 2).ne
  let C : ℝ := (S:ℝ)*V^(PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.theta n p)*(CE*CK)
  have hC : 0 < C := mul_pos (mul_pos (by exact_mod_cast hS)
    (Real.rpow_pos_of_pos hV _)) (mul_pos hCE hCK)
  refine ⟨C, hC, ?_⟩
  intro v g H M hrange sigma rho hs hsr hr
  let I := ∫ y, v y^p.val ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure rho
  have htheta := (PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.theta_pos hn p).le
  have houter := PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.degenerateMeasure_le_source (n := n) hr
  have hrout : ∀ᵐ y ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure rho, 1 ≤ v y ∧ v y ≤ M := ae_mono houter hrange
  have hI0 : 0 ≤ I := integral_nonneg_of_ae
    (hrout.mono (fun _ hy => Real.rpow_nonneg (zero_le_one.trans hy.1) _))
  have hA0 : 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.maximalAverage v := zero_le_one.trans (PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.source_average_bounds H.toHasLocalEnergy hrange).2.1
  have hRHS : 0 ≤ C * PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.maximalAverage v^(PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.theta n p)*(rho-sigma)^(-p.val)*I :=
    mul_nonneg (mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hA0 _))
      (Real.rpow_nonneg (sub_pos.mpr hsr).le _)) hI0
  apply (ENNReal.ofReal_le_ofReal_iff hRHS).mp
  have his : Integrable (fun y => v y^(p.val+PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.theta n p)) (PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure sigma) :=
    PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.source_power_integrable H.toHasLocalEnergy hrange
    (hsr.le.trans hr) (p.val+PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.theta n p)
  have hrinner : ∀ᵐ y ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure sigma, 1 ≤ v y ∧ v y ≤ M :=
    ae_mono (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.degenerateMeasure_le_source (hsr.le.trans hr)) hrange
  rw [ofReal_integral_eq_lintegral_ofReal his
    (hrinner.mono (fun _ hy => Real.rpow_nonneg (zero_le_one.trans hy.1) _))]
  rw [show PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) sigma =
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (1+sigma)) ((1-sigma)/2) 1 from rfl,
    PParabolic.Regularity.Internal.LocalEnergy.Moser.lintegral_cylinder_top]
  apply iSup_le
  intro j
  let c := PParabolic.Regularity.Internal.LocalEnergy.Moser.terminalTime j
  let U : Set (PParabolic.Space n) := PParabolic.euclideanBall (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyRadius sigma rho)
  let a := PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyBottom sigma rho
  let phi : PParabolic.Space n × ℝ → ℝ := PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCutoff sigma rho
  let omega := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c
  let nu := volume.restrict (Ioo a c)
  let f := PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.localizedValue v phi
  let grad := PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.localizedGradient v g phi
  let K := CK/(rho-sigma)^p.val
  have hK : 0 ≤ K := (div_pos hCK (Real.rpow_pos_of_pos (sub_pos.mpr hsr) _)).le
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
  have hmuout : omega ≤ PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure rho :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans (PParabolic.Regularity.Internal.LocalEnergy.Moser.closure_cutoffInteriorBall_subset hrad))
      (fun _ ht => ⟨(PParabolic.Regularity.Internal.LocalEnergy.Moser.lt_cutoffInteriorBottom hab).trans ht.1, ht.2.trans hc1⟩)
  have hrU : ∀ᵐ y ∂omega, 1 ≤ v y ∧ v y ≤ M := ae_mono hmus hrange
  have he := H.localEnergy U hU hUc hUD a c ha0 hac hc1
  have hphi : ContDiffOn ℝ (⊤ : ℕ∞) phi (univ ×ˢ Ioo a c) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_degenerateCutoff n sigma rho).contDiffOn
  have hslices := PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.localized_w10_slices hn p H.toHasLocalEnergy hU hUc hUD
    ha0 hac hc1 hphi
    (fun t _ => PParabolic.Regularity.Internal.LocalEnergy.Moser.tsupport_spaceTimeCutoff_slice_interior hrad0 hrad ((1-rho)/2) ((1-sigma)/2) t)
  have hMass : essSup (fun t => ∫⁻ x in U, ‖f (x,t)‖ₑ^(1:ℝ)) nu ≤
      ENNReal.ofReal (V*PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.maximalAverage v) :=
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.source_localized_mass H.toHasLocalEnergy hrange (subset_closure.trans hUD)
      (Measure.restrict_mono_set volume (fun _ ht => ⟨ha0.trans ht.1, ht.2.trans hc1⟩))
      (PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCutoff_bounds sigma rho)
  have hGrad := henergy (PParabolic.euclideanBall 2) U 0 1 a c v phi g
    (PParabolic.Analysis.isOpen_euclideanBall 2) H hU hUc hUD ha0 hac hc1 M K hrange hK hphi
    (fun y _ => PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCutoff_bounds sigma rho y)
    (fun t _ => PParabolic.Regularity.Internal.LocalEnergy.Moser.tsupport_spaceTimeCutoff_slice_interior hrad0 hrad ((1-rho)/2) ((1-sigma)/2) t)
    (by
      obtain ⟨d, hd, hz⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff_bottom (n := n) (r := 1+sigma) (R := 1+rho) hab c
      exact ⟨d, hd, fun x _ t ht => hz x t ht⟩)
    (Eventually.of_forall (fun y => by
      have hk := hcutoff n sigma rho hs hsr hr y
      change _ ≤ CK/(rho-sigma)^p.val
      linarith only [hk]))
  have hGrad' : (∫⁻ y, ‖grad y‖ₑ^p.val ∂omega) ≤ ENNReal.ofReal (CE*K*I) :=
    hGrad.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (integral_mono_measure hmuout
        (hrout.mono (fun _ hy => Real.rpow_nonneg (zero_le_one.trans hy.1) _))
        (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.source_power_integrable H.toHasLocalEnergy hrange hr p.val))
        (mul_nonneg hCE.le hK)))
  have hR0 : 0 < PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyRadius sigma rho := PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorRadius_pos hrad0 hrad
  have hR2 : PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyRadius sigma rho ≤ 2 := by
    dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyRadius, PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorRadius]
    linarith only [hsr, hr]
  have hSob := hSobolev (0 : PParabolic.Space n) (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyRadius sigma rho) hR0 hR2
    1 zero_lt_one nu (fun t x => f (x,t)) (fun t x => grad (x,t))
  rw [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] at hSob
  have hSob := hSob hslices (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hMass)
  obtain ⟨hpm, hdpm, _⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.cutoff_aestronglyMeasurable hU.measurableSet
    (hphi.of_le (by norm_num))
  have hfm : AEStronglyMeasurable f omega := he.value_memLp.aestronglyMeasurable.mul hpm
  have hgradm : AEStronglyMeasurable grad omega :=
    (hpm.smul he.gradient_memLp.aestronglyMeasurable).add
      (he.value_memLp.aestronglyMeasurable.smul hdpm)
  have hGradEq : (∫⁻ t, (∫⁻ x in U, ‖grad (x,t)‖ₑ^p.val) ∂nu) =
      ∫⁻ y, ‖grad y‖ₑ^p.val ∂omega :=
    (lintegral_prod_symm _ (hgradm.enorm.pow_const p.val)).symm
  have hFubini : (∫⁻ y, ‖f y‖ₑ^(p.val+PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.theta n p) ∂omega) =
      ∫⁻ t, (∫⁻ x in U, ‖f (x,t)‖ₑ^(p.val+PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.theta n p)) ∂nu :=
    lintegral_prod_symm _ (hfm.enorm.pow_const _)
  have hPlateau : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) (1+sigma)) ((1-sigma)/2) c ≤ omega := by
    apply PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono
    · intro x hx
      change PParabolic.spatialLength x < PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyRadius sigma rho
      have hsR : 1+sigma < PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyRadius sigma rho := by
        dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyRadius, PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorRadius]; linarith only [hsr]
      exact lt_of_lt_of_le (show PParabolic.spatialLength x < 1+sigma from hx) hsR.le
    · intro t ht
      exact ⟨(PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorBottom_lt hab).trans ht.1, ht.2⟩
  have hhr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (1+sigma)) ((1-sigma)/2) c,
      1 ≤ v y ∧ y ∈ PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCylinder sigma := by
    have hraw : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (1+sigma)) ((1-sigma)/2) c,
        1 ≤ v y ∧ v y ≤ M := ae_mono (hPlateau.trans hmus) hrange
    have hmem : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) (1+sigma)) ((1-sigma)/2) c,
        y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (1+sigma)) ((1-sigma)/2) c := by
      rw [PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict]
      exact ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall _).prod isOpen_Ioo).measurableSet
    filter_upwards [hraw, hmem] with y hy ht
    exact ⟨hy.1, ht.1, ht.2.1, ht.2.2.trans hc1⟩
  calc
    _ = ∫⁻ y, ‖f y‖ₑ^(p.val+PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.theta n p)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (1+sigma)) ((1-sigma)/2) c := by
      apply lintegral_congr_ae
      filter_upwards [hhr] with y hy
      change ENNReal.ofReal (v y^_) = ‖v y*phi y‖ₑ^_
      rw [show phi y = 1 from PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCutoff_one hs hsr hy.2, mul_one,
        Real.enorm_eq_ofReal (zero_le_one.trans hy.1),
        ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans hy.1) (add_nonneg p.pos.le htheta)]
    _ ≤ ∫⁻ y, ‖f y‖ₑ^(p.val+PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.theta n p) ∂omega := lintegral_mono' hPlateau le_rfl
    _ ≤ (S:ℝ≥0∞)*ENNReal.ofReal (V*PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.maximalAverage v)^(PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.theta n p)*ENNReal.ofReal (CE*K*I) := by
      rw [hFubini]
      simp only [one_mul] at hSob
      exact hSob.trans (mul_le_mul' (mul_le_mul' le_rfl
        (ENNReal.rpow_le_rpow hMass htheta)) (hGradEq.symm ▸ hGrad'))
    _ = _ := by
      rw [← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hV.le hA0) htheta,
        ← ENNReal.ofReal_mul S.coe_nonneg,
        ← ENNReal.ofReal_mul (mul_nonneg S.coe_nonneg (Real.rpow_nonneg (mul_nonneg hV.le hA0) _)),
        Real.mul_rpow hV.le hA0, Real.rpow_neg (sub_pos.mpr hsr).le]
      congr 1
      dsimp only [C, K]
      ring

end Wiener.LocalEnergy.Upper.Degenerate
