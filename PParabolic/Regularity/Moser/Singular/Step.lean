/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Singular.PhysicalEnergy
public import PParabolic.Regularity.Moser.Singular.Measurability
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Source
public import PParabolic.Regularity.Moser.Cutoff.Exhaustion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Singular
end Wiener.LocalEnergy.Moser.Singular


/-! The literal singular iteration step from the original weak equation. -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff

namespace Wiener.LocalEnergy.Moser.Singular
open Wiener.LocalEnergy.Power

/-- Quantitative critical interpolation of the actual transformed energy.
The cylinder ends at top time one, by interior exhaustion. No energy estimate,
nonlinear identity or iteration step is assumed. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.exists_singular_step_constants (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : p.val < 2) :
    ∃ S E : ℝ, 1 ≤ S ∧ 1 ≤ E ∧ ∀ (w : PParabolic.Space n × ℝ → ℝ)
      (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (M : ℝ),
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.euclideanBall 1) 0 1 w g →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 1) 0 1, 1 ≤ w y ∧ w y ≤ M) →
      ∀ rho sigma m : ℝ, 1/2 ≤ rho → rho < sigma → sigma ≤ 3/4 → 2 ≤ m →
      (∫⁻ y, ENNReal.ofReal (w y^(PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.chi n p.val*m+p.val-2)) ∂PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure rho) ≤
        ENNReal.ofReal S * (ENNReal.ofReal (E*m^(p.val+2)*(sigma-rho)^(-p.val)) *
          ∫⁻ y, ENNReal.ofReal (w y^m) ∂PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure sigma) ^ PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.chi n p.val := by
  obtain ⟨C, hC, henergy⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.exists_physical_energy_constant n hn p hp.le
  obtain ⟨S, hS, hSob⟩ := PParabolic.FunctionSpaces.Internal.exists_critical_parabolic_sobolev_constant hn p (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.p_lt_dimension hn hp)
  refine ⟨(S:ℝ)+1, C+1, by linarith only [S.coe_nonneg], by linarith only [hC], ?_⟩
  intro w g M H hr rho sigma m hrho hrs hsigma hm
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hn)
  have hg := PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma_pos p.pos hm
  have hd : 0 < m/PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m := div_pos (zero_lt_two.trans_le hm) hg
  have htheta : 0 ≤ p.val/(n:ℝ) := (div_pos p.pos hn0).le
  have hexp : PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m * (p.val+p.val*(m/PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m)/(n:ℝ)) =
      PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.chi n p.val*m+p.val-2 := by
    calc
      _ = PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m*(p.val+(m/PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m)*(p.val/n)) := by ring
      _ = _ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.step_exponent_identity hn0.ne' p.pos.ne' hg.ne'
  have hqpos : 0 < p.val+p.val*(m/PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m)/(n:ℝ) :=
    add_pos p.pos (div_pos (mul_pos p.pos hd) hn0)
  have hSbound : (S:ℝ≥0∞) ≤ ENNReal.ofReal ((S:ℝ)+1) := by
    rw [ENNReal.ofReal_add S.coe_nonneg zero_le_one,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_one]
    exact le_self_add
  rw [show PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure (n := n) rho = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall rho) (1-rho) 1 from rfl,
    PParabolic.Regularity.Internal.LocalEnergy.Moser.lintegral_cylinder_top]
  apply iSup_le
  intro j
  let c := PParabolic.Regularity.Internal.LocalEnergy.Moser.terminalTime j
  let U : Set (PParabolic.Space n) := PParabolic.euclideanBall (PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorRadius rho sigma)
  let a := PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorBottom (1-sigma) (1-rho)
  let phi : PParabolic.Space n × ℝ → ℝ := PParabolic.Regularity.Internal.LocalEnergy.Moser.singularCutoff rho sigma
  let omega := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c
  let nu := volume.restrict (Ioo a c)
  let f := PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.localizedPower p.val m w phi
  let grad := PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.localizedGradient p.val m w g phi
  let B := ENNReal.ofReal (C*m^(p.val+2)/(sigma-rho)^p.val)*
    ∫⁻ y, ENNReal.ofReal (w y^m) ∂PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure sigma
  have hbc : 1-rho < c := by
    have hc := PParabolic.Regularity.Internal.LocalEnergy.Moser.half_lt_terminalTime j
    change (1:ℝ)/2 < c at hc
    linarith only [hrho, hc]
  have hc : c < 1 := PParabolic.Regularity.Internal.LocalEnergy.Moser.terminalTime_lt_one j
  obtain ⟨hslices, hEt, hGt, hBfin⟩ := henergy w g M H hr rho sigma c m hrho hrs hsigma hbc hc hm
  have hM_eq : (fun t => ∫⁻ x in U, ‖f (x,t)‖ₑ^(m/PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m)) =
      (fun t => ∫⁻ x in U, ENNReal.ofReal (|f (x,t)|^(m/PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m))) := by
    funext t
    apply lintegral_congr
    intro x
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hd.le, Real.norm_eq_abs]
  have hM : essSup (fun t => ∫⁻ x in U, ‖f (x,t)‖ₑ^(m/PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m)) nu ≤ B := by
    rw [hM_eq]
    exact hEt
  have hSob := hSob U (PParabolic.Analysis.isBounded_euclideanBall _) (m/PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m) hd nu
    (fun t x => f (x,t)) (fun t x => grad (x,t)) hslices (ne_top_of_le_ne_top hBfin hM)
  have hUDs : closure U ⊆ PParabolic.euclideanBall sigma := PParabolic.Regularity.Internal.LocalEnergy.Moser.closure_cutoffInteriorBall_subset hrs
  have hsigma1 : sigma ≤ 1 := hsigma.trans (by norm_num)
  have hUD : closure U ⊆ PParabolic.euclideanBall 1 := hUDs.trans (fun _ hx => lt_of_lt_of_le hx hsigma1)
  have hab : 1-sigma < 1-rho := by linarith only [hrs]
  have ha0 : 0 < a := by
    have ha := PParabolic.Regularity.Internal.LocalEnergy.Moser.lt_cutoffInteriorBottom hab
    change 1-sigma < a at ha
    linarith only [ha, hsigma]
  have hac : a < c := (PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorBottom_lt hab).trans hbc
  have hU : IsOpen U := PParabolic.Analysis.isOpen_euclideanBall _
  have hUc : IsCompact (closure U) := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.isCompact_closure_euclideanBall n _
  have hmus : omega ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 1) 0 1 :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hUD)
      (fun _ ht => ⟨ha0.trans ht.1, ht.2.trans hc⟩)
  have hRangeU : ∀ᵐ y ∂omega, 1 ≤ w y ∧ w y ≤ M := ae_mono hmus hr
  have hv1 : ∀ᵐ y ∂omega, 1 ≤ w y := hRangeU.mono (fun _ hy => hy.1)
  have he := H.localEnergy U hU hUc hUD a c ha0 hac hc
  have hphi : ContDiffOn ℝ ∞ phi (univ ×ˢ Ioo a c) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_singularCutoff n rho sigma).contDiffOn
  obtain ⟨hphim, hdphim, _⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.cutoff_aestronglyMeasurable hU.measurableSet (hphi.of_le (by simp))
  have hfm := PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.localizedPower_aestronglyMeasurable p.val m
    he.value_memLp.aestronglyMeasurable hphim hv1
  have hgm := PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.localizedGradient_aestronglyMeasurable p.val m
    he.value_memLp.aestronglyMeasurable he.gradient_memLp.aestronglyMeasurable hphim hdphim hv1
  have hGradEq : (∫⁻ t, (∫⁻ x in U, ‖grad (x,t)‖ₑ^p.val) ∂nu) =
      ∫⁻ y, ENNReal.ofReal (‖grad y‖^p.val) ∂omega := by
    rw [← lintegral_prod_symm _ (hgm.enorm.pow_const p.val)]
    apply lintegral_congr
    intro y
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]
  have hGrad : (∫⁻ t, (∫⁻ x in U, ‖grad (x,t)‖ₑ^p.val) ∂nu) ≤ B := by
    rw [hGradEq]
    exact hGt
  have hFubini : (∫⁻ y, ‖f y‖ₑ^(p.val+p.val*(m/PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m)/(n:ℝ)) ∂omega) =
      ∫⁻ t, (∫⁻ x in U, ‖f (x,t)‖ₑ^(p.val+p.val*(m/PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m)/(n:ℝ))) ∂nu :=
    lintegral_prod_symm _ (hfm.enorm.pow_const _)
  have hBbig : B ≤ ENNReal.ofReal ((C+1)*m^(p.val+2)*(sigma-rho)^(-p.val))*
      ∫⁻ y, ENNReal.ofReal (w y^m) ∂PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure sigma := by
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_neg (sub_nonneg.mpr hrs.le), ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (sub_nonneg.mpr hrs.le) _)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Real.rpow_nonneg (zero_le_two.trans hm) _)
  have hPlateau : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall rho) (1-rho) c ≤ omega := by
    apply PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono
    · intro x hx
      change PParabolic.spatialLength x < PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorRadius rho sigma
      have hrad : rho < PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorRadius rho sigma := by dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorRadius]; linarith only [hrs]
      exact lt_of_lt_of_le hx hrad.le
    · intro t ht
      exact ⟨(PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorBottom_lt hab).trans ht.1, ht.2⟩
  have hhr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall rho) (1-rho) c,
      1 ≤ w y ∧ y ∈ PParabolic.Regularity.Internal.LocalEnergy.Moser.singularCylinder rho := by
    have hraw := ae_mono (hPlateau.trans hmus) hr
    have hmem : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) rho) (1-rho) c,
        y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall rho) (1-rho) c := by
      rw [show PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall rho) (1-rho) c =
        (volume.prod volume).restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall rho) (1-rho) c) from
        Measure.prod_restrict _ _]
      exact ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall _).prod isOpen_Ioo).measurableSet
    filter_upwards [hraw, hmem] with y hy hyt
    exact ⟨hy.1, hyt.1, hyt.2.1, hyt.2.2.trans hc⟩
  have hleft : (∫⁻ y, ENNReal.ofReal (w y^(PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.chi n p.val*m+p.val-2))
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall rho) (1-rho) c) ≤
      ∫⁻ y, ‖f y‖ₑ^(p.val+p.val*(m/PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m)/(n:ℝ)) ∂omega := by
    calc
      _ = ∫⁻ y, ‖f y‖ₑ^(p.val+p.val*(m/PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m)/(n:ℝ))
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall rho) (1-rho) c := by
        apply lintegral_congr_ae
        filter_upwards [hhr] with y hy
        have hphi1 : phi y = 1 := PParabolic.Regularity.Internal.LocalEnergy.Moser.singularCutoff_one (by linarith only [hrho]) hrs hy.2
        dsimp only [f, PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.localizedPower]
        rw [hphi1, one_mul, ← ofReal_norm, Real.norm_of_nonneg
          (Real.rpow_nonneg (zero_le_one.trans hy.1) _),
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hy.1) _) hqpos.le,
          ← Real.rpow_mul (zero_le_one.trans hy.1), hexp]
      _ ≤ _ := lintegral_mono' hPlateau (le_refl _)
  calc
    _ ≤ ∫⁻ y, ‖f y‖ₑ^(p.val+p.val*(m/PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m)/(n:ℝ)) ∂omega := hleft
    _ ≤ (S:ℝ≥0∞)*B^(p.val/(n:ℝ))*B := by
      rw [hFubini]
      exact hSob.trans (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hM htheta)) hGrad)
    _ ≤ ENNReal.ofReal ((S:ℝ)+1)*B^(p.val/(n:ℝ))*B :=
      mul_le_mul_left (mul_le_mul_left hSbound _) _
    _ = ENNReal.ofReal ((S:ℝ)+1)*B^(PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.chi n p.val) := by
      rw [show PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.chi n p.val = p.val/(n:ℝ)+1 by dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.chi]; ring,
        ENNReal.rpow_add_of_nonneg _ _ htheta zero_le_one, ENNReal.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_right (ENNReal.rpow_le_rpow hBbig (zero_le_one.trans (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.chi_gt_one hn p.pos).le)) _

end Wiener.LocalEnergy.Moser.Singular
