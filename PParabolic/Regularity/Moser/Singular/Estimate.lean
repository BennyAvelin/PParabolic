/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Singular.Step
public import PParabolic.Regularity.Moser.Iteration.Radius
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Singular
end Wiener.LocalEnergy.Moser.Singular


/-! The complete source singular L2 Moser estimate, with exact exponents. -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener.LocalEnergy.Moser.Singular

/-- The singular Moser estimate. The constant depends only on
n and p and is selected before solution, height and cylinder radii. The original
weak solution class supplies every testing, energy and iteration ingredient. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.exists_singular_moser_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpLow : 2 * (n : ℝ) / (n + 1) < p.val)
    (hpHigh : p.val < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : PParabolic.Space n × ℝ → ℝ)
      (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (M : ℝ),
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.euclideanBall 1) 0 1 w g →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 1) 0 1, 1 ≤ w y ∧ w y ≤ M) →
      ∀ rho sigma : ℝ, 1/2 ≤ rho → rho < sigma → sigma ≤ 3/4 →
      essSup w (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall rho) (1-rho) 1) ≤
        C * (sigma-rho)^(-PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gapExponent n p.val) *
          (∫ y, w y^(2 : ℝ)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall sigma) (1-sigma) 1)^PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.beta n p.val := by
  obtain ⟨S, E, hS, hE, hstep⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.exists_singular_step_constants n hn p hpHigh
  let C := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.radiusMoserConstant (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.chi n p.val) 2 (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.rstar n p.val) p.val (p.val+2) S E
  refine ⟨C, PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.radiusMoserConstant_pos .., ?_⟩
  intro w g M H hr rho sigma hrho hrs hsigma
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hn)
  have hLambda : 0 < PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val := PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.lambda_pos hpLow
  have hrstar : PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.rstar n p.val < 2 := (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.rstar_lt_one p.pos hpLow).trans (by norm_num)
  have hrstar0 : 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.rstar n p.val := div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hpHigh.le)) p.pos.le
  have hFinite (r : ℝ) : IsFiniteMeasure (PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure (n := n) r) := by
    let : IsFiniteMeasure (volume.restrict (PParabolic.euclideanBall (n := n) r)) :=
      isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall r).measure_lt_top.ne
    let : IsFiniteMeasure (volume.restrict (Ioo (1-r) 1)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    infer_instance
  have hsub (r : ℝ) (hr : r ∈ Icc rho sigma) : PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure (n := n) r ≤
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 1) 0 1 := by
    have hr1 : r ≤ 1 := hr.2.trans (hsigma.trans (by norm_num))
    apply PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono
    · intro x hx
      exact lt_of_lt_of_le hx hr1
    · intro t ht
      exact ⟨(sub_nonneg.mpr hr1).trans_lt ht.1, ht.2⟩
  have hmeas (r : ℝ) (hrt : r ∈ Icc rho sigma) : AEStronglyMeasurable w (PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure r) :=
    H.value_aestronglyMeasurable.mono_measure (hsub r hrt)
  have hRange (r : ℝ) (hrt : r ∈ Icc rho sigma) :
      ∀ᵐ y ∂PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure r, 1 ≤ w y ∧ w y ≤ M := ae_mono (hsub r hrt) hr
  have hmono (r s : ℝ) (_hr : rho ≤ r) (hrs : r ≤ s) (_hs : s ≤ sigma) :
      PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure (n := n) r ≤ PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure s := by
    apply PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono
    · intro x hx
      exact lt_of_lt_of_le hx hrs
    · intro t ht
      exact ⟨(sub_le_sub_left hrs 1).trans_lt ht.1, ht.2⟩
  have hRealStep (r s m : ℝ) (hrr : rho ≤ r) (hrs' : r < s) (hss : s ≤ sigma)
      (hm : (2:ℝ) ≤ m) :
      (∫ y, w y^(PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.chi n p.val*m+(1-PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.chi n p.val)*PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.rstar n p.val) ∂PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure r) ≤
        S*(E*m^(p.val+2)*(s-r)^(-p.val)*(∫ y, w y^m ∂PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure s))^(PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.chi n p.val) := by
    have hrmem : r ∈ Icc rho sigma := ⟨hrr, hrs'.le.trans hss⟩
    have hsmem : s ∈ Icc rho sigma := ⟨hrr.trans hrs'.le, hss⟩
    let := hFinite r
    let := hFinite s
    have hr1 := (hRange r hrmem).mono (fun _ hy => hy.1)
    have hrM := (hRange r hrmem).mono (fun _ hy => hy.2)
    have hs1 := (hRange s hsmem).mono (fun _ hy => hy.1)
    have hsM := (hRange s hsmem).mono (fun _ hy => hy.2)
    have hi := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.integrable_rpow_of_bounded (hmeas r hrmem) hr1 hrM
      (r := PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.chi n p.val*m+p.val-2)
    have hj := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.integrable_rpow_of_bounded (hmeas s hsmem) hs1 hsM (r := m)
    have hi0 : ∀ᵐ y ∂PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure r, 0 ≤ w y^(PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.chi n p.val*m+p.val-2) :=
      hr1.mono (fun _ hy => Real.rpow_nonneg (zero_le_one.trans hy) _)
    have hj0 : ∀ᵐ y ∂PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure s, 0 ≤ w y^m :=
      hs1.mono (fun _ hy => Real.rpow_nonneg (zero_le_one.trans hy) _)
    have hI0 : 0 ≤ ∫ y, w y^m ∂PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure s := integral_nonneg_of_ae hj0
    have hcoef0 : 0 ≤ E*m^(p.val+2)*(s-r)^(-p.val) :=
      mul_nonneg (mul_nonneg (zero_le_one.trans hE) (Real.rpow_nonneg (zero_le_two.trans hm) _))
        (Real.rpow_nonneg (sub_nonneg.mpr hrs'.le) _)
    have hR0 : 0 ≤ S*(E*m^(p.val+2)*(s-r)^(-p.val)*(∫ y, w y^m ∂PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure s))^(PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.chi n p.val) :=
      mul_nonneg (zero_le_one.trans hS) (Real.rpow_nonneg (mul_nonneg hcoef0 hI0) _)
    have ht := hstep w g M H hr r s m (hrho.trans hrr) hrs' (hss.trans hsigma) hm
    rw [← ofReal_integral_eq_lintegral_ofReal hi hi0,
      ← ofReal_integral_eq_lintegral_ofReal hj hj0,
      ← ENNReal.ofReal_mul hcoef0,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hcoef0 hI0)
        (zero_le_one.trans (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.chi_gt_one hn p.pos).le),
      ← ENNReal.ofReal_mul (zero_le_one.trans hS)] at ht
    rw [PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.affine_increment hn0.ne' p.pos.ne']
    simpa only [add_sub_assoc] using (ENNReal.ofReal_le_ofReal_iff hR0).mp ht
  have hbound := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.radius_moser (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.chi_gt_one hn p.pos) hrstar0 hrstar
    (by norm_num : (1:ℝ) ≤ 2) (by linarith only [p.pos] : 0 ≤ p.val+2) hS hE hrs
    (fun r _ => hFinite r) hmeas hmono
    (fun r hrt => (hRange r hrt).mono (fun _ hy => hy.1))
    (fun r hrt => (hRange r hrt).mono (fun _ hy => hy.2)) hRealStep
  have hden : p.val + PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val ≠ 0 := (add_pos p.pos hLambda).ne'
  rw [PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.exact_gap_coefficient hn0.ne' p.pos.ne' hden, ← PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.beta_eq_inv p.pos.ne'] at hbound
  have hrho0 : 0 < rho := (by norm_num : (0:ℝ) < 1/2).trans_le hrho
  have hBallPos : 0 < volume (PParabolic.euclideanBall (n := n) rho) :=
    (PParabolic.Analysis.isOpen_euclideanBall rho).measure_pos volume ⟨0, by
      simpa only [PParabolic.euclideanBall, Set.mem_ofPred_eq, PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVec,
        WithLp.toLp_zero, norm_zero] using hrho0⟩
  have hTimePos : 0 < volume (Ioo (1-rho) 1) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith only [hrho0])
  have hmass : PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure (n := n) rho Set.univ ≠ 0 := by
    dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ]
    exact mul_ne_zero hBallPos.ne' hTimePos.ne'
  have hnonzero : PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure (n := n) rho ≠ 0 := fun hz => hmass (by rw [hz]; rfl)
  exact PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.real_essSup_le_of_one_le_of_ae_le hnonzero
    ((hRange rho ⟨le_rfl, hrs.le⟩).mono (fun _ hy => hy.1)) hbound

end Wiener.LocalEnergy.Moser.Singular
