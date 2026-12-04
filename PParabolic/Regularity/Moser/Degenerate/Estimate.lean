/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Degenerate.High
public import PParabolic.Regularity.Moser.Iteration.Absorption
public import PParabolic.Regularity.Moser.Iteration.EssentialSupremum
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Degenerate
end Wiener.LocalEnergy.Moser.Degenerate


/- Degenerate Moser estimate for every positive `δ` with exponent `p-1`. -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal

namespace Wiener.LocalEnergy.Moser.Degenerate

/-- The Moser estimate, with its literal original weak
subsolution class and constants before state, gradient, height and radii. All
nonlinear energy, quantitative Sobolev, iteration and low-exponent absorption
are proved internally, including outer radius one and top time one. -/
theorem _root_.PParabolic.moser_degenerate (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (delta : ℝ) (hdelta : 0 < delta) :
    ∃ C gamma : ℝ, 0 < C ∧ 0 < gamma ∧
      ∀ (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p (PParabolic.euclideanBall 2) 0 1 v g →
        ∀ M : ℝ,
        (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 2) 0 1, 1 ≤ v y ∧ v y ≤ M) →
        ∀ sigma rho : ℝ, 0 ≤ sigma → sigma < rho → rho ≤ 1 →
        essSup v (PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure sigma) ≤
          (C/(rho-sigma)^gamma *
            ∫ y, v y^(p.val-2+delta) ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure rho)^(1/delta) := by
  by_cases hd2 : 2 ≤ delta
  · exact PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.exists_high_moser_constant n hn p hp delta hd2
  have hdlt : delta < 2 := lt_of_not_ge hd2
  obtain ⟨K, gamma, hK, hgamma, hhigh⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.exists_high_moser_constant n hn p hp 2 le_rfl
  obtain ⟨C, hC, habsorb⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.exists_low_exponent_radius_constant hdelta hdlt hgamma hK
  refine ⟨C^delta, gamma, Real.rpow_pos_of_pos hC _, hgamma, ?_⟩
  intro v g H M hrange sigma rho hs hsr hr
  let F : ℝ → ℝ := fun r => essSup v (PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure r)
  let I := ∫ y, v y^(p.val-2+delta) ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure rho
  have hsub (r : ℝ) (hrt : r ∈ Icc sigma rho) :
      PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) r ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 2) 0 1 :=
    PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.degenerateMeasure_le_source (hrt.2.trans hr)
  have hRange (r : ℝ) (hrt : r ∈ Icc sigma rho) :
      ∀ᵐ y ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure r, 1 ≤ v y ∧ v y ≤ M := ae_mono (hsub r hrt) hrange
  have hmeas (r : ℝ) (hrt : r ∈ Icc sigma rho) : AEStronglyMeasurable v (PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure r) :=
    H.value_aestronglyMeasurable.mono_measure (hsub r hrt)
  have hFs (r : ℝ) (hrt : r ∈ Icc sigma rho) : 1 ≤ F r ∧ F r ≤ M := by
    have hb := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.real_essSup_bounds_of_bounded
      (PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateMeasure_ne_zero (hs.trans hrt.1))
      ((hRange r hrt).mono (fun _ hy => hy.1)) ((hRange r hrt).mono (fun _ hy => hy.2))
    exact ⟨hb.1, hb.2.1⟩
  have hi : Integrable (fun y => v y^(p.val-2+delta)) (PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure rho) :=
    PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.source_power_integrable H.toHasLocalEnergy hrange hr _
  have hI0 : 0 ≤ I := integral_nonneg_of_ae
    ((hRange rho ⟨hsr.le, le_rfl⟩).mono (fun _ hy => Real.rpow_nonneg (zero_le_one.trans hy.1) _))
  have hstep (r s : ℝ) (hrr : sigma ≤ r) (hrs : r < s) (hss : s < rho) :
      F r ≤ (K*(s-r)^(-gamma)*(F s)^(2-delta)*I)^(1/2:ℝ) := by
    have hrmem : r ∈ Icc sigma rho := ⟨hrr, hrs.le.trans hss.le⟩
    have hsmem : s ∈ Icc sigma rho := ⟨hrr.trans hrs.le, hss.le⟩
    have hr0 : 0 ≤ r := hs.trans hrr
    have hs0 : 0 ≤ s := hs.trans hsmem.1
    have hg : 0 < s-r := sub_pos.mpr hrs
    have hhs := hhigh v g H M hrange r s hr0 hrs (hss.le.trans hr)
    rw [show p.val-2+2 = p.val by ring] at hhs
    have hInterpolation := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.integral_power_le_essSup_mul
      (q := p.val-2+delta) (r := 2-delta) (PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateMeasure_ne_zero hs0)
      (hmeas s hsmem) ((hRange s hsmem).mono (fun _ hy => hy.1))
      ((hRange s hsmem).mono (fun _ hy => hy.2)) (sub_pos.mpr hdlt).le
    rw [show p.val-2+delta+(2-delta) = p.val by ring] at hInterpolation
    have hInt : (∫ y, v y^(p.val-2+delta) ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure s) ≤ I :=
      integral_mono_measure (PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateMeasure_mono hss.le)
        ((hRange rho ⟨hsr.le, le_rfl⟩).mono (fun _ hy => Real.rpow_nonneg (zero_le_one.trans hy.1) _)) hi
    have hInterp : (∫ y, v y^p.val ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure s) ≤ (F s)^(2-delta)*I :=
      hInterpolation.trans (mul_le_mul_of_nonneg_left hInt
        (Real.rpow_nonneg (zero_le_one.trans (hFs s hsmem).1) _))
    have hcoef : 0 ≤ K/(s-r)^gamma := (div_pos hK (Real.rpow_pos_of_pos hg _)).le
    have hIp0 : 0 ≤ ∫ y, v y^p.val ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure s := integral_nonneg_of_ae
      ((hRange s hsmem).mono (fun _ hy => Real.rpow_nonneg (zero_le_one.trans hy.1) _))
    calc
      _ ≤ (K/(s-r)^gamma*(∫ y, v y^p.val ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure s))^(1/2:ℝ) := hhs
      _ ≤ (K/(s-r)^gamma*((F s)^(2-delta)*I))^(1/2:ℝ) :=
        Real.rpow_le_rpow (mul_nonneg hcoef hIp0) (mul_le_mul_of_nonneg_left hInterp hcoef) (by norm_num)
      _ = _ := by
        congr 1
        rw [div_eq_mul_inv, ← Real.rpow_neg hg.le]
        ring
  have hbound := habsorb (M := F) (I := I) (B := M) hsr hI0
    (fun r hrt => zero_le_one.trans (hFs r ⟨hrt.1, hrt.2.le⟩).1)
    (fun r hrt => (hFs r ⟨hrt.1, hrt.2.le⟩).2) hstep
  rwa [PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.product_bound_eq_root hC (sub_pos.mpr hsr) hdelta hI0] at hbound

/-- Assuming a local weak subsolution and the stated almost-everywhere bounds,
the degenerate Moser estimate gives the unrooted exponent `p-1` bound. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.exists_pminusone_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p (PParabolic.euclideanBall 2) 0 1 v g →
        ∀ M : ℝ,
        (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 2) 0 1, 1 ≤ v y ∧ v y ≤ M) →
        essSup v (PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure 0) ≤
          C * ∫ y, v y^(p.val-1) ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (1/2) := by
  obtain ⟨C, gamma, hC, _, hfull⟩ := PParabolic.moser_degenerate n hn p hp 1 zero_lt_one
  refine ⟨C/(1/2:ℝ)^gamma, div_pos hC (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  intro v g H M hrange
  have h := hfull v g H M hrange 0 (1/2) le_rfl (by norm_num) (by norm_num)
  simpa only [show p.val-2+1 = p.val-1 by ring, sub_zero, one_div_one, Real.rpow_one] using h

end Wiener.LocalEnergy.Moser.Degenerate
