/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Degenerate.Step
public import PParabolic.Regularity.Moser.Iteration.Radius
public import PParabolic.Regularity.Moser.Cutoff.Measures
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Degenerate
end Wiener.LocalEnergy.Moser.Degenerate


/-! Degenerate Moser closure for every initial exponent at least two. -/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener.LocalEnergy.Moser.Degenerate

/-- Scalar rewriting into the literal rooted source form. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.product_bound_eq_root {K gap gamma delta I : ℝ}
    (hK : 0 < K) (hgap : 0 < gap) (hdelta : 0 < delta) (hI : 0 ≤ I) :
    K*gap^(-(gamma/delta))*I^(delta⁻¹) =
      (K^delta/gap^gamma*I)^(1/delta) := by
  conv_rhs => rw [div_eq_mul_inv, ← Real.rpow_neg hgap.le]
  rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hK.le _)
      (Real.rpow_nonneg hgap.le _)) hI,
    Real.mul_rpow (Real.rpow_nonneg hK.le _) (Real.rpow_nonneg hgap.le _),
    ← Real.rpow_mul hK.le, ← Real.rpow_mul hgap.le,
    show delta*(1/delta) = 1 by field_simp [hdelta.ne'],
    Real.rpow_one, show (-gamma)*(1/delta) = -(gamma/delta) by ring,
    one_div]

/-- Every outer source cylinder, including radius one, is a restriction of Q1. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.degenerateMeasure_le_source {n : ℕ} {r : ℝ} (hr : r ≤ 1) :
    PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) r ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 2) 0 1 := by
  calc
    _ ≤ PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) 1 := PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateMeasure_mono hr
    _ = _ := by norm_num only [PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure, add_self_div_two, add_zero,
      one_add_one_eq_two, sub_self, zero_div]

/-- Source Moser estimate for all high initial exponents, proved from the
literal PDE step, all exponent products and the actual essential-supremum limit. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.exists_high_moser_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (delta : ℝ) (hdelta : 2 ≤ delta) :
    ∃ C gamma : ℝ, 0 < C ∧ 0 < gamma ∧
      ∀ (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p (PParabolic.euclideanBall 2) 0 1 v g →
        ∀ M : ℝ,
        (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 2) 0 1,
          1 ≤ v y ∧ v y ≤ M) →
        ∀ sigma rho : ℝ, 0 ≤ sigma → sigma < rho → rho ≤ 1 →
        essSup v (PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure sigma) ≤
          (C/(rho-sigma)^gamma *
            ∫ y, v y^(p.val-2+delta) ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure rho)^(1/delta) := by
  obtain ⟨S, E, hS, hE, hstep⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.exists_degenerate_step_constants n hn p hp
  let a := PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.iterationGain n p
  have hk := (PParabolic.FunctionSpaces.Internal.moser_sobolev_exponents_valid hn p).1
  have ha : 1 < a := by
    change 1 < 1+(PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p-1)/PParabolic.FunctionSpaces.Internal.moserSobolevKappa n p
    exact lt_add_of_pos_right 1 (div_pos (sub_pos.mpr hk) (zero_lt_one.trans hk))
  have hd : 0 < delta := lt_of_lt_of_le (by norm_num) hdelta
  let m0 := p.val-2+delta
  let K := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.radiusMoserConstant a m0 (p.val-2) p.val (2*p.val) S E
  let gamma := p.val*a/(a-1)
  have hK : 0 < K := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.radiusMoserConstant_pos ..
  have hgamma : 0 < gamma := div_pos (mul_pos p.pos (zero_lt_one.trans ha)) (sub_pos.mpr ha)
  refine ⟨K^delta, gamma, Real.rpow_pos_of_pos hK _, hgamma, ?_⟩
  intro v g H M hrange sigma rho hs hsr hr
  have hsub (r : ℝ) (hrt : r ∈ Icc sigma rho) :
      PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) r ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 2) 0 1 :=
    PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.degenerateMeasure_le_source (hrt.2.trans hr)
  have hmeas (r : ℝ) (hrt : r ∈ Icc sigma rho) : AEStronglyMeasurable v (PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure r) :=
    H.value_aestronglyMeasurable.mono_measure (hsub r hrt)
  have hRange (r : ℝ) (hrt : r ∈ Icc sigma rho) :
      ∀ᵐ y ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure r, 1 ≤ v y ∧ v y ≤ M := ae_mono (hsub r hrt) hrange
  have hRealStep (r s m : ℝ) (hrr : sigma ≤ r) (hrs : r < s) (hss : s ≤ rho)
      (hm : m0 ≤ m) :
      (∫ y, v y^(a*m+(1-a)*(p.val-2)) ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure r) ≤
        S*(E*m^(2*p.val)*(s-r)^(-p.val)*(∫ y, v y^m ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure s))^a := by
    have hrmem : r ∈ Icc sigma rho := ⟨hrr, hrs.le.trans hss⟩
    have hsmem : s ∈ Icc sigma rho := ⟨hrr.trans hrs.le, hss⟩
    have hr1 := (hRange r hrmem).mono (fun _ hy => hy.1)
    have hs1 := (hRange s hsmem).mono (fun _ hy => hy.1)
    have hi : Integrable (fun y => v y^(a*m+(1-a)*(p.val-2))) (PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure r) :=
      PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.source_power_integrable H.toHasLocalEnergy hrange (hrmem.2.trans hr) (a*m+(1-a)*(p.val-2))
    have hi0 : ∀ᵐ y ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure r, 0 ≤ v y^(a*m+(1-a)*(p.val-2)) :=
      hr1.mono (fun _ hy => Real.rpow_nonneg (zero_le_one.trans hy) _)
    have hI0 : 0 ≤ ∫ y, v y^m ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure s := integral_nonneg_of_ae
      (hs1.mono (fun _ hy => Real.rpow_nonneg (zero_le_one.trans hy) _))
    have hmp : p.val ≤ m := by dsimp only [m0] at hm; linarith only [hm, hdelta]
    have hbase0 : 0 ≤ E*m^(2*p.val)*(s-r)^(-p.val)*(∫ y, v y^m ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure s) :=
      mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hE)
        (Real.rpow_nonneg (p.pos.le.trans hmp) _)) (Real.rpow_nonneg (sub_pos.mpr hrs).le _)) hI0
    have hR0 : 0 ≤ S*(E*m^(2*p.val)*(s-r)^(-p.val)*(∫ y, v y^m ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure s))^a :=
      mul_nonneg (zero_le_one.trans hS) (Real.rpow_nonneg hbase0 _)
    have ht := hstep v g M H hrange r s m (hs.trans hrr) hrs (hss.trans hr) hmp
    change (∫⁻ y, ENNReal.ofReal (v y^(a*m+(1-a)*(p.val-2))) ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure r) ≤
      ENNReal.ofReal S*ENNReal.ofReal (E*m^(2*p.val)*(s-r)^(-p.val)*(∫ y, v y^m ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure s))^a at ht
    rw [← ofReal_integral_eq_lintegral_ofReal hi hi0,
      ENNReal.ofReal_rpow_of_nonneg hbase0 (zero_le_one.trans ha.le),
      ← ENNReal.ofReal_mul (zero_le_one.trans hS)] at ht
    exact (ENNReal.ofReal_le_ofReal_iff hR0).mp ht
  have hbound := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.radius_moser ha (sub_pos.mpr hp).le
    (by dsimp only [m0]; linarith only [hd] : p.val-2 < m0)
    (by dsimp only [m0]; linarith only [hp, hdelta] : 1 ≤ m0)
    (by positivity : 0 ≤ 2*p.val) hS hE hsr
    (fun r _ => PParabolic.Regularity.Internal.LocalEnergy.Moser.isFiniteMeasure_degenerateMeasure n r) hmeas
    (fun r s _ hrs _ => PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateMeasure_mono hrs)
    (fun r hrt => (hRange r hrt).mono (fun _ hy => hy.1))
    (fun r hrt => (hRange r hrt).mono (fun _ hy => hy.2)) hRealStep
  have hden : m0-(p.val-2) = delta := by dsimp only [m0]; ring
  rw [hden] at hbound
  have hexp : p.val*a/(delta*(a-1)) = gamma/delta := by dsimp only [gamma]; field_simp
  rw [hexp] at hbound
  have hI0 : 0 ≤ ∫ y, v y^m0 ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure rho := integral_nonneg_of_ae
    ((hRange rho ⟨hsr.le, le_rfl⟩).mono (fun _ hy => Real.rpow_nonneg (zero_le_one.trans hy.1) _))
  have hsup := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.real_essSup_le_of_one_le_of_ae_le (PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateMeasure_ne_zero hs)
    ((hRange sigma ⟨le_rfl, hsr.le⟩).mono (fun _ hy => hy.1)) hbound
  rwa [PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.product_bound_eq_root hK (sub_pos.mpr hsr) hd hI0] at hsup

end Wiener.LocalEnergy.Moser.Degenerate
