/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Power.CompactCutoff
public import PParabolic.Regularity.Moser.Singular.Integrability
public import PParabolic.Regularity.Moser.Singular.Distribution
public import PParabolic.Regularity.Moser.Singular.Density
public import PParabolic.Regularity.Power.RangeRhsFinite
public import PParabolic.Regularity.Power.Scalarization
public import PParabolic.Regularity.Power.Bottom
public import PParabolic.Regularity.LocalEnergy.Weak.Renormalized.Power
import PParabolic.Equation.Weak.Basic.Restriction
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


/-! Original-source power Caccioppoli for the actual smooth range exhaustion.
The weak nonlinear inequality, admissibility and all real integrabilities are
produced internally. No energy estimate or stronger time class is assumed. -/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff

namespace Wiener.LocalEnergy.Moser.Singular
open Wiener.LocalEnergy.Power

open SobolevTruncation

/-- One constant works for all original weak subsolutions, all epsilon and
all actual range thresholds. This is an original-data energy estimate; the
range exhaustion is removed in the full source theorem. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.exists_power_range_caccioppoli_constant (p : PParabolic.Exponent) (hp : p.val ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (D : Set (PParabolic.Space n)) (b T : ℝ)
      (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsOpen D → PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T v g →
      ∀ U : Set (PParabolic.Space n), IsOpen U → IsCompact (closure U) → closure U ⊆ D →
      ∀ a c : ℝ, b < a → a < c → c < T → ∀ M : ℝ,
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 1 ≤ v y ∧ v y ≤ M) →
      ∀ eps : ℝ, 1 ≤ eps → ∀ phi : PParabolic.Space n × ℝ → ℝ,
      ContDiffOn ℝ ∞ phi (univ ×ˢ Ioo a c) →
      (∀ y ∈ PParabolic.spaceTimeCylinder U a c, 0 ≤ phi y ∧ phi y ≤ 1) →
      (∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ U) →
      (∃ d : ℝ, a < d ∧ ∀ x ∈ U, ∀ t ∈ Ioo a (min c d), phi (x,t) = 0) →
      (∫⁻ y, ENNReal.ofReal (v y ^ (1+eps) *
        (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖ ^ p.val + |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|))
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) ≠ ⊤ →
      ∀ delta : ℝ, 0 < delta →
      let psi : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 delta (phi y)
      essSup (fun t => ∫ x in U, v (x,t) ^ (1+eps) * psi (x,t) ^ p.val)
          (volume.restrict (Ioo a c)) +
        (∫ y, v y ^ (eps-1) * ‖g y‖ ^ p.val * psi y ^ p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) ≤
        (C * (1+eps)) *
          ∫ y, v y ^ (1+eps) *
            (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient psi y‖ ^ p.val + |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative psi y|)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c := by
  obtain ⟨C0, hC0, hLower⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.exists_density_lower_constant p hp
  refine ⟨2*C0+2*p.val, by linarith only [hC0, p.pos], ?_⟩
  intro n D b T v g _hD H U hU hc hUD a c hba hac hcT M hr eps heps_ge phi hphi
    hphi01 hsphi hbottom hR delta hdelta
  have heps : 0 < eps := zero_lt_one.trans_le heps_ge
  let mu : Measure (PParabolic.Space n) := volume.restrict U
  let nu : Measure ℝ := volume.restrict (Ioo a c)
  let omega := mu.prod nu
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr
    (hc.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure nu := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hmu : omega = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c := rfl
  have hmem : ∀ᵐ y ∂omega, y ∈ PParabolic.spaceTimeCylinder U a c := by
    rw [hmu, show PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c = volume.restrict (PParabolic.spaceTimeCylinder U a c) from
      Measure.prod_restrict U (Ioo a c)]
    exact ae_restrict_mem (hU.prod isOpen_Ioo).measurableSet
  have hphi01ae : ∀ᵐ y ∂omega, 0 ≤ phi y ∧ phi y ≤ 1 := hmem.mono (fun y hy => hphi01 y hy)
  have hm : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hUD)
      (fun _ ht => ⟨hba.trans ht.1, ht.2.trans hcT⟩)
  have hrU : ∀ᵐ y ∂omega, 1 ≤ v y ∧ v y ≤ M := ae_mono hm hr
  have he := H.toHasLocalEnergy.localEnergy U hU hc hUD a c hba hac hcT
  have hv1 : ∀ᵐ y ∂omega, 1 ≤ v y := hrU.mono (fun _ hy => hy.1)
  have hS : IsOpen ((univ : Set (PParabolic.Space n)) ×ˢ Ioo a c) := isOpen_univ.prod isOpen_Ioo
  have hphiDiff {y : PParabolic.Space n × ℝ} (hy : y ∈ PParabolic.spaceTimeCylinder U a c) : DifferentiableAt ℝ phi y :=
    (hphi.differentiableOn (by simp)).differentiableAt (hS.mem_nhds ⟨mem_univ _, hy.2⟩)
  obtain ⟨hphim, hdphim, hdtphim⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.cutoff_aestronglyMeasurable hU.measurableSet
    (hphi.of_le (by simp))
  obtain ⟨_, _, _, _, _, _, hRorig, _, _⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.source_power_integrability hp H hU hc hUD
    hba hac hcT heps hr (hphi.of_le (by simp)) hphi01ae hR
  let psi : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 delta (phi y)
  have hpsi : ContDiffOn ℝ ∞ psi (univ ×ˢ Ioo a c) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Power.positiveApprox_contDiff 0 delta).comp_contDiffOn hphi
  have hpsi01 : ∀ᵐ y ∂omega, 0 ≤ psi y ∧ psi y ≤ 1 := by
    filter_upwards [hphi01ae] with y hy
    exact ⟨(PParabolic.Regularity.Internal.LocalEnergy.Power.positiveApprox_bounds hy.1).1, (PParabolic.Regularity.Internal.LocalEnergy.Power.positiveApprox_bounds hy.1).2.trans hy.2⟩
  have hw := PParabolic.Regularity.Internal.LocalEnergy.Power.aestronglyMeasurable_rpow_of_one_le he.value_memLp.aestronglyMeasurable hv1
    (1+eps)
  have hw0 : ∀ᵐ y ∂omega, 0 ≤ v y ^ (1+eps) :=
    hv1.mono (fun _ hy => Real.rpow_nonneg (zero_le_one.trans hy) _)
  obtain ⟨hRtrunc, _⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.integrable_power_rhs_range p delta hw hphim hdphim hdtphim hw0 hRorig
  have hRtruncEq : (fun y => v y ^ (1+eps) *
      (‖PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 delta (phi y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖ ^ p.val +
        |PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 delta (phi y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|)) =ᵐ[omega]
      fun y => v y ^ (1+eps) *
        (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient psi y‖ ^ p.val + |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative psi y|) := by
    filter_upwards [hmem] with y hy
    change _ = v y ^ (1+eps) *
      (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z => PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 delta (phi z)) y‖ ^ p.val +
        |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun z => PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 delta (phi z)) y|)
    rw [PParabolic.Regularity.Internal.LocalEnergy.Power.testSpatialGradient_positiveApprox (hphiDiff hy) delta,
      PParabolic.Regularity.Internal.LocalEnergy.Power.testTimeDerivative_positiveApprox (hphiDiff hy) delta]
  have hRpsi := hRtrunc.congr hRtruncEq
  have hRpsi0 : ∀ᵐ y ∂omega, 0 ≤ v y ^ (1+eps) *
      (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient psi y‖ ^ p.val + |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative psi y|) := by
    filter_upwards [hw0] with y hy
    exact mul_nonneg hy (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _))
  have hRpsiFinite := (lintegral_ofReal_ne_top_iff_integrable hRpsi.aestronglyMeasurable hRpsi0).mpr hRpsi
  obtain ⟨BE, _, hei, hEi, hEb, hgi, _, _, _⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.source_power_integrability hp H hU hc hUD
    hba hac hcT heps hr (hpsi.of_le (by simp)) hpsi01 hRpsiFinite
  obtain ⟨_, hdpsim, hdtpsim⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.cutoff_aestronglyMeasurable hU.measurableSet
    (hpsi.of_le (by simp))
  obtain ⟨hri, hsi⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.integrable_weighted_cutoff_errors p hw hdpsim hdtpsim hw0 hRpsi
  let e : PParabolic.Space n × ℝ → ℝ := fun y => v y ^ (1+eps) * psi y ^ p.val
  let ge : PParabolic.Space n × ℝ → ℝ := fun y => v y ^ (eps-1) * ‖g y‖ ^ p.val * psi y ^ p.val
  let r : PParabolic.Space n × ℝ → ℝ := fun y => v y ^ (1+eps) * ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient psi y‖ ^ p.val
  let s : PParabolic.Space n × ℝ → ℝ := fun y => v y ^ (1+eps) * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative psi y|
  let E : ℝ → ℝ := fun t => ∫ x, e (x,t) ∂mu
  let G : ℝ → ℝ := fun t => ∫ x, ge (x,t) ∂mu
  let P : ℝ → ℝ := fun t => ∫ x, r (x,t) ∂mu
  let Q : ℝ → ℝ := fun t => ∫ x, s (x,t) ∂mu
  have hGpos : ∀ᵐ y ∂omega, 0 ≤ ge y := by
    filter_upwards [hv1, hpsi01] with y hy hpy
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hy) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg hpy.1 _)
  have hPpos : ∀ᵐ y ∂omega, 0 ≤ r y := by
    filter_upwards [hw0] with y hy
    exact mul_nonneg hy (Real.rpow_nonneg (norm_nonneg _) _)
  have hQpos : ∀ᵐ y ∂omega, 0 ≤ s y := by
    filter_upwards [hw0] with y hy
    exact mul_nonneg hy (abs_nonneg _)
  have hGt0 : ∀ᵐ t ∂nu, 0 ≤ G t := (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hGpos).mono
    (fun _ ht => integral_nonneg_of_ae ht)
  have hPt0 : ∀ᵐ t ∂nu, 0 ≤ P t := (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hPpos).mono
    (fun _ ht => integral_nonneg_of_ae ht)
  have hQt0 : ∀ᵐ t ∂nu, 0 ≤ Q t := (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hQpos).mono
    (fun _ ht => integral_nonneg_of_ae ht)
  have hGcc : ∀ᵐ t ∂volume.restrict (Icc a c), 0 ≤ G t :=
    ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc hGt0
  have hPcc : ∀ᵐ t ∂volume.restrict (Icc a c), 0 ≤ P t :=
    ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc hPt0
  have hQcc : ∀ᵐ t ∂volume.restrict (Icc a c), 0 ≤ Q t :=
    ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc hQt0
  obtain ⟨d, had, hbottom⟩ := hbottom
  have had0 : a < min c d := lt_min hac had
  have hpsiBottom : ∀ y ∈ U ×ˢ Ioo a (min c d), psi y = 0 := by
    intro y hy
    change PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 delta (phi y) = 0
    rw [hbottom y.1 hy.1 y.2 hy.2]
    exact PParabolic.Regularity.Internal.LocalEnergy.Power.positiveApprox_zero_of_le hdelta hdelta.le
  have hzero : ∀ᵐ t ∂volume.restrict (Ioo a (min c d)),
      E t = 0 ∧ G t = 0 ∧ P t = 0 ∧ Q t = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hz := PParabolic.Regularity.Internal.LocalEnergy.Power.power_slices_bottom_zero p (eps := eps) (v := v) (g := g) hU hpsiBottom ht
    have hz' := PParabolic.Regularity.Internal.LocalEnergy.Power.power_slices_bottom_zero p (eps := 2 + eps - p.val) (v := v) (g := g)
      hU hpsiBottom ht
    have hexp : p.val - 1 + (2 + eps - p.val) = 1 + eps := by ring
    exact ⟨hz.1, hz.2.1, by simpa only [hexp] using hz'.2.2.1,
      by simpa only [hexp] using hz'.2.2.2⟩
  have Hinner := (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution.Internal.restrict (h := H) (subset_closure.trans hUD) hba.le hcT.le)
  have hweak (theta : ℝ → ℝ) (htheta : ContDiff ℝ ∞ theta)
      (hctheta : HasCompactSupport theta) (hstheta : tsupport theta ⊆ Ioo a c)
      (htheta0 : ∀ t, 0 ≤ theta t) :
      (∫ t in Ioo a c, ((eps/2)*G t-C0*eps^(1-p.val)*P t-(p.val/(1+eps))*Q t)*theta t) ≤
        ∫ t in Ioo a c, (E t/(1+eps))*deriv theta t := by
    obtain ⟨hqc, hcq, hsq, hq0⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.compact_range_power_cutoff p hc hphi hsphi hdelta
      htheta hctheta hstheta htheta0
    let q : PParabolic.Space n × ℝ → ℝ := fun y => theta y.2 * psi y ^ p.val
    obtain ⟨hbody, hbody0⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.Renormalized.source_power_renormalized_distribution
      hU hac Hinner hrU heps q hqc hcq hsq hq0
    obtain ⟨hlow, hscalar⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.integral_absorbed_density (μ := mu) (ν := nu)
      hei hgi hri hsi (eps/2) (C0*eps^(1-p.val)) (p.val/(1+eps)) (1+eps) htheta hctheta
    have hpoint : (fun y => -(e y/(1+eps))*deriv theta y.2 + theta y.2*
        ((eps/2)*ge y-C0*eps^(1-p.val)*r y-(p.val/(1+eps))*s y)) ≤ᵐ[omega]
        fun y => -(v y^(1+eps)/(1+eps))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y +
          eps*q y*v y^(eps-1)*‖g y‖^p.val +
          v y^eps*inner ℝ (PParabolic.Equation.pFlux p (g y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q y) := by
      filter_upwards [hmem, hrU, hpsi01] with y hy hvy hpy
      have hpsidiff : DifferentiableAt ℝ psi y :=
        (hpsi.differentiableOn (by simp)).differentiableAt (hS.mem_nhds ⟨mem_univ _,hy.2⟩)
      have hcomp := hLower n psi theta y (g y) eps (v y) hpsidiff
        (htheta.differentiable (by simp) _) heps hvy.1 hpy.1 hpy.2 (htheta0 _)
      calc
        _ = -(v y^(1+eps)/(1+eps))*psi y^p.val*deriv theta y.2 + theta y.2*
            ((eps/2)*v y^(eps-1)*‖g y‖^p.val*psi y^p.val -
              C0*eps^(1-p.val)*v y^(1+eps)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient psi y‖^p.val -
              (p.val/(1+eps))*v y^(1+eps)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative psi y|) := by
          dsimp only [e, ge, r, s]
          ring
        _ ≤ _ := hcomp
    have hnonpos := (integral_mono_ae hlow hbody hpoint).trans hbody0
    have hdiff : (∫ t, theta t*((eps/2)*G t-C0*eps^(1-p.val)*P t-(p.val/(1+eps))*Q t) ∂nu) -
        (∫ t, (E t/(1+eps))*deriv theta t ∂nu) ≤ 0 := by
      rw [← hscalar]
      exact hnonpos
    calc
      _ = ∫ t, theta t*((eps/2)*G t-C0*eps^(1-p.val)*P t-(p.val/(1+eps))*Q t) ∂nu := by
        apply integral_congr_ae
        exact ae_of_all nu (fun t => mul_comm _ _)
      _ ≤ _ := sub_nonpos.mp hdiff
  have hestimate := PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.energy_add_le_of_distribution hac had0 p.one_lt heps_ge hC0
    hEi.aestronglyMeasurable (hEb.mono (fun _ ht => ht.2)) (hEb.mono (fun _ ht => ht.1))
    hgi.integral_prod_right hri.integral_prod_right hsi.integral_prod_right hGcc hPcc hQcc
    hzero hweak
  have hGfull : (∫ t in a..c, G t) = ∫ y, ge y ∂omega := by
    rw [intervalIntegral.integral_of_le hac.le, integral_Ioc_eq_integral_Ioo]
    exact (integral_prod_symm ge hgi).symm
  have hPfull : (∫ t in a..c, P t) = ∫ y, r y ∂omega := by
    rw [intervalIntegral.integral_of_le hac.le, integral_Ioc_eq_integral_Ioo]
    exact (integral_prod_symm r hri).symm
  have hQfull : (∫ t in a..c, Q t) = ∫ y, s y ∂omega := by
    rw [intervalIntegral.integral_of_le hac.le, integral_Ioc_eq_integral_Ioo]
    exact (integral_prod_symm s hsi).symm
  have hRfull : (∫ t in a..c, P t) + (∫ t in a..c, Q t) =
      ∫ y, v y^(1+eps)*
        (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient psi y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative psi y|) ∂omega := by
    have hri' : Integrable r omega := hri
    have hsi' : Integrable s omega := hsi
    rw [hPfull, hQfull, ← integral_add hri' hsi']
    apply integral_congr_ae
    exact ae_of_all omega (fun y => (mul_add _ _ _).symm)
  rw [hGfull, hRfull] at hestimate
  change essSup E nu + (∫ y, ge y ∂omega) ≤
    ((2*C0+2*p.val) * (1+eps)) *
      ∫ y, v y^(1+eps)*
        (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient psi y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative psi y|) ∂omega
  calc
    _ ≤ (2*C0+2*p.val) * ((1+eps)) *
        (∫ y, v y^(1+eps)*
          (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient psi y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative psi y|) ∂omega) := hestimate
    _ = _ := by ring

end Wiener.LocalEnergy.Moser.Singular
