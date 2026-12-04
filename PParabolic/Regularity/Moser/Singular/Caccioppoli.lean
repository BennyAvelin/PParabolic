/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Singular.RangeEstimate
public import PParabolic.Regularity.Power.RangeEnergy
public import PParabolic.Regularity.Power.RealPassage
public import PParabolic.Equation.Weak.EnergyPassage.RealToExtended
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Singular
end Wiener.LocalEnergy.Moser.Singular


/-! Full power Caccioppoli for bounded singular local distributional subsolutions.
The original cutoff has only slice-wise spatial support and bottom vanishing.
Range exhaustion removes all artificial common-support restrictions. -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff

namespace Wiener.LocalEnergy.Moser.Singular
open Wiener.LocalEnergy.Power
open SobolevTruncation

/-- Singular power Caccioppoli on the original local distributional source class.
The constant is chosen before all solution, height, epsilon, cylinder and
cutoff data. Extended integrals include the infinite-RHS case faithfully. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.exists_power_caccioppoli_constant (n : ℕ) (_hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : p.val ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)) (b T : ℝ)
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
      essSup (fun t => ∫⁻ x in U, ENNReal.ofReal
        (v (x,t) ^ (1+eps) * phi (x,t) ^ p.val)) (volume.restrict (Ioo a c)) +
        (∫⁻ y, ENNReal.ofReal (v y ^ (eps-1) * ‖g y‖ ^ p.val * phi y ^ p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) ≤
        ENNReal.ofReal (C * (1+eps)) *
          ∫⁻ y, ENNReal.ofReal (v y ^ (1+eps) *
            (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖ ^ p.val + |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|))
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c := by
  obtain ⟨C, hC, hRange⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.exists_power_range_caccioppoli_constant p hp
  refine ⟨C, hC, ?_⟩
  intro D b T v g hD H U hU hc hUD a c hba hac hcT M hr eps heps_ge phi hphi
    hphi01 hsphi hbottom
  have heps : 0 < eps := zero_lt_one.trans_le heps_ge
  let mu : Measure (PParabolic.Space n) := volume.restrict U
  let nu : Measure ℝ := volume.restrict (Ioo a c)
  let omega := mu.prod nu
  let K : ℝ := C * (1+eps)
  have hK : 0 < K := mul_pos hC (by linarith only [heps])
  by_cases hR : (∫⁻ y, ENNReal.ofReal (v y ^ (1+eps) *
      (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖ ^ p.val + |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|)) ∂omega) = ⊤
  · have hR' : (∫⁻ y, ENNReal.ofReal (v y ^ (1+eps) *
        (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖ ^ p.val + |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|))
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) = ⊤ := hR
    change _ ≤ ENNReal.ofReal K * _
    rw [hR', ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hK)]
    exact le_top
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr
    (hc.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure nu := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : NeZero nu := ⟨by
    change volume.restrict (Ioo a c) ≠ 0
    intro hz
    have hz' := Measure.restrict_eq_zero.mp hz
    rw [Real.volume_Ioo] at hz'
    exact (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hac)) hz' ⟩
  have hmem : ∀ᵐ y ∂omega, y ∈ PParabolic.spaceTimeCylinder U a c := by
    change ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c, y ∈ PParabolic.spaceTimeCylinder U a c
    rw [show PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c = volume.restrict (PParabolic.spaceTimeCylinder U a c) from
      Measure.prod_restrict U (Ioo a c)]
    exact ae_restrict_mem (hU.prod isOpen_Ioo).measurableSet
  have hphi01ae : ∀ᵐ y ∂omega, 0 ≤ phi y ∧ phi y ≤ 1 := hmem.mono (fun y hy => hphi01 y hy)
  have hm : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hUD)
      (fun _ ht => ⟨hba.trans ht.1, ht.2.trans hcT⟩)
  have hrU : ∀ᵐ y ∂omega, 1 ≤ v y ∧ v y ≤ M := ae_mono hm hr
  have hv1 := hrU.mono (fun _ hy => hy.1)
  have he := H.toHasLocalEnergy.localEnergy U hU hc hUD a c hba hac hcT
  have hS : IsOpen ((univ : Set (PParabolic.Space n)) ×ˢ Ioo a c) := isOpen_univ.prod isOpen_Ioo
  have hphiDiff {y : PParabolic.Space n × ℝ} (hy : y ∈ PParabolic.spaceTimeCylinder U a c) : DifferentiableAt ℝ phi y :=
    (hphi.differentiableOn (by simp)).differentiableAt (hS.mem_nhds ⟨mem_univ _, hy.2⟩)
  obtain ⟨hphim, hdphim, hdtphim⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.cutoff_aestronglyMeasurable hU.measurableSet
    (hphi.of_le (by simp))
  obtain ⟨_, _, _, _, _, _, hRorig, _, _⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.source_power_integrability hp H hU hc hUD
    hba hac hcT heps hr (hphi.of_le (by simp)) hphi01ae hR
  have hw := PParabolic.Regularity.Internal.LocalEnergy.Power.aestronglyMeasurable_rpow_of_one_le he.value_memLp.aestronglyMeasurable hv1
    (1+eps)
  have hw0 : ∀ᵐ y ∂omega, 0 ≤ v y^(1+eps) :=
    hv1.mono (fun _ hy => Real.rpow_nonneg (zero_le_one.trans hy) _)
  have hz : ∀ᵐ y ∂omega, phi y = 0 →
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y = 0 ∧ PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y = 0 := by
    filter_upwards [hmem] with y hy hzero
    have hnonneg : ∀ᶠ z in 𝓝 y, 0 ≤ phi z :=
      Filter.mem_of_superset ((hU.prod isOpen_Ioo).mem_nhds hy)
        (fun z hz => (hphi01 z hz).1)
    have hfd := PParabolic.Regularity.Internal.LocalEnergy.Power.fderiv_eq_zero_of_nonneg_eq_zero hnonneg hzero
    constructor
    · apply PiLp.ext
      intro i
      change fderiv ℝ phi y (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = 0
      rw [hfd]
      rfl
    · change fderiv ℝ phi y (0, 1) = 0
      rw [hfd]
      rfl
  let delta : ℕ → ℝ := fun k => 1 / ((k:ℝ)+1)
  have hdpos (k : ℕ) : 0 < delta k := one_div_pos.mpr (by positivity)
  have hdanti : Antitone delta := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hdlim : Tendsto delta atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let psi : ℕ → PParabolic.Space n × ℝ → ℝ := fun k y => PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 (delta k) (phi y)
  let r : PParabolic.Space n × ℝ → ℝ := fun y => v y^(1+eps)*
    (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|)
  let rk : ℕ → PParabolic.Space n × ℝ → ℝ := fun k y => v y^(1+eps)*
    (‖PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 (delta k) (phi y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val+
      |PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 (delta k) (phi y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|)
  have hrlim : Tendsto (fun k => ∫ y, rk k y ∂omega) atTop (𝓝 (∫ y, r y ∂omega)) :=
    PParabolic.Regularity.Internal.LocalEnergy.Power.tendsto_integral_power_rhs_range p hw hphim hdphim hdtphim hw0
      (hphi01ae.mono (fun _ hy => hy.1)) hz hRorig hdpos hdlim
  have hr0 : ∀ᵐ y ∂omega, 0 ≤ r y := hw0.mono (fun _ hy =>
    mul_nonneg hy (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)))
  let R : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal K * ENNReal.ofReal (∫ y, rk k y ∂omega)
  have hRlim : Tendsto R atTop (𝓝 (ENNReal.ofReal K * ∫⁻ y, ENNReal.ofReal (r y) ∂omega)) := by
    have hri' : Integrable r omega := hRorig
    rw [← ofReal_integral_eq_lintegral_ofReal hri' hr0]
    exact ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hrlim) (Or.inr ENNReal.ofReal_ne_top)
  have hest (k : ℕ) :
      essSup (fun t => ∫⁻ x, ENNReal.ofReal
        (v (x,t)^(1+eps)*psi k (x,t)^p.val) ∂mu) nu +
      (∫⁻ y, ENNReal.ofReal (v y^(eps-1)*‖g y‖^p.val*psi k y^p.val) ∂omega) ≤ R k := by
    have hpsi : ContDiffOn ℝ ∞ (psi k) (univ ×ˢ Ioo a c) :=
      (PParabolic.Regularity.Internal.LocalEnergy.Power.positiveApprox_contDiff 0 (delta k)).comp_contDiffOn hphi
    have hpsi01 : ∀ᵐ y ∂omega, 0 ≤ psi k y ∧ psi k y ≤ 1 := by
      filter_upwards [hphi01ae] with y hy
      exact ⟨(PParabolic.Regularity.Internal.LocalEnergy.Power.positiveApprox_bounds hy.1).1, (PParabolic.Regularity.Internal.LocalEnergy.Power.positiveApprox_bounds hy.1).2.trans hy.2⟩
    obtain ⟨hrki, _⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.integrable_power_rhs_range p (delta k) hw hphim hdphim hdtphim hw0 hRorig
    have hrk0 : ∀ᵐ y ∂omega, 0 ≤ rk k y := hw0.mono (fun _ hy =>
      mul_nonneg hy (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)))
    have hrkEq : rk k =ᵐ[omega] fun y => v y^(1+eps)*
        (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (psi k) y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (psi k) y|) := by
      filter_upwards [hmem] with y hy
      dsimp only [rk, psi]
      rw [PParabolic.Regularity.Internal.LocalEnergy.Power.testSpatialGradient_positiveApprox (hphiDiff hy) (delta k),
        PParabolic.Regularity.Internal.LocalEnergy.Power.testTimeDerivative_positiveApprox (hphiDiff hy) (delta k)]
    have hri := hrki.congr hrkEq
    have hri0 : ∀ᵐ y ∂omega, 0 ≤ v y^(1+eps)*
        (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (psi k) y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (psi k) y|) := by
      filter_upwards [hrk0, hrkEq] with y hy heq
      rwa [← heq]
    have hrfin := (lintegral_ofReal_ne_top_iff_integrable hri.aestronglyMeasurable hri0).mpr hri
    obtain ⟨B, _, hei, _, hEb, hgi, _, _, _⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.source_power_integrability hp H hU hc hUD
      hba hac hcT heps hr (hpsi.of_le (by simp)) hpsi01 hrfin
    have he0 : ∀ᵐ y ∂omega, 0 ≤ v y^(1+eps)*psi k y^p.val := by
      filter_upwards [hv1, hpsi01] with y hy hpy
      exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hy) _) (Real.rpow_nonneg hpy.1 _)
    have hg0 : ∀ᵐ y ∂omega, 0 ≤ v y^(eps-1)*‖g y‖^p.val*psi k y^p.val := by
      filter_upwards [hv1, hpsi01] with y hy hpy
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hy) _)
        (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg hpy.1 _)
    have hf : ∀ᵐ t ∂nu, Integrable (fun x => v (x,t)^(1+eps)*psi k (x,t)^p.val) mu ∧
        0 ≤ᵐ[mu] (fun x => v (x,t)^(1+eps)*psi k (x,t)^p.val) :=
      hei.prod_left_ae.and (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections he0)
    have hreal := hRange n D b T v g hD H U hU hc hUD a c hba hac hcT M hr eps heps_ge
      phi hphi hphi01 hsphi hbottom hR (delta k) (hdpos k)
    have hext := PParabolic.Equation.Internal.LocalEnergy.Weak.EnergyPassage.extended_energy_bound_of_real hf
      (hEb.mono (fun _ ht => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using ht.2)))
      hgi hg0 hri hri0 hK.le hreal
    change _ ≤ ENNReal.ofReal K * _ at hext
    have hlinEq : (∫⁻ y, ENNReal.ofReal (rk k y) ∂omega) =
        ∫⁻ y, ENNReal.ofReal (v y^(1+eps)*
          (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (psi k) y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (psi k) y|))
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c := lintegral_congr_ae (hrkEq.fun_comp ENNReal.ofReal)
    rw [← hlinEq] at hext
    have hrki' : Integrable (rk k) omega := hrki
    rw [← ofReal_integral_eq_lintegral_ofReal hrki' hrk0] at hext
    exact hext
  exact PParabolic.Regularity.Internal.LocalEnergy.Power.power_range_energy_passage p he.value_memLp.aestronglyMeasurable hphim
    he.gradient_memLp.aestronglyMeasurable hv1 (hphi01ae.mono (fun _ hy => hy.1))
    hdpos hdanti hdlim hRlim hest

end Wiener.LocalEnergy.Moser.Singular
