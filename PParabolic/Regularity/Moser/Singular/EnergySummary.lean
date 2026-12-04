/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Singular.Caccioppoli
public import PParabolic.Regularity.Moser.Singular.EnergyAlgebra
public import PParabolic.Regularity.Moser.Singular.SpatialPower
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


/-! Original-data energy bounds for the actual singular Sobolev function. -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff

namespace Wiener.LocalEnergy.Moser.Singular
open Wiener.LocalEnergy.Power

/-- Time moment and full physical gradient of f=zeta*w^gamma are bounded
uniformly by the source's m^(p+2) energy scale. All testing is internal. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.exists_energy_summary_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : p.val ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)) (b T : ℝ)
      (w : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsOpen D → PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T w g →
      ∀ U : Set (PParabolic.Space n), IsOpen U → IsCompact (closure U) → closure U ⊆ D →
      ∀ a c : ℝ, b < a → a < c → c < T → ∀ M : ℝ,
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 1 ≤ w y ∧ w y ≤ M) →
      ∀ m : ℝ, 2 ≤ m → ∀ phi : PParabolic.Space n × ℝ → ℝ,
      ContDiffOn ℝ ∞ phi (univ ×ˢ Ioo a c) →
      (∀ y ∈ PParabolic.spaceTimeCylinder U a c, 0 ≤ phi y ∧ phi y ≤ 1) →
      (∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ U) →
      (∃ d : ℝ, a < d ∧ ∀ x ∈ U, ∀ t ∈ Ioo a (min c d), phi (x,t) = 0) →
      let R := ∫⁻ y, ENNReal.ofReal (w y^m *
        (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|))
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c
      (essSup (fun t => ∫⁻ x in U, ENNReal.ofReal
        (|PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.localizedPower p.val m w phi (x,t)|^(m/PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m)))
        (volume.restrict (Ioo a c)) ≤ ENNReal.ofReal (C*m^(p.val+2))*R) ∧
      (∫⁻ y, ENNReal.ofReal (‖PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.localizedGradient p.val m w g phi y‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) ≤ ENNReal.ofReal (C*m^(p.val+2))*R := by
  obtain ⟨C, hC, hfull⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.exists_power_caccioppoli_constant n hn p hp
  refine ⟨3*C+2, by linarith only [hC], ?_⟩
  intro D b T w g hD H U hU hc hUD a c hba hac hcT M hr m hm phi hphi
    hphi01 hsphi hbottom
  let mu : Measure (PParabolic.Space n) := volume.restrict U
  let nu : Measure ℝ := volume.restrict (Ioo a c)
  let omega := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c
  let R := ∫⁻ y, ENNReal.ofReal (w y^m *
    (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|)) ∂omega
  let E := essSup (fun t => ∫⁻ x, ENNReal.ofReal (w (x,t)^m*phi (x,t)^p.val) ∂mu) nu
  let ge : PParabolic.Space n × ℝ → ℝ := fun y => w y^(m-2)*‖g y‖^p.val*phi y^p.val
  let rg : PParabolic.Space n × ℝ → ℝ := fun y => w y^m*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val
  let G := ∫⁻ y, ENNReal.ofReal (ge y) ∂omega
  have hest := hfull D b T w g hD H U hU hc hUD a c hba hac hcT M hr
    (m-1) (by linarith only [hm]) phi hphi hphi01 hsphi hbottom
  have hme : 1+(m-1) = m := by ring
  have hmg : m-1-1 = m-2 := by ring
  rw [hme, hmg] at hest
  have hE : E ≤ ENNReal.ofReal (C*m)*R := (le_self_add : E ≤ E+G).trans hest
  have hG : G ≤ ENNReal.ofReal (C*m)*R := (le_add_self : G ≤ E+G).trans hest
  have he := H.toHasLocalEnergy.localEnergy U hU hc hUD a c hba hac hcT
  have hmu : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hUD)
      (fun _ ht => ⟨hba.trans ht.1, ht.2.trans hcT⟩)
  have hrU : ∀ᵐ y ∂omega, 1 ≤ w y ∧ w y ≤ M := ae_mono hmu hr
  have hv1 : ∀ᵐ y ∂omega, 1 ≤ w y := hrU.mono (fun _ hy => hy.1)
  have hmem : ∀ᵐ y ∂omega, y ∈ PParabolic.spaceTimeCylinder U a c := by
    dsimp only [omega]
    rw [show PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c = volume.restrict (PParabolic.spaceTimeCylinder U a c) from
      Measure.prod_restrict U (Ioo a c)]
    exact ae_restrict_mem (hU.prod isOpen_Ioo).measurableSet
  have hphi01ae := hmem.mono (fun y hy => hphi01 y hy)
  obtain ⟨hphim, hdphim, _⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.cutoff_aestronglyMeasurable hU.measurableSet (hphi.of_le (by simp))
  have hwg := PParabolic.Regularity.Internal.LocalEnergy.Power.aestronglyMeasurable_rpow_of_one_le he.value_memLp.aestronglyMeasurable hv1 (m-2)
  have hgpow := (Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable
    he.gradient_memLp.aestronglyMeasurable.norm
  have hphipow := (Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hphim
  have hgemeas : AEMeasurable (fun y => ENNReal.ofReal (ge y)) omega :=
    ((hwg.mul hgpow).mul hphipow).aemeasurable.ennreal_ofReal
  have hge0 : ∀ᵐ y ∂omega, 0 ≤ ge y := by
    filter_upwards [hv1, hphi01ae] with y hy hpy
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hy) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg hpy.1 _)
  have hrg0 : ∀ᵐ y ∂omega, 0 ≤ rg y := hv1.mono (fun y hy =>
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hy) _) (Real.rpow_nonneg (norm_nonneg _) _))
  obtain ⟨hKC, hKG⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.energy_coefficient_bounds p hp hm hC.le
  constructor
  · have ht : essSup (fun t => ∫⁻ x in U, ENNReal.ofReal
        (|PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.localizedPower p.val m w phi (x,t)|^(m/PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m))) nu ≤ E := by
      refine essSup_mono_ae ?_
      filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hv1, PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hphi01ae] with t hwt hpt
      apply lintegral_mono_ae
      filter_upwards [hwt, hpt] with x hwx hpx
      exact ENNReal.ofReal_le_ofReal (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.localized_time_power_le p hp hm hwx hpx.1 hpx.2)
    exact ht.trans (hE.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hKC) R))
  · let A : ℝ := (2 : ℝ)^(p.val-1)
    let B : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m^p.val
    have hA : 0 ≤ A := Real.rpow_nonneg (by norm_num) _
    have hB : 0 ≤ B := Real.rpow_nonneg (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma_pos p.pos hm).le _
    have hpoint : (fun y => ENNReal.ofReal (‖PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.localizedGradient p.val m w g phi y‖^p.val)) ≤ᵐ[omega]
        fun y => ENNReal.ofReal A*(ENNReal.ofReal B*ENNReal.ofReal (ge y)+ENNReal.ofReal (rg y)) := by
      filter_upwards [hv1, hphi01ae, hge0, hrg0] with y hy hpy hgey hrgy
      have hpw := PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.product_gradient_bound p hp hm hy hpy.1 (g y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y)
      have hpw' : ‖PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.localizedGradient p.val m w g phi y‖^p.val ≤ A*(B*ge y+rg y) := by
        dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.localizedGradient, A, B, ge, rg]
        convert hpw using 1
        ring
      have h := ENNReal.ofReal_le_ofReal hpw'
      rwa [ENNReal.ofReal_mul hA, ENNReal.ofReal_add (mul_nonneg hB hgey) hrgy,
        ENNReal.ofReal_mul hB] at h
    have hrgR : (∫⁻ y, ENNReal.ofReal (rg y) ∂omega) ≤ R := by
      apply lintegral_mono_ae
      filter_upwards [hv1] with y hy
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _))
        (Real.rpow_nonneg (zero_le_one.trans hy) _)
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal A*(ENNReal.ofReal B*ENNReal.ofReal (ge y)+ENNReal.ofReal (rg y)) ∂omega :=
        lintegral_mono_ae hpoint
      _ = ENNReal.ofReal A*(ENNReal.ofReal B*G+∫⁻ y, ENNReal.ofReal (rg y) ∂omega) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left' (hgemeas.const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal A*(ENNReal.ofReal B*(ENNReal.ofReal (C*m)*R)+R) :=
        mul_le_mul_right (add_le_add (mul_le_mul_right hG _) hrgR) _
      _ = ENNReal.ofReal (A*(B*C*m+1))*R := by
        rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_add (by positivity) zero_le_one,
          show B*C*m = B*(C*m) by ring,
          ENNReal.ofReal_mul hB, ENNReal.ofReal_one]
        ring
      _ ≤ ENNReal.ofReal ((3*C+2)*m^(p.val+2))*R :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal hKG) R

end Wiener.LocalEnergy.Moser.Singular
