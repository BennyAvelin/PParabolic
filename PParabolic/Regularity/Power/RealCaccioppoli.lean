/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Power.Caccioppoli
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Power
end Wiener.LocalEnergy.Power


/-! The finite-right-hand-side real form of the power Caccioppoli estimate. -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff

namespace Wiener.LocalEnergy.Power

/-- For the stated local weak subsolution data and finite weighted test
right-hand side, all integrals in the real estimate are finite. The constant
depends only on the dimension and exponent. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_caccioppoli_real_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)) (b T : ℝ)
      (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsOpen D → PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T v g →
      ∀ U : Set (PParabolic.Space n), IsOpen U → IsCompact (closure U) → closure U ⊆ D →
      ∀ a c : ℝ, b < a → a < c → c < T → ∀ M : ℝ,
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 1 ≤ v y ∧ v y ≤ M) →
      ∀ eps : ℝ, 0 < eps → ∀ phi : PParabolic.Space n × ℝ → ℝ,
      ContDiffOn ℝ ∞ phi (univ ×ˢ Ioo a c) →
      (∀ y ∈ PParabolic.spaceTimeCylinder U a c, 0 ≤ phi y ∧ phi y ≤ 1) →
      (∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ U) →
      (∃ d : ℝ, a < d ∧ ∀ x ∈ U, ∀ t ∈ Ioo a (min c d), phi (x,t) = 0) →
      (∫⁻ y, ENNReal.ofReal (v y^(p.val-1+eps)*
        (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|))
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) ≠ ⊤ →
      (∀ᵐ t ∂volume.restrict (Ioo a c),
        Integrable (fun x => v (x,t)^(1+eps)*phi (x,t)^p.val) (volume.restrict U)) ∧
      Integrable (fun y => v y^(eps-1)*‖g y‖^p.val*phi y^p.val)
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) ∧
      Integrable (fun y => v y^(p.val-1+eps)*
        (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|))
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) ∧
      essSup (fun t => ∫ x in U, v (x,t)^(1+eps)*phi (x,t)^p.val)
          (volume.restrict (Ioo a c)) +
        (∫ y, v y^(eps-1)*‖g y‖^p.val*phi y^p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) ≤
        (C*(1+eps)^p.val/(min 1 eps)^p.val)*
          ∫ y, v y^(p.val-1+eps)*
            (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c := by
  obtain ⟨C, hC, hfull⟩ := PParabolic.Regularity.Internal.Legacy.LocalEnergy.Power.exists_power_caccioppoli_constant n p hp
  refine ⟨C, hC, ?_⟩
  intro D b T v g hD H U hU hc hUD a c hba hac hcT M hr eps heps phi hphi
    hphi01 hsphi hbottom hR
  let mu : Measure (PParabolic.Space n) := volume.restrict U
  let nu : Measure ℝ := volume.restrict (Ioo a c)
  let omega := mu.prod nu
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr
    (hc.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure nu := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : NeZero nu := ⟨by
    change volume.restrict (Ioo a c) ≠ 0
    intro hz
    have hz' := Measure.restrict_eq_zero.mp hz
    rw [Real.volume_Ioo] at hz'
    exact (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hac)) hz'⟩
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
  obtain ⟨_, _, hei, _, _, hgi, hri, _, _⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.source_power_integrability H hU hc hUD
    hba hac hcT heps hr (hphi.of_le (by simp)) hphi01ae hR
  have he0 : ∀ᵐ y ∂omega, 0 ≤ v y^(1+eps)*phi y^p.val := by
    filter_upwards [hv1, hphi01ae] with y hy hpy
    exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hy) _) (Real.rpow_nonneg hpy.1 _)
  have hg0 : ∀ᵐ y ∂omega, 0 ≤ v y^(eps-1)*‖g y‖^p.val*phi y^p.val := by
    filter_upwards [hv1, hphi01ae] with y hy hpy
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hy) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg hpy.1 _)
  have hr0 : ∀ᵐ y ∂omega, 0 ≤ v y^(p.val-1+eps)*
      (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|) := by
    filter_upwards [hv1] with y hy
    exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hy) _)
      (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _))
  have hf : ∀ᵐ t ∂nu,
      AEStronglyMeasurable (fun x => v (x,t)^(1+eps)*phi (x,t)^p.val) mu ∧
      0 ≤ᵐ[mu] (fun x => v (x,t)^(1+eps)*phi (x,t)^p.val) :=
    (hei.prod_left_ae.mono (fun _ hi => hi.aestronglyMeasurable)).and (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections he0)
  have hK : 0 ≤ C*(1+eps)^p.val/(min 1 eps)^p.val :=
    (div_pos (mul_pos hC (Real.rpow_pos_of_pos (by linarith) _))
      (Real.rpow_pos_of_pos (lt_min zero_lt_one heps) _)).le
  exact PParabolic.Regularity.Internal.LocalEnergy.Power.real_energy_bound_of_extended hf hgi.aestronglyMeasurable hg0
    hri.aestronglyMeasurable hr0 hK hR
      (hfull D b T v g hD H U hU hc hUD a c hba hac hcT M hr eps heps
        phi hphi hphi01 hsphi hbottom)

end Wiener.LocalEnergy.Power
