/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.RestrictedMass
public import PParabolic.Regularity.Degenerate.ReplacementFlux.AELocalUpper
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Necessity

/-- Actual global raw energy, bounded nonnegative values and a genuine mass
bound give the local AE upper estimate with its spatial-average term replaced
by the ORIGINAL mass. No continuity or local-average estimate is a premise. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_ae_upper_from_raw_mass_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Set (PParabolic.Space n)} (_hb : Bornology.IsBounded D)
      (b T : ℝ) (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G →
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D b T V G → ∀ M S : ℝ,
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ V y ∧ V y ≤ M) →
      (∀ᵐ t ∂volume.restrict (Ioo b T), ∫ x in D, V (x,t) ≤ S) →
      ∀ (x0 : PParabolic.Space n) (a r L tau : ℝ),
      0 < r → 0 < tau → tau ≤ L → b ≤ a → a+L ≤ T →
      PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r) ⊆ D →
      ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r)
        (a+tau/2) (a+tau),
        V y ≤ C*(r^p.val/tau)^(1/(p.val-2)) + C*tau/r^p.val *
          ((volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r))).toReal⁻¹*S)^(p.val-1) := by
  obtain ⟨C,hC,H⟩ := PParabolic.Regularity.Internal.Necessity.exists_ae_physical_upper_constant n hn p hp
  refine ⟨C,hC,?_⟩
  intro D hb b T V G hraw hweak M S hr hm x0 a r L tau hrpos htau htauL hba haLT hBD
  have hmass := PParabolic.Regularity.Internal.Necessity.restricted_average_bound_of_raw_mass p hb
    (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 (2*r)).measurableSet hBD hba
    (show a+tau ≤ T by linarith) (lt_add_of_pos_right a htau) V G hraw
    (hr.mono fun _ h => h.1) S hm
  have htime : Ioo a (a+L) ⊆ Ioo b T := Ioo_subset_Ioo hba haLT
  have hrl : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r)) a (a+L),
      0 ≤ V y ∧ V y ≤ M := ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono hBD htime) hr
  have hup := H x0 a r L tau hrpos htau htauL V G
    ((PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.toSubsolution (h := ((PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.restrict (h := hweak) hBD hba haLT))))) M hrl
  have hne : volume.restrict (Ioo a (a+tau)) ≠ (0 : Measure ℝ) := by
    intro hz
    have hh := Measure.restrict_eq_zero.mp hz
    rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at hh
    exact htau.not_ge (by linarith)
  let : NeZero (volume.restrict (Ioo a (a+tau))) := ⟨hne⟩
  have hA := ae_le_essSup (show IsBoundedUnder (· ≤ ·) (ae (volume.restrict (Ioo a (a+tau))))
    (fun t => (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r))).toReal⁻¹ *
      (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*r), V (x,t))) from
    ⟨_,hmass.1.mono fun _ h => h.2.2⟩)
  obtain ⟨t,ht0,htA⟩ := ((hmass.1.mono fun _ h => h.2.1).and hA).exists
  have hAn := ht0.trans htA
  have hpow := Real.rpow_le_rpow hAn hmass.2 (sub_nonneg.mpr p.one_lt.le)
  filter_upwards [hup] with y hy
  exact hy.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow
    (div_nonneg (mul_nonneg hC.le htau.le) (Real.rpow_nonneg hrpos.le _))))
end Wiener.Necessity
