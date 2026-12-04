/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Power.Test
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Degenerate
end Wiener.LocalEnergy.Moser.Degenerate


/-! The zero-trace nonlinear power used in the degenerate Moser estimate. -/

public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Wiener.LocalEnergy.Moser.Degenerate

/-- Compact localization of an arbitrary positive state power, with its actual
physical weak gradient and genuine zero trace. The two powers are independent. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.exists_localized_power {n : ℕ} (hn : 2 ≤ n) (p b : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (z : PParabolic.Sobolev p ho) {gamma M : ℝ} (hgamma : 0 < gamma)
    (hrange : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 1 ≤ z.val.fst x ∧ z.val.fst x ≤ M)
    (phi : PParabolic.Space n → ℝ) (hphi : ContDiff ℝ (⊤ : ℕ∞) phi)
    (hcphi : HasCompactSupport phi) (hsphi : tsupport phi ⊆ D)
    (hphi0 : ∀ x, 0 ≤ phi x) :
    ∃ w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      ((w.scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => z.val.fst x ^ gamma * phi x ^ b.val) ∧
      ((w.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => (gamma * z.val.fst x ^ (gamma-1) * phi x ^ b.val) • z.val.snd x +
          (b.val * z.val.fst x ^ gamma * phi x ^ (b.val-1)) •
            PParabolic.FunctionSpaces.smoothSpatialGradient phi x) ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ w.scalarLp x) := by
  obtain ⟨J, G, A, _, hG, _, _, _, hA, hagree⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_extension hgamma (le_max_left 1 M)
  let q := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff b phi
  have hq : ContDiff ℝ 1 q := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.contDiff_powerCutoff b hphi
  have hcq : HasCompactSupport q := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_powerCutoff b hcphi
  have hsq : tsupport q ⊆ D := (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.tsupport_powerCutoff_subset b phi).trans hsphi
  let w := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test hn hb q hq hcq hsq G hG hA z
  have hv := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test_value_ae hn hb q hq hcq hsq G hG hA z
  have hg := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test_gradient_ae hn hb q hq hcq hsq G hG hA z
  have hscalar : (w.scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => z.val.fst x ^ gamma * phi x ^ b.val := by
    filter_upwards [hv, hrange] with x hx hxr
    change w.scalarLp x = _ at hx
    rw [hx, (hagree _ ⟨hxr.1, hxr.2.trans (le_max_right 1 M)⟩).2.1]
    exact mul_comm _ _
  refine ⟨w, hscalar, ?_, ?_⟩
  · filter_upwards [hg, hrange] with x hx hxr
    change w.gradientLp x = _ at hx
    have ha := hagree _ ⟨hxr.1, hxr.2.trans (le_max_right 1 M)⟩
    rw [hx, ha.2.1, ha.2.2]
    change (phi x ^ b.val * (gamma * z.val.fst x ^ (gamma-1))) • z.val.snd x +
      z.val.fst x ^ gamma • PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff b phi) x = _
    rw [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.gradient_powerCutoff b hphi, smul_smul,
      show phi x ^ b.val * (gamma * z.val.fst x ^ (gamma-1)) =
        gamma * z.val.fst x ^ (gamma-1) * phi x ^ b.val by ring,
      show z.val.fst x ^ gamma * (b.val * phi x ^ (b.val-1)) =
        b.val * z.val.fst x ^ gamma * phi x ^ (b.val-1) by ring]
  · filter_upwards [hscalar, hrange] with x hx hxr
    rw [hx]
    exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hxr.1) _)
      (Real.rpow_nonneg (hphi0 x) _)

end Wiener.LocalEnergy.Moser.Degenerate
