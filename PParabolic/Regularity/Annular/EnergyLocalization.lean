/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Annular.Geometry
public import PParabolic.Regularity.Caccioppoli.Estimate
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Annular
end Wiener.LocalEnergy.Annular


/-! Localization of the physical gradient energy on the fixed cutoff plateaus. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal ContDiff

namespace Wiener.LocalEnergy.Annular
open Evolution Caccioppoli

/-- The plateau removes both weights from the full physical energy integral. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Annular.inner_gradient_integral_le {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {b T : ℝ}
    {χ : PParabolic.Space n → ℝ} {θ : ℝ → ℝ}
    (hχ0 : ∀ x, 0 ≤ χ x) (hθ0 : ∀ t, 0 ≤ θ t)
    (hχplateau : ∀ x ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedInnerAnnulus n, χ x = 1)
    (hθplateau : ∀ t ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedInnerTime, θ t = 1)
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hG : Integrable (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity p χ θ a) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
    IntegrableOn (fun y => ‖a y‖ ^ p.val)
      {y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T | y.1 ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.innerAnnulus n ∧ y.2.val ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.innerTime}
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
    (∫ y in {y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T |
        y.1 ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.innerAnnulus n ∧ y.2.val ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.innerTime},
      ‖a y‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
      ∫ y, PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity p χ θ a y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
  have hi : Integrable (fun y => ‖a y‖ ^ p.val) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    simpa only [PParabolic.Exponent.q_toReal] using
      (Lp.memLp a).integrable_norm_rpow
        (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
  have hs : MeasurableSet
      {y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T | y.1 ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.innerAnnulus n ∧ y.2.val ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.innerTime} :=
    (((isOpen_Ioo.preimage (PParabolic.Regularity.LocalEnergy.Annular.continuous_spatialLength n)).preimage
      continuous_fst).inter
      (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd))).measurableSet
  refine ⟨hi.integrableOn, ?_⟩
  calc
    _ = ∫ y in {y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T |
        y.1 ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.innerAnnulus n ∧ y.2.val ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.innerTime},
        PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity p χ θ a y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
      apply setIntegral_congr_fun hs
      intro y hy
      have hx : y.1 ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedInnerAnnulus n := ⟨hy.1.1.le, hy.1.2.le⟩
      have ht : y.2.val ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedInnerTime := ⟨hy.2.1.le, hy.2.2.le⟩
      rw [PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity, hχplateau y.1 hx, hθplateau y.2.val ht,
        Real.one_rpow, mul_one, mul_one]
    _ ≤ _ := setIntegral_le_integral hG
      (Eventually.of_forall (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.gradientDensity_nonneg χ θ hχ0 hθ0 a))

end Wiener.LocalEnergy.Annular
