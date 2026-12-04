/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Singular.Gradient
public import PParabolic.Regularity.Power.Integrability
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Singular
end Wiener.LocalEnergy.Moser.Singular


/-! Joint measurability of the literal singular Sobolev value and gradient. -/

public section
noncomputable section
open MeasureTheory Filter
namespace Wiener.LocalEnergy.Moser.Singular

/-- Measurability of the actual localized value for arbitrary real powers. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.localizedPower_aestronglyMeasurable {n : ℕ} {mu : Measure (PParabolic.Space n × ℝ)}
    {w phi : PParabolic.Space n × ℝ → ℝ} (p m : ℝ)
    (hw : AEStronglyMeasurable w mu) (hphi : AEStronglyMeasurable phi mu)
    (hw1 : ∀ᵐ y ∂mu, 1 ≤ w y) :
    AEStronglyMeasurable (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.localizedPower p m w phi) mu :=
  hphi.mul (PParabolic.Regularity.Internal.LocalEnergy.Power.aestronglyMeasurable_rpow_of_one_le hw hw1 (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p m))

/-- Measurability of the actual physical product-gradient expression. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.localizedGradient_aestronglyMeasurable {n : ℕ} {mu : Measure (PParabolic.Space n × ℝ)}
    {w phi : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (p m : ℝ)
    (hw : AEStronglyMeasurable w mu) (hg : AEStronglyMeasurable g mu)
    (hphi : AEStronglyMeasurable phi mu)
    (hdphi : AEStronglyMeasurable (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi) mu)
    (hw1 : ∀ᵐ y ∂mu, 1 ≤ w y) :
    AEStronglyMeasurable (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.localizedGradient p m w g phi) mu :=
  ((((PParabolic.Regularity.Internal.LocalEnergy.Power.aestronglyMeasurable_rpow_of_one_le hw hw1 (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p m-1)).const_mul
    (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p m)).mul hphi).smul hg).add
      ((PParabolic.Regularity.Internal.LocalEnergy.Power.aestronglyMeasurable_rpow_of_one_le hw hw1 (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p m)).smul hdphi)

end Wiener.LocalEnergy.Moser.Singular
