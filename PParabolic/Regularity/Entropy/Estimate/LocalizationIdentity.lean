/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Entropy.Estimate.LocalGeometry
public import PParabolic.Regularity.Entropy.Calculus.Scalar
public import PParabolic.Equation.Operator.FluxLpContinuity
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Entropy
end Wiener.LocalEnergy.Entropy
namespace Wiener.LocalEnergy.Entropy.Estimate
end Wiener.LocalEnergy.Entropy.Estimate


/-! Removal of the auxiliary localization on the genuine entropy test support. -/

public section
noncomputable section
open Set Filter Topology

namespace Wiener.LocalEnergy.Entropy.Estimate

private theorem gradient_eq_zero_off_tsupport {n : ℕ} {φ : PParabolic.Space n → ℝ}
    {x : PParabolic.Space n} (hx : x ∉ tsupport φ) : PParabolic.FunctionSpaces.smoothSpatialGradient φ x = 0 := by
  apply PiLp.ext
  intro i
  change fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
  rw [fderiv_of_notMem_tsupport ℝ hx, zero_apply]

/-- Literal weighted entropy is unchanged by the auxiliary plateau. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.localized_entropy_value_eq {n : ℕ} {φ ξ : PParabolic.Space n → ℝ}
    (hplateau : ∀ᶠ y in 𝓝ˢ (tsupport φ), ξ y = 1)
    (e u : ℝ) (x : PParabolic.Space n) :
    φ x * PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy e (ξ x*u) = φ x * PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy e u := by
  by_cases hx : x ∈ tsupport φ
  · rw [hplateau.self_of_nhdsSet x hx, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]

/-- The literal localized test-gradient, including the second multiplication
by the auxiliary cutoff in the original dual, reduces to the original data on
its actual support. Off that support its value and physical gradient vanish. -/
private theorem localized_entropy_gradient_eq {n : ℕ} {φ ξ : PParabolic.Space n → ℝ}
    (hplateau : ∀ᶠ y in 𝓝ˢ (tsupport φ), ξ y = 1)
    (e u : ℝ) (g : PParabolic.HilbertVec n) (x : PParabolic.Space n) :
    ξ x • ((φ x * PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature e (ξ x * u)) •
      (ξ x • g + u • PParabolic.FunctionSpaces.smoothSpatialGradient ξ x) +
        PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e (ξ x * u) • PParabolic.FunctionSpaces.smoothSpatialGradient φ x) +
      (φ x * PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e (ξ x * u)) • PParabolic.FunctionSpaces.smoothSpatialGradient ξ x =
    (φ x * PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature e u) • g + PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e u • PParabolic.FunctionSpaces.smoothSpatialGradient φ x := by
  by_cases hx : x ∈ tsupport φ
  · have hξx := hplateau.self_of_nhdsSet x hx
    have hgrad := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.gradient_eq_zero_of_plateau hplateau hx
    rw [hξx, hgrad, one_mul, one_smul, smul_zero, add_zero, one_smul,
      smul_zero, add_zero]
  · have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [hφx, gradient_eq_zero_off_tsupport hx]
    simp only [zero_mul, zero_smul, smul_zero, add_zero]

/-- The actual original-flux integrand is exactly the principal entropy
energy plus the cutoff cross term. The physical p-flux is unchanged. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.localized_entropy_flux_eq {n : ℕ} (p : PParabolic.Exponent) {φ ξ : PParabolic.Space n → ℝ}
    (hplateau : ∀ᶠ y in 𝓝ˢ (tsupport φ), ξ y = 1)
    (e u : ℝ) (g : PParabolic.HilbertVec n) (x : PParabolic.Space n) :
    inner ℝ (PParabolic.Equation.pFlux p g)
      (ξ x • ((φ x * PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature e (ξ x * u)) •
        (ξ x • g + u • PParabolic.FunctionSpaces.smoothSpatialGradient ξ x) +
          PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e (ξ x * u) • PParabolic.FunctionSpaces.smoothSpatialGradient φ x) +
        (φ x * PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e (ξ x * u)) • PParabolic.FunctionSpaces.smoothSpatialGradient ξ x) =
    PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature e u * ‖g‖ ^ p.val * φ x +
      PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope e u * inner ℝ (PParabolic.Equation.pFlux p g) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) := by
  rw [Wiener.LocalEnergy.Entropy.Estimate.localized_entropy_gradient_eq hplateau,
    inner_add_right, inner_smul_right, inner_smul_right,
    ← real_inner_comm (PParabolic.Equation.pFlux p g) g, PParabolic.Equation.Internal.inner_self_pFlux]
  ring

end Wiener.LocalEnergy.Entropy.Estimate
