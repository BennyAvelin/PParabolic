/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
import PParabolic.Equation.Weak.JointTest
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open MeasureTheory Set Filter Wiener.LocalEnergy.Weak
open scoped ENNReal Topology ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The weak equation holds with the originally identified coherent gradient. -/
private theorem source_weak_equation_with_original_gradient {n : ℕ} (p : PParabolic.Exponent)
    {E : Set (PParabolic.Space n × ℝ)} (hE : IsOpen E) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSolution p E u) (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p E u G) :
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule E, (∫ y in E, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) = 0 := by
  let hC := PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hE u hu.1
  let C := Classical.choose hC
  have huniq := (Classical.choose_spec hC).2.2.2
  let H := Classical.choose hu.2
  have hH := (Classical.choose_spec hu.2).1
  have hEq := (Classical.choose_spec hu.2).2
  intro φ
  have h1 := (huniq H hH.1 hH.2).2 φ φ.property.1 φ.property.2.1 φ.property.2.2 |>.2.2
  have h2 := (huniq G hG.1 hG.2).2 φ φ.property.1 φ.property.2.1 φ.property.2.2 |>.2.2
  exact h2.symm.trans (h1.trans (hEq φ))

/-- The fixed original gradient satisfies the smooth space-time tensor identity. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_original_gradient_tensor_equation {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) u)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a b) u G)
    (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ D) (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hcθ : HasCompactSupport θ) (hsθ : tsupport θ ⊆ Ioo a b) :
    (∫ y in PParabolic.spaceTimeCylinder D a b, -u y * (ψ y.1 * deriv θ y.2) +
      θ y.2 * inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient ψ y.1)) = 0 := by
  have he := Wiener.Resolutivity.Dirichlet.source_weak_equation_with_original_gradient p (hD.prod isOpen_Ioo) u G hu hG
    (PParabolic.Equation.Internal.LocalEnergy.Weak.compactTensorTest ψ hψ hcψ hsψ θ hθ hcθ hsθ)
  apply (integral_congr_ae ?_).trans he
  filter_upwards with y
  change _ = PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest ψ θ) y
  rw [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_tensorTest (hψ.of_le (by simp))
    (hθ.of_le (by simp)), PParabolic.Equation.Internal.LocalEnergy.Weak.testSpatialGradient_tensorTest (hψ.of_le (by simp))
    (hθ.of_le (by simp)), inner_smul_right]
end Wiener.Resolutivity.Dirichlet
