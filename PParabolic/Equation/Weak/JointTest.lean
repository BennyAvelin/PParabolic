/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.FunctionSpaces.Sobolev.Multiplier.SmoothSobolevMultiplier
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak


/-! Literal compact tensor tests for passing between joint weak equations and
their spatial-test/time-test forms. Derivatives are the actual joint derivatives.
-/

@[expose] public section
noncomputable section
open Set
open scoped ContDiff

namespace Wiener.LocalEnergy.Weak

def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest {n : ℕ} (ψ : PParabolic.Space n → ℝ) (θ : ℝ → ℝ)
    (y : PParabolic.Space n × ℝ) : ℝ := ψ y.1 * θ y.2

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.tsupport_tensorTest_subset {n : ℕ} (ψ : PParabolic.Space n → ℝ) (θ : ℝ → ℝ) :
    tsupport (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest ψ θ) ⊆ tsupport ψ ×ˢ tsupport θ := by
  apply closure_minimal _ (isClosed_closure.prod isClosed_closure)
  intro y hy
  have hne : ψ y.1 * θ y.2 ≠ 0 := hy
  exact ⟨subset_closure (Function.mem_support.mpr (left_ne_zero_of_mul hne)),
    subset_closure (Function.mem_support.mpr (right_ne_zero_of_mul hne))⟩

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.contDiff_tensorTest {n : ℕ} {ψ : PParabolic.Space n → ℝ} {θ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest ψ θ) :=
  (hψ.comp contDiff_fst).mul (hθ.comp contDiff_snd)

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.hasCompactSupport_tensorTest {n : ℕ} {ψ : PParabolic.Space n → ℝ} {θ : ℝ → ℝ}
    (hψ : HasCompactSupport ψ) (hθ : HasCompactSupport θ) :
    HasCompactSupport (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest ψ θ) :=
  (hψ.isCompact.prod hθ.isCompact).of_isClosed_subset isClosed_closure
    (PParabolic.Equation.Internal.LocalEnergy.Weak.tsupport_tensorTest_subset ψ θ)

def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.compactTensorTest {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ D) (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (hcθ : HasCompactSupport θ) (hsθ : tsupport θ ⊆ Ioo b T) :
    PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T) :=
  ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest ψ θ, PParabolic.Equation.Internal.LocalEnergy.Weak.contDiff_tensorTest hψ hθ,
    PParabolic.Equation.Internal.LocalEnergy.Weak.hasCompactSupport_tensorTest hcψ hcθ,
    (PParabolic.Equation.Internal.LocalEnergy.Weak.tsupport_tensorTest_subset ψ θ).trans (prod_mono hsψ hsθ)⟩

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_tensorTest {n : ℕ} {ψ : PParabolic.Space n → ℝ} {θ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hθ : ContDiff ℝ 1 θ) (y : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest ψ θ) y = ψ y.1 * deriv θ y.2 := by
  have hdψ := ((hψ.differentiable (by norm_num)) y.1).hasFDerivAt.comp y
    (hasFDerivAt_fst (𝕜 := ℝ) (p := y))
  have hdθ := ((hθ.differentiable (by norm_num)) y.2).hasFDerivAt.comp y
    (hasFDerivAt_snd (𝕜 := ℝ) (p := y))
  change fderiv ℝ (ψ ∘ Prod.fst * θ ∘ Prod.snd) y (0, 1) = _
  rw [(hdψ.mul hdθ).fderiv]
  simp [ContinuousLinearMap.comp_apply]

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.testSpatialGradient_tensorTest {n : ℕ} {ψ : PParabolic.Space n → ℝ} {θ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hθ : ContDiff ℝ 1 θ) (y : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest ψ θ) y = θ y.2 • PParabolic.FunctionSpaces.smoothSpatialGradient ψ y.1 := by
  have hdψ := ((hψ.differentiable (by norm_num)) y.1).hasFDerivAt.comp y
    (hasFDerivAt_fst (𝕜 := ℝ) (p := y))
  have hdθ := ((hθ.differentiable (by norm_num)) y.2).hasFDerivAt.comp y
    (hasFDerivAt_snd (𝕜 := ℝ) (p := y))
  apply PiLp.ext
  intro i
  change fderiv ℝ (ψ ∘ Prod.fst * θ ∘ Prod.snd) y (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
    θ y.2 * fderiv ℝ ψ y.1 (PParabolic.FunctionSpaces.Internal.basisVec i)
  rw [(hdψ.mul hdθ).fderiv]
  simp [ContinuousLinearMap.comp_apply, mul_comm]

/-- The raw joint weak equation accepts the internally constructed tensor test.
No time derivative of the solution is a hypothesis. -/
private theorem IsLocalWeakSolution.equation_tensorTest {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {b T : ℝ} {V : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D b T V G)
    (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ D) (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (hcθ : HasCompactSupport θ) (hsθ : tsupport θ ⊆ Ioo b T) :
    (∫ y, -V y * (ψ y.1 * deriv θ y.2) +
      θ y.2 * inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient ψ y.1)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = 0 := by
  convert h.equation (PParabolic.Equation.Internal.LocalEnergy.Weak.compactTensorTest ψ hψ hcψ hsψ θ hθ hcθ hsθ) using 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards with y
  change _ = PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest ψ θ) y
  rw [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_tensorTest (hψ.of_le (by simp))
    (hθ.of_le (by simp)), PParabolic.Equation.Internal.LocalEnergy.Weak.testSpatialGradient_tensorTest (hψ.of_le (by simp))
    (hθ.of_le (by simp)), inner_smul_right]

/-- The same genuine tensor test is admissible for the literal subsolution
inequality when its factors are nonnegative. -/
private theorem IsLocalWeakSubsolution.inequality_tensorTest {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {b T : ℝ} {V : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T V G)
    (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ D) (hψ0 : ∀ x, 0 ≤ ψ x)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Ioo b T) (hθ0 : ∀ t, 0 ≤ θ t) :
    (∫ y, -V y * (ψ y.1 * deriv θ y.2) +
      θ y.2 * inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient ψ y.1)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0 := by
  have hi := h.inequality (PParabolic.Equation.Internal.LocalEnergy.Weak.compactTensorTest ψ hψ hcψ hsψ θ hθ hcθ hsθ)
    (fun y => mul_nonneg (hψ0 y.1) (hθ0 y.2))
  convert hi using 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards with y
  change _ = PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest ψ θ) y
  rw [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_tensorTest (hψ.of_le (by simp))
    (hθ.of_le (by simp)), PParabolic.Equation.Internal.LocalEnergy.Weak.testSpatialGradient_tensorTest (hψ.of_le (by simp))
    (hθ.of_le (by simp)), inner_smul_right]

end Wiener.LocalEnergy.Weak
