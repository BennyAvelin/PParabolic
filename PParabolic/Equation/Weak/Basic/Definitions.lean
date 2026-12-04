/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.SobolevClasses
public import PParabolic.Analysis.TestFunctions.SmoothTest
public import PParabolic.Equation.Operator.Euler.Equation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.IsLocalWeakSolution
end Wiener.LocalEnergy.Weak.IsLocalWeakSolution


/-! Literal raw local energy and distributional parabolic solution carriers. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace Wiener.LocalEnergy.Weak

/-- Physical open space-time cylinder, with spatial coordinates first. -/
def _root_.PParabolic.spaceTimeCylinder {n : ℕ} (D : Set (PParabolic.Space n)) (b T : ℝ) : Set (PParabolic.Space n × ℝ) :=
  D ×ˢ Ioo b T

/-- Product Lebesgue measure on the physical open cylinder. -/
def _root_.PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {n : ℕ} (D : Set (PParabolic.Space n)) (b T : ℝ) : Measure (PParabolic.Space n × ℝ) :=
  (volume.restrict D).prod (volume.restrict (Ioo b T))

/-- Actual time derivative of a joint scalar test. -/
def _root_.PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative {n : ℕ} (φ : PParabolic.Space n × ℝ → ℝ) (y : PParabolic.Space n × ℝ) : ℝ :=
  fderiv ℝ φ y (0, 1)

/-- Actual spatial derivative, promoted to the physical Euclidean carrier. -/
def _root_.PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient {n : ℕ} (φ : PParabolic.Space n × ℝ → ℝ)
    (y : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec i, 0))

/-- Literal distributional integrand for `V_t - div(A(G))`. -/
def _root_.PParabolic.Equation.LocalEnergy.Weak.weakIntegrand {n : ℕ} (p : PParabolic.Exponent) (V : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (φ : PParabolic.Space n × ℝ → ℝ)
    (y : PParabolic.Space n × ℝ) : ℝ :=
  -V y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y + inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)

/-- Full raw energy membership on one open cylinder. This is spatial Sobolev
membership and product Lp membership, with no temporal regularity requirement. -/
structure _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (b T : ℝ)
    (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) : Prop where
  value_memLp : MemLp V p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
  gradient_memLp : MemLp G p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
  weakGradient : ∀ᵐ t ∂volume.restrict (Ioo b T),
    PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => V (x,t)) (fun x i => G (x,t) i)

/-- Literal `Lp_loc(time; W1p_loc(space))` membership for raw jointly measurable
value and physical gradient. Compact containment concerns spatial closure and
interior closed time windows; neither lateral trace nor temporal derivative is
prescribed. -/
structure _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (b T : ℝ)
    (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) : Prop where
  value_aestronglyMeasurable : AEStronglyMeasurable V (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
  gradient_aestronglyMeasurable : AEStronglyMeasurable G (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
  localEnergy : ∀ (U : Set (PParabolic.Space n)), IsOpen U → IsCompact (closure U) →
    closure U ⊆ D → ∀ a c : ℝ, b < a → a < c → c < T → PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p U a c V G

/-- Literal local weak solution: the homogeneous distributional equation is
required for all compact smooth joint tests. -/
structure _root_.PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (b T : ℝ)
    (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    : Prop extends PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D b T V G where
  equation : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
    (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G φ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = 0

/-- Literal local weak subsolution. The sign allows negative atomic time
variation, including spatially constant downward jumps. -/
structure _root_.PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (b T : ℝ)
    (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    : Prop extends PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D b T V G where
  inequality : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T), (∀ y, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y) →
    (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G φ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0

/-- Every solution is a subsolution, with exactly the same original data. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.toSubsolution {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {b T : ℝ} {V : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D b T V G) :
    PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T V G where
  toHasLocalEnergy := h.toHasLocalEnergy
  inequality := fun φ _ => le_of_eq (h.equation φ)

end Wiener.LocalEnergy.Weak
