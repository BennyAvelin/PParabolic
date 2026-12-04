/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Equation.Weak.Basic.Definitions
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser


/-! Literal physical cylinders for the two local boundedness arguments. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Wiener.LocalEnergy.Moser

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCylinder {n : ℕ} (r : ℝ) : Set (PParabolic.Space n × ℝ) :=
  PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (1 + r)) ((1 - r) / 2) 1

def _root_.PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure {n : ℕ} (r : ℝ) : Measure (PParabolic.Space n × ℝ) :=
  PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (1 + r)) ((1 - r) / 2) 1

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.singularCylinder {n : ℕ} (r : ℝ) : Set (PParabolic.Space n × ℝ) :=
  PParabolic.spaceTimeCylinder (PParabolic.euclideanBall r) (1 - r) 1

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.singularMeasure {n : ℕ} (r : ℝ) : Measure (PParabolic.Space n × ℝ) :=
  PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r) (1 - r) 1

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCylinder_mono {n : ℕ} {r R : ℝ} (h : r ≤ R) :
    PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCylinder (n := n) r ⊆ PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCylinder R := by
  rintro y ⟨hx, ht, htop⟩
  exact ⟨lt_of_lt_of_le hx (add_le_add_right h 1), by linarith only [h, ht], htop⟩

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.singularCylinder_mono {n : ℕ} {r R : ℝ} (h : r ≤ R) :
    PParabolic.Regularity.Internal.LocalEnergy.Moser.singularCylinder (n := n) r ⊆ PParabolic.Regularity.Internal.LocalEnergy.Moser.singularCylinder R := by
  rintro y ⟨hx, ht, htop⟩
  exact ⟨lt_of_lt_of_le hx h, by linarith only [h, ht], htop⟩

end Wiener.LocalEnergy.Moser
