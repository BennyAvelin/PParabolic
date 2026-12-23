/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Comparison.FittedGeometry

/-!
Defines the initial and interior iteration levels `initialLevel` and `interiorLevel`.
The level measure, cutoff power, and `HasNestedCutoffs` describe data used in the
boundary and interior estimates.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace PParabolic.Coefficient.Internal

open Equation.LocalEnergy.Weak (testSpatialGradient testTimeDerivative)

variable {n : ℕ}

/-- The initial levels and spatial radii in A.2, with zero-based iteration. -/
def initialLevel (k ε : ℝ) (i : ℕ) : ℝ := k + ε * (1 - 1 / 2 ^ i)

def initialRadius (R : ℝ) (i : ℕ) : ℝ := R / 2 + R / 2 ^ (i + 1)

/-- The levels in B.2, starting at k + ε/2. -/
def interiorLevel (k ε : ℝ) (i : ℕ) : ℝ := k + ε - ε / 2 ^ (i + 1)

def levelMeasure (C : Set (Space n × ℝ)) (h : Space n × ℝ → ℝ) (k : ℝ) : ℝ≥0∞ :=
  volume (C ∩ {z | k < h z})

/-- The spatial cutoff power used in the Sobolev step of A.2 and B.2. -/
def sobolevCutoffPower (p : Exponent) : ℝ := if p.val < 2 then 1 else p.val / 2

def squareSliceSup (D : Set (Space n)) (b c : ℝ)
    (w η : Space n × ℝ → ℝ) (power : ℝ) : ℝ≥0∞ :=
  essSup (fun t => ∫⁻ x in D, ENNReal.ofReal (w (x,t) ^ (2 : ℕ) * η (x,t) ^ power))
    (volume.restrict (Ioo b c))

def gradientPower (C : Set (Space n × ℝ)) (p : Exponent)
    (J : Space n × ℝ → HilbertVec n) : ℝ≥0∞ :=
  ∫⁻ z in C, ‖J z‖ₑ ^ p.val

/-- A smooth cutoff sequence nested on the indicated space-time or spatial supports. -/
def HasNestedCutoffs {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (C : ℕ → Set X) (η : ℕ → X → ℝ) : Prop :=
  ∀ i, ContDiff ℝ (⊤ : ℕ∞) (η i) ∧ HasCompactSupport (η i) ∧ tsupport (η i) ⊆ C i ∧
    (∀ z, η i z ∈ Icc (0 : ℝ) 1) ∧ ∀ z ∈ C (i + 1), η i z = 1

end PParabolic.Coefficient.Internal
