/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.Euclidean
public import PParabolic.FunctionSpaces.Sobolev.Energy.Space
public import PParabolic.GeneralReference.ReferenceDomain
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Scalar truncation primitives, time cutoffs, and the terminal energy. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace PParabolic.Regularity.LocalEnergy

/-- The actual
quadratic primitive used in the terminal energy. -/
def terminalTruncationSquarePrimitive (ε r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * max (r - ε) 0 ^ 2

/-- The precise
smooth, compactly supported time cutoffs required by the source statement. -/
def terminalTruncationCutoff (b R : ℝ) (χ : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ioo b R ∧
    ∀ t, 0 ≤ χ t ∧ χ t ≤ 1

/-- The requested
terminal energy at the actual time slice. -/
def terminalTruncationEnergy {n : ℕ} (p : Exponent)
    (D : GeneralReference.ReferenceDomain n) (b ε T : ℝ)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) : ℝ :=
  (1 / 2 : ℝ) * (∫ x, (max (u (x, T) - ε) 0) ^ 2
    ∂FunctionSpaces.spatialMeasure D.carrier) +
  ∫ z in D.carrier ×ˢ Ioo b T, (if ε < u z then ‖G z‖ ^ p.val else 0)

end PParabolic.Regularity.LocalEnergy
