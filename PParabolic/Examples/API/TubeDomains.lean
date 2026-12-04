/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Examples.Tubes.Domains

/-! Small and logarithmic tube domains without unused dimension or positivity witnesses. -/

@[expose] public section

noncomputable section

namespace PParabolic.Examples

/-- The spatial tube with radius `ζ t` between times `-1` and `0`. -/
def smallTubeDomain {n : ℕ} (ζ : ℝ → ℝ) : Set (Space n × ℝ) :=
  {z | spatialLength z.1 < ζ z.2 ∧ -1 < z.2 ∧ z.2 < 0}

/-- The tube with a logarithmic correction to the critical parabolic radius. -/
def logarithmicTubeDomain {n : ℕ} (p : Exponent) (γ : ℝ) : Set (Space n × ℝ) :=
  {z | spatialLength z.1 <
    (-z.2) ^ (1 / p.val) * Real.log (Real.exp 1 / (-z.2)) ^ (-γ) ∧
    -1 < z.2 ∧ z.2 < 0}

end PParabolic.Examples
