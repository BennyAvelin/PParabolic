/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
import PParabolic.Analysis.Iteration.LevelExtinction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology

namespace PParabolic.Internal.TierE

/-- Compatibility spelling for the scalar level-mass extinction theorem. -/
theorem te_e2a_extinction {n : ℕ} (hn : 2 ≤ n) {p C₀ F₀ : ℝ}
    (hp : 2 < p) (hpn : p < (n : ℝ)) (hC₀ : 0 ≤ C₀) (hF₀ : 0 ≤ F₀)
    (μ : ℝ → ℝ)
    (hμnonneg : ∀ k, 0 ≤ k → 0 ≤ μ k)
    (hμmono : ∀ k l, 0 ≤ k → k ≤ l → μ l ≤ μ k)
    (hrec : ∀ k l, 0 ≤ k → k < l →
      μ l ≤ C₀ * F₀ ^ (((n : ℝ) * p / ((n : ℝ) - p)) / (p - 1)) *
        (l - k) ^ (-((n : ℝ) * p / ((n : ℝ) - p))) *
        μ k ^ ((((n : ℝ) * p / ((n : ℝ) - p)) - 1) / (p - 1))) :
    let pStar : ℝ := (n : ℝ) * p / ((n : ℝ) - p)
    let α : ℝ := (pStar - 1) / (p - 1)
    let Cnp : ℝ := (2 : ℝ) ^ (1 + 1 / (α - 1)) * C₀ ^ (1 / pStar)
    ∀ δ, 0 < δ →
      μ (Cnp * F₀ ^ (1 / (p - 1)) *
        μ 0 ^ (p / ((n : ℝ) * (p - 1))) + δ) = 0 := by
  exact PParabolic.Analysis.Internal.level_mass_eq_zero_of_volume_recurrence hn
    hp hpn hC₀ hF₀ μ hμnonneg hμmono hrec
end PParabolic.Internal.TierE

end
