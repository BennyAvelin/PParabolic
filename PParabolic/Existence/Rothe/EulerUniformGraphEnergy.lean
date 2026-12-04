/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerKnotEstimates
public import PParabolic.Existence.Rothe.EulerUniformGraphPower
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Uniform graph-energy budgets for the actual abstract Euler family. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle
open scoped Wiener.Existence.Rothe

/-- The actual Euler schemes for one evolution record have a common graph
budget for every mesh and penalty parameter. The coercivity and growth
constants are exposed alongside the graph and energy budgets. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformControlledGraphEnergy {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ cp Cp C K B : ℝ, cp = d.c ∧ Cp = d.C ∧ 0 < cp ∧ 0 < Cp ∧
      0 ≤ C ∧ 0 ≤ K ∧ 0 ≤ B ∧
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
        ∃ s : PParabolic.Existence.Internal.Existence.Rothe.EulerBudgetedScheme d epsilon he N hN K B,
          (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ‖s.u k.succ‖ ^ p.val) ≤
            C * ((d.T * (B + K)) / (cp / 2) +
              d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) := by
  obtain ⟨K, B, hK, hB, henergy⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerUniformControlledEnergy d
  obtain ⟨C, hC, hgraph⟩ :=
    PParabolic.Existence.Internal.Existence.Rothe.eulerUniformGraphPowerControl d.dimension_pos p d.center d.radius
  have hpoint (v : d.V) :
      ‖v‖ ^ p.val ≤ C * (‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val +
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ^ p.val) :=
    hgraph d rfl rfl v
  refine ⟨d.c, d.C, C, K, B, rfl, rfl, d.c_pos, d.C_pos, hC, hK, hB, ?_⟩
  intro epsilon he N hN
  obtain ⟨s⟩ := henergy epsilon he N hN
  refine ⟨s, ?_⟩
  have htau : 0 ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN :=
    (div_pos d.T_pos (by exact_mod_cast hN)).le
  have hknots (j : Fin (N + 1)) :
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (s.u j)‖ ^ 2 ≤
          2 * (d.T * (B + K)) := by
    have h := s.knotBudget j
    unfold PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf at h
    have h' := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp h
    calc
      _ ≤ (d.T * (B + K)) * 2 := h'
      _ = 2 * (d.T * (B + K)) := by ring
  have hsource := PParabolic.Existence.Internal.Existence.Rothe.eulerWeightedKnotPowerBound d N hN s.u
    (2 * (d.T * (B + K))) hknots
  have hgradient := PParabolic.Existence.Internal.Existence.Rothe.eulerWeightedGradientBound d d.c (d.T * (B + K))
    d.c_pos N hN s.u s.gradientBudget
  have hgraphSum := PParabolic.Existence.Internal.Existence.Rothe.eulerGraphPowerWeightedSum d C (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)
    htau N s.u hpoint
  exact hgraphSum.trans
    (mul_le_mul_of_nonneg_left (add_le_add hgradient hsource) hC)

end Wiener.Existence.Rothe
end
