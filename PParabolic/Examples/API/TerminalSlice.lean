/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.Vocabulary
public import PParabolic.Examples.TerminalSlice
public import PParabolic.Examples.TerminalSlice.TerminalSliceLemmas
public import PParabolic.Perron.API.IsRegularBoundaryPoint

/-! Irregularity and convergence of the intrinsic Wiener series at a terminal slice. -/

@[expose] public section

open Set
open scoped Topology

noncomputable section

namespace PParabolic.Examples

/-- The origin is irregular for the terminal cylinder. -/
theorem terminalSlice_not_regular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n) :
    let Θ : Set (Space n × ℝ) := terminalCylinder (n := n)
    (∀ ζ : frontier Θ, (ζ : Space n × ℝ) = 0 → ¬ IsRegularBoundaryPoint p Θ ζ) := by
  exact (Internal.Legacy.Examples.terminal_slice_irregular hn p hp hpn).2.2.2.1

/-- The terminal cylinder is open. -/
theorem isOpen_terminalCylinder {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n) :
    let Θ : Set (Space n × ℝ) := terminalCylinder (n := n)
    IsOpen Θ := by
  exact (Internal.Legacy.Examples.terminal_slice_irregular hn p hp hpn).1

/-- The terminal cylinder is bounded. -/
theorem isBounded_terminalCylinder {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n) :
    let Θ : Set (Space n × ℝ) := terminalCylinder (n := n)
    Bornology.IsBounded Θ := by
  exact (Internal.Legacy.Examples.terminal_slice_irregular hn p hp hpn).2.1

/-- The origin lies on the boundary of the terminal cylinder. -/
theorem zero_mem_frontier_terminalCylinder {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n) :
    let Θ : Set (Space n × ℝ) := terminalCylinder (n := n)
    (0 : Space n × ℝ) ∈ frontier Θ := by
  exact (Internal.Legacy.Examples.terminal_slice_irregular hn p hp hpn).2.2.1

/-- The intrinsic Wiener series on the terminal cylinder is summable at every positive height. -/
theorem series_terminalSlice_not_regular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (hpn : 2 < p.val → p.val < n) :
    let Θ : Set (Space n × ℝ) := terminalCylinder (n := n)
    ∀ T : IntrinsicData n p, T.theta = Θ → ∀ (a : ℝ) (ha : 0 < a),
        Summable (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha) := by
  exact Internal.Examples.terminal_slice_series_converges hn p hp hpn

end PParabolic.Examples
