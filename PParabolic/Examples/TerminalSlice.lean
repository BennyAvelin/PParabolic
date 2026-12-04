/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Perron
public import PParabolic.Capacity.IntrinsicCapacity
import PParabolic.Examples.TerminalSlice.TerminalSliceLemmas
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.PotentialTheory Wiener.Sufficiency Wiener.Selection Filter
open scoped Topology

private theorem terminal_slice_summable_not_diverges (f : ℕ → ℝ)
    (hsum : Summable f) : ¬ PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries f := by
  intro hdiv
  apply hdiv
  have habs : Summable (fun j : ℕ => |f j|) := by
    simpa only [Real.norm_eq_abs] using hsum.norm
  refine ⟨∑' j, |f j|, ?_⟩
  rintro _ ⟨N, rfl⟩
  calc
    (∑ j ∈ Finset.Icc 1 N, f j) ≤
        ∑ j ∈ Finset.Icc 1 N, |f j| := by
          apply Finset.sum_le_sum
          intro j hj
          exact le_abs_self _
    _ ≤ ∑' j, |f j| := habs.sum_le_tsum _ (fun j _ => abs_nonneg _)

/-- For `B_1 × (-1,0)`, the series converges at every height for all intrinsic
data in both exponent ranges, so the origin is irregular. -/
theorem _root_.PParabolic.Examples.Internal.Legacy.Examples.terminal_slice_irregular {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (hpn : 2 < p.val → p.val < n) :
    let Θ : Set (PParabolic.Space n × ℝ) := {z | PParabolic.spatialLength z.1 < 1 ∧ -1 < z.2 ∧ z.2 < 0}
    IsOpen Θ ∧ Bornology.IsBounded Θ ∧ (0 : PParabolic.Space n × ℝ) ∈ frontier Θ ∧
      (∀ ζ : frontier Θ, (ζ : PParabolic.Space n × ℝ) = 0 → ¬ PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ζ) ∧
      ∀ T : PParabolic.IntrinsicData n p, T.theta = Θ → ∀ (a : ℝ) (ha : 0 < a),
        ¬ PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha) := by
  dsimp only
  let Θ : Set (PParabolic.Space n × ℝ) :=
    {z | PParabolic.spatialLength z.1 < 1 ∧ -1 < z.2 ∧ z.2 < 0}
  have htopo := PParabolic.Examples.Internal.Examples.terminal_slice_domain_basic (n := n)
  have hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ := htopo.2.2.2.1
  refine ⟨htopo.2.1, htopo.2.2.1, hzero, ?_, ?_⟩
  · intro ζ hζ
    have hζeq : ζ = ⟨0, hζ ▸ hzero⟩ := by
      apply Subtype.ext
      exact hζ
    rw [hζeq]
    exact PParabolic.Examples.Internal.Examples.terminal_slice_irregular_origin hn p hp hpn
  · intro T hT a ha
    have hsum := PParabolic.Examples.Internal.Examples.terminal_slice_series_converges hn p hp hpn T hT a ha
    exact Wiener.Examples.terminal_slice_summable_not_diverges _ hsum

end Wiener.Examples
