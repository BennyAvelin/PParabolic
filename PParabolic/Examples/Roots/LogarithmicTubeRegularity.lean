/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Perron
public import PParabolic.Capacity.IntrinsicCapacity
import PParabolic.Examples.Tubes.Domains
import PParabolic.Examples.Tubes.Regularity
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.PotentialTheory Wiener.Sufficiency Wiener.Selection Filter
open scoped Topology

/-- The logarithmically shrinking tube is regular at the origin in both exponent ranges. -/
theorem _root_.PParabolic.Examples.Internal.Legacy.Examples.log_tube_regular {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (hpn : 2 < p.val → p.val < n) (γ : ℝ) (hγ : 0 < γ) :
    let Θ : Set (PParabolic.Space n × ℝ) :=
      {z | PParabolic.spatialLength z.1 < (-z.2) ^ (1 / p.val) * Real.log (Real.exp 1 / (-z.2)) ^ (-γ) ∧
        -1 < z.2 ∧ z.2 < 0}
    IsOpen Θ ∧ Bornology.IsBounded Θ ∧ (0 : PParabolic.Space n × ℝ) ∈ frontier Θ ∧
      ∀ ζ : frontier Θ, (ζ : PParabolic.Space n × ℝ) = 0 → PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ζ := by
  dsimp only
  let Θ : Set (PParabolic.Space n × ℝ) :=
    {z | PParabolic.spatialLength z.1 < (-z.2) ^ (1 / p.val) *
        Real.log (Real.exp 1 / (-z.2)) ^ (-γ) ∧ -1 < z.2 ∧ z.2 < 0}
  obtain ⟨hopen, hbounded, hzero⟩ :=
    PParabolic.Examples.Internal.Examples.logarithmic_tube_bounded_open_boundary hn p γ hγ
  have hreg0 : PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0, hzero⟩ := by
    rcases hp with ⟨hpc, hp2⟩ | hpSuper
    · exact PParabolic.Examples.Internal.Examples.logarithmic_tube_singular_regular hn p hpc hp2 γ hγ
    · exact PParabolic.Examples.Internal.Examples.logarithmic_tube_degenerate_regular hn p hpSuper (hpn hpSuper) γ hγ
  refine ⟨hopen, hbounded, hzero, ?_⟩
  intro ζ hz
  have hζ : ζ = ⟨0, hzero⟩ := by
    apply Subtype.ext
    exact hz
  rw [hζ]
  exact hreg0

end Wiener.Examples
