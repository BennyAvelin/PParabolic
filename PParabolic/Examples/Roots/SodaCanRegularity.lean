/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Perron.Perron
public import PParabolic.Capacity.IntrinsicCapacity
import PParabolic.Examples.SodaCan.Proposition
import PParabolic.Examples.SodaCan.Irregular
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.PotentialTheory Wiener.Sufficiency Wiener.Selection Filter
open scoped Topology

/-- The paper's soda-can example: for `2 < p < n`, the origin is regular for
the soda-can domain `{0 < -t < θ |x|^l < θ}` if and only if `p ≤ l`. -/
theorem _root_.PParabolic.Examples.Internal.Legacy.Examples.soda_can_regularity {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (l θ : ℝ) (hl : 0 < l) (hθ : 0 < θ) :
    let Θ : Set (PParabolic.Space n × ℝ) :=
      {z | 0 < -z.2 ∧ -z.2 < θ * PParabolic.spatialLength z.1 ^ l ∧ θ * PParabolic.spatialLength z.1 ^ l < θ}
    IsOpen Θ ∧ Bornology.IsBounded Θ ∧ (0 : PParabolic.Space n × ℝ) ∈ frontier Θ ∧
      ∀ ζ : frontier Θ, (ζ : PParabolic.Space n × ℝ) = 0 → (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ζ ↔ p.val ≤ l) := by
  intro Θ
  have hdomain := PParabolic.Examples.Internal.Examples.soda_can_domain_bounded_open_boundary hn p hp hpn l θ hl hθ
  have hfront : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ := by
    simpa [Θ, PParabolic.Examples.cuspDomain] using hdomain.2.2.2.2.2
  let T : PParabolic.IntrinsicData n p :=
    { theta := Θ
      scale := 8
      threshold := 1
      isOpen := by simpa [Θ, PParabolic.Examples.cuspDomain] using hdomain.1
      isBounded := by simpa [Θ, PParabolic.Examples.cuspDomain] using hdomain.2.2.1
      zero_mem_frontier := hfront
      four_lt_scale := by norm_num
      threshold_pos := by norm_num
      singular_scale := fun _ => rfl }
  have hprop := PParabolic.Examples.Internal.Examples.soda_can_regular_proposition hn p hp hpn l θ hl hθ 1 (by norm_num)
  have horigin :
      PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0, hfront⟩ ↔ p.val ≤ l := by
    simpa [Θ, PParabolic.Examples.cuspDomain] using (hprop.2 T rfl rfl).2.2
  refine ⟨?_, ?_, hfront, ?_⟩
  · simpa [Θ, PParabolic.Examples.cuspDomain] using hdomain.1
  · simpa [Θ, PParabolic.Examples.cuspDomain] using hdomain.2.2.1
  · intro ζ hζ
    have hζeq : ζ = ⟨(0 : PParabolic.Space n × ℝ), hfront⟩ := by
      apply Subtype.ext
      exact hζ
    subst ζ
    exact horigin

end Wiener.Examples
