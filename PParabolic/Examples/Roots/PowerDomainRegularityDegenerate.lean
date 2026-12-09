/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Perron
public import PParabolic.Capacity.IntrinsicCapacity
import PParabolic.Examples.PowerDomain.RegularApplication
import PParabolic.Examples.PowerDomain.IrregularApplication
import PParabolic.Examples.PowerDomain.PowerDomain
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.PotentialTheory Wiener.Sufficiency Wiener.Selection

/-- The paper's power-domain example (`eq:g-power-domain`, Table
`tab:g-power-classification`, row `2<p<n`), Proposition
`prop:g-power-divergence` and the following irregularity statement, with
`cor:intrinsic-wiener-intro`. -/
theorem _root_.PParabolic.Examples.Internal.Legacy.Examples.power_domain_regularity_degenerate {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (C β : ℝ) (hC : 0 < C) (hβ : 0 < β) :
    let Θ : Set (PParabolic.Space n × ℝ) :=
      {z | PParabolic.spatialLength z.1 < C * (-z.2) ^ β ∧ -1 < z.2 ∧ z.2 < 0}
    IsOpen Θ ∧ Bornology.IsBounded Θ ∧ (0 : PParabolic.Space n × ℝ) ∈ frontier Θ ∧
      ∀ ζ : frontier Θ, (ζ : PParabolic.Space n × ℝ) = 0 →
        (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ζ ↔ 1 / p.val < β) := by
  classical
  dsimp only
  let Θ : Set (PParabolic.Space n × ℝ) := PParabolic.Examples.powerDomain (n := n) C β
  have htopo := PParabolic.Examples.Internal.Examples.power_domain_bounded_open_boundary hn C β hC hβ
  have hΘ : Θ = {z | PParabolic.spatialLength z.1 < C * (-z.2) ^ β ∧ -1 < z.2 ∧ z.2 < 0} := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Θ, PParabolic.Examples.powerDomain] using htopo.1
  · simpa [Θ, PParabolic.Examples.powerDomain] using htopo.2.1
  · simpa [Θ, PParabolic.Examples.powerDomain] using htopo.2.2
  · intro ζ hζ
    have hzfront : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ := by
      simpa [Θ] using htopo.2.2
    have hzeq : ζ = ⟨0, hzfront⟩ := by
      apply Subtype.ext
      exact hζ
    subst ζ
    constructor
    · intro hregular
      by_contra hnot
      have hbeta_le : β ≤ 1 / p.val := le_of_not_gt hnot
      have hirregular := PParabolic.Examples.Internal.Examples.power_domain_irregular_application hn p hp hpn C β hC hβ hbeta_le
      apply hirregular
      simpa [Θ, PParabolic.Examples.powerDomain] using hregular
    · intro hsuper
      have hregular := PParabolic.Examples.Internal.Examples.power_domain_regular_application
        hn p hp hpn C β hC hsuper
      simpa [Θ, PParabolic.Examples.powerDomain] using hregular

end Wiener.Examples
