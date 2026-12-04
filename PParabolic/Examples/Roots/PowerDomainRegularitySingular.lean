/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Perron.Perron
public import PParabolic.Capacity.IntrinsicCapacity
import PParabolic.Examples.PowerDomain.PowerDomain
import PParabolic.Examples.PowerDomain.SingularPowerApplications
import PParabolic.Examples.PowerDomain.SingularPowerAdmissibilityProvider
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.PotentialTheory Wiener.Sufficiency Wiener.Selection

/-- The paper's power-domain example (`eq:g-power-domain`, Table
`tab:g-power-classification`, row `pc<p<2`), Proposition
`prop:g-singular-power`. -/
theorem _root_.PParabolic.Examples.Internal.Legacy.Examples.power_domain_regularity_singular {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) (C β : ℝ) (hC : 0 < C)
    (hβ : 0 < β) :
    let Θ : Set (PParabolic.Space n × ℝ) :=
      {z | PParabolic.spatialLength z.1 < C * (-z.2) ^ β ∧ -1 < z.2 ∧ z.2 < 0}
    IsOpen Θ ∧ Bornology.IsBounded Θ ∧ (0 : PParabolic.Space n × ℝ) ∈ frontier Θ ∧
      ∀ ζ : frontier Θ, (ζ : PParabolic.Space n × ℝ) = 0 →
        (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ζ ↔ 1 / p.val ≤ β) := by
  dsimp only
  have hdom := PParabolic.Examples.Internal.Examples.power_domain_bounded_open_boundary hn C β hC hβ
  have hstage := PParabolic.Examples.Internal.Examples.singular_power_term_admissibility_provider hn p hp C β hC
  have hprop := PParabolic.Examples.Internal.Examples.singular_power_proposition hn p hp C β hC hβ hstage
  rcases hprop with ⟨_, _, _, hreg⟩
  have hzero : (0 : PParabolic.Space n × ℝ) ∈
      frontier (PParabolic.Examples.powerDomain (n := n) C β) := hdom.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [PParabolic.Examples.powerDomain] using hdom.1
  · simpa only [PParabolic.Examples.powerDomain] using hdom.2.1
  · simpa only [PParabolic.Examples.powerDomain] using hzero
  · intro ζ hζ
    let z0 : frontier (PParabolic.Examples.powerDomain (n := n) C β) := ⟨0, hzero⟩
    have heq : ζ = z0 := by
      apply Subtype.ext
      simpa only [z0] using hζ
    subst ζ
    simpa only [PParabolic.Examples.powerDomain, z0] using hreg

end Wiener.Examples
