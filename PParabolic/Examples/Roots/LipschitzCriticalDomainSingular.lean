/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Perron
public import PParabolic.Capacity.IntrinsicCapacity
import PParabolic.Examples.Lipschitz.LipschitzApplications
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.PotentialTheory Wiener.Sufficiency Wiener.Selection Filter
open scoped Topology

/-- The paper's Lipschitz-critical example (`eq:g-lipschitz-critical-domain`,
`prop:g-lipschitz-singular` (forthcoming revision of arXiv:2610.26466) and the sentence following it):
`Θ_M` is regular at the origin for `p_c < p < 2`.
-/
theorem _root_.PParabolic.Examples.Internal.Legacy.Examples.lipschitz_critical_domain_singular {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) (M : ℝ) (hM : 0 < M) :
    let Θ : Set (PParabolic.Space n × ℝ) :=
      {z | PParabolic.spatialLength z.1 < 1 ∧ -1 < z.2 ∧ z.2 < 1 ∧
        -M * |z.2| ^ (1 / p.val) < z.1 ⟨n - 1, by omega⟩}
    IsOpen Θ ∧ Bornology.IsBounded Θ ∧ (0 : PParabolic.Space n × ℝ) ∈ frontier Θ ∧
      ∀ ζ : frontier Θ, (ζ : PParabolic.Space n × ℝ) = 0 → PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ζ := by
  let Θroot : Set (PParabolic.Space n × ℝ) :=
    {z | PParabolic.spatialLength z.1 < 1 ∧ -1 < z.2 ∧ z.2 < 1 ∧
      -M * |z.2| ^ (1 / p.val) < z.1 ⟨n - 1, by omega⟩}
  have hdomain : Θroot = PParabolic.Examples.lipschitzCriticalDomain hn p M := by
    ext z
    simp only [Θroot, PParabolic.Examples.lipschitzCriticalDomain, Set.mem_setOf_eq, neg_mul]
  have hpone : 1 < p.val := by
    have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hden : 0 < (n : ℝ) + 1 := by positivity
    have hpc1 : 1 < 2 * (n : ℝ) / ((n : ℝ) + 1) := by
      rw [lt_div_iff₀ hden]
      nlinarith [hn1]
    exact lt_trans hpc1 hp.1
  have hbasic := PParabolic.Examples.Internal.Examples.lipschitz_critical_domain_basic hn p hpone M hM
  have hrootBasic : IsOpen Θroot ∧ Bornology.IsBounded Θroot ∧
      (0 : PParabolic.Space n × ℝ) ∈ frontier Θroot := by
    cases hdomain
    exact hbasic
  have hregular := PParabolic.Examples.Internal.Examples.lipschitz_critical_domain_singular_regular hn p hp M hM
  refine ⟨hrootBasic.1, hrootBasic.2.1, hrootBasic.2.2, ?_⟩
  intro ζ hζzero
  let hfrontier : frontier Θroot = frontier (PParabolic.Examples.lipschitzCriticalDomain hn p M) :=
    congrArg frontier hdomain
  let ζd : frontier (PParabolic.Examples.lipschitzCriticalDomain hn p M) := hfrontier ▸ ζ
  have hζd : ζd = ⟨0, hbasic.2.2⟩ := by
    apply Subtype.ext
    exact hζzero
  have hregularD : PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p (PParabolic.Examples.lipschitzCriticalDomain hn p M) ζd := by
    rw [hζd]
    exact hregular
  have htransport : PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p (PParabolic.Examples.lipschitzCriticalDomain hn p M) ζd →
      PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θroot ζ := by
    intro hr
    cases hdomain
    exact hr
  exact htransport hregularD

end Wiener.Examples
