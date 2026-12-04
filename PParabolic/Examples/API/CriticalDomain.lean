/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Examples.Roots.LipschitzCriticalDomain
public import PParabolic.Examples.Roots.LipschitzCriticalDomainSingular
public import PParabolic.Examples.LipschitzCritical.CriticalIrregularity
public import PParabolic.Examples.BallBand.Admissibility
public import PParabolic.Perron.API.IsRegularBoundaryPoint

/-! Geometry, boundary regularity, and intrinsic series for the critical Lipschitz domain. -/

@[expose] public section

open Set
open scoped Topology

noncomputable section

namespace PParabolic.Examples

/-- The critical Lipschitz domain is open in the degenerate range. -/
theorem isOpen_lipschitzCriticalDomain {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (M : ℝ) (hM : 0 < M) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.lipschitzCriticalDomain hn p M)
    IsOpen Θ := by
  exact (Internal.Legacy.Examples.lipschitz_critical_domain hn p hp hpn M hM).1

/-- The critical Lipschitz domain is bounded in the degenerate range. -/
theorem isBounded_lipschitzCriticalDomain {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (M : ℝ) (hM : 0 < M) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.lipschitzCriticalDomain hn p M)
    Bornology.IsBounded Θ := by
  exact (Internal.Legacy.Examples.lipschitz_critical_domain hn p hp hpn M hM).2.1

/-- The origin lies on the boundary of the critical Lipschitz domain. -/
theorem zero_mem_frontier_lipschitzCriticalDomain {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (M : ℝ) (hM : 0 < M) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.lipschitzCriticalDomain hn p M)
    (0 : Space n × ℝ) ∈ frontier Θ := by
  exact (Internal.Legacy.Examples.lipschitz_critical_domain hn p hp hpn M hM).2.2.1

/-- The origin is irregular for the critical Lipschitz domain in the degenerate range. -/
theorem lipschitzCriticalDomain_not_regular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (M : ℝ) (hM : 0 < M) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.lipschitzCriticalDomain hn p M)
    (∀ ζ : frontier Θ, (ζ : Space n × ℝ) = 0 → ¬ IsRegularBoundaryPoint p Θ ζ) := by
  exact (Internal.Legacy.Examples.lipschitz_critical_domain hn p hp hpn M hM).2.2.2.1

/-- The intrinsic series converges at small heights and diverges at all sufficiently large heights. -/
theorem series_lipschitzCriticalDomain_not_regular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (M : ℝ) (hM : 0 < M) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.lipschitzCriticalDomain hn p M)
    ∀ T : IntrinsicData n p, T.theta = Θ →
        (∀ (a : ℝ) (ha : 0 < a), a < (2 * M ^ p.val) ^ (1 / (p.val - 2)) →
          (∃ j₀ : ℕ, ∀ j ≥ j₀, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j = 0) ∧
          Summable (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha)) ∧
        ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ (a : ℝ) (ha : 0 < a), a₀ ≤ a →
          ¬ Summable (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha) := by
  dsimp only
  intro T hT
  obtain ⟨hsmall, a₀, ha₀, hlarge⟩ :=
    (Internal.Legacy.Examples.lipschitz_critical_domain hn p hp hpn M hM).2.2.2.2 T hT
  constructor
  · intro a ha hcut
    exact ⟨(hsmall a ha hcut).1,
      Internal.Examples.lipschitz_critical_small_height_convergence hn p hp hpn M hM
        a ha hcut T hT⟩
  · refine ⟨a₀, ha₀, ?_⟩
    intro a ha hcut hsum
    apply hlarge a ha hcut
    refine ⟨∑' j, Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact hsum.sum_le_tsum (Finset.Icc 1 N) (fun j _ =>
      (Internal.Examples.BallBand.ballBand_omega_bounds hn p (Or.inr hp) T a ha j).1)

/-- The critical Lipschitz domain is open in the singular range. -/
theorem isOpen_lipschitzCriticalDomain_singular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) (M : ℝ) (hM : 0 < M) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.lipschitzCriticalDomain hn p M)
    IsOpen Θ := by
  exact (Internal.Legacy.Examples.lipschitz_critical_domain_singular hn p hp M hM).1

/-- The critical Lipschitz domain is bounded in the singular range. -/
theorem isBounded_lipschitzCriticalDomain_singular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) (M : ℝ) (hM : 0 < M) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.lipschitzCriticalDomain hn p M)
    Bornology.IsBounded Θ := by
  exact (Internal.Legacy.Examples.lipschitz_critical_domain_singular hn p hp M hM).2.1

/-- The origin lies on the boundary of the critical Lipschitz domain in the singular range. -/
theorem zero_mem_frontier_lipschitzCriticalDomain_singular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) (M : ℝ) (hM : 0 < M) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.lipschitzCriticalDomain hn p M)
    (0 : Space n × ℝ) ∈ frontier Θ := by
  exact (Internal.Legacy.Examples.lipschitz_critical_domain_singular hn p hp M hM).2.2.1

/-- The origin is regular for the critical Lipschitz domain in the singular range. -/
theorem lipschitzCriticalDomain_regular_singular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) (M : ℝ) (hM : 0 < M) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.lipschitzCriticalDomain hn p M)
    ∀ ζ : frontier Θ, (ζ : Space n × ℝ) = 0 → IsRegularBoundaryPoint p Θ ζ := by
  exact (Internal.Legacy.Examples.lipschitz_critical_domain_singular hn p hp M hM).2.2.2

end PParabolic.Examples
