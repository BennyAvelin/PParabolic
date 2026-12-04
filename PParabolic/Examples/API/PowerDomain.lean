/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Examples.Roots.PowerDomainCriticalHeights
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Examples.Roots.PowerDomainRegularityDegenerate
public import PParabolic.Examples.Roots.PowerDomainRegularitySingular
public import PParabolic.Examples.PowerDomain.PowerDomain
public import PParabolic.Perron.API.IsRegularBoundaryPoint

/-! Regularity and geometry of power domains in the degenerate and singular ranges. -/

@[expose] public section

open Set

noncomputable section

namespace PParabolic.Examples

/-- The power domain is open for positive coefficient and exponent in the degenerate range. -/
theorem isOpen_powerDomain {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (C β : ℝ) (hC : 0 < C) (hβ : 0 < β) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.powerDomain (n := n) C β)
    IsOpen Θ := by
  exact (Internal.Legacy.Examples.power_domain_regularity_degenerate hn p hp hpn C β hC hβ).1

/-- The power domain is bounded for positive coefficient and exponent in the degenerate range. -/
theorem isBounded_powerDomain {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (C β : ℝ) (hC : 0 < C) (hβ : 0 < β) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.powerDomain (n := n) C β)
    Bornology.IsBounded Θ := by
  exact (Internal.Legacy.Examples.power_domain_regularity_degenerate hn p hp hpn C β hC hβ).2.1

/-- The origin lies on the frontier of the power domain in the degenerate range. -/
theorem zero_mem_frontier_powerDomain {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (C β : ℝ) (hC : 0 < C) (hβ : 0 < β) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.powerDomain (n := n) C β)
    (0 : Space n × ℝ) ∈ frontier Θ := by
  exact (Internal.Legacy.Examples.power_domain_regularity_degenerate hn p hp hpn C β hC hβ).2.2.1

/-- The origin of a degenerate power domain is regular exactly above the critical exponent. -/
theorem powerDomain_regular_iff_degenerate {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (C β : ℝ) (hC : 0 < C) (hβ : 0 < β) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.powerDomain (n := n) C β)
    ∀ ζ : frontier Θ, (ζ : Space n × ℝ) = 0 →
        (IsRegularBoundaryPoint p Θ ζ ↔ 1 / p.val < β) := by
  exact (Internal.Legacy.Examples.power_domain_regularity_degenerate hn p hp hpn C β hC hβ).2.2.2

/-- The power domain is open for positive coefficient and exponent in the singular range. -/
theorem isOpen_powerDomain_singular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) (C β : ℝ) (hC : 0 < C)
    (hβ : 0 < β) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.powerDomain (n := n) C β)
    IsOpen Θ := by
  exact (Internal.Legacy.Examples.power_domain_regularity_singular hn p hp C β hC hβ).1

/-- The power domain is bounded for positive coefficient and exponent in the singular range. -/
theorem isBounded_powerDomain_singular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) (C β : ℝ) (hC : 0 < C)
    (hβ : 0 < β) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.powerDomain (n := n) C β)
    Bornology.IsBounded Θ := by
  exact (Internal.Legacy.Examples.power_domain_regularity_singular hn p hp C β hC hβ).2.1

/-- The origin lies on the frontier of the power domain in the singular range. -/
theorem zero_mem_frontier_powerDomain_singular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) (C β : ℝ) (hC : 0 < C)
    (hβ : 0 < β) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.powerDomain (n := n) C β)
    (0 : Space n × ℝ) ∈ frontier Θ := by
  exact (Internal.Legacy.Examples.power_domain_regularity_singular hn p hp C β hC hβ).2.2.1

/-- The origin of a singular power domain is regular exactly at or above the critical exponent. -/
theorem powerDomain_regular_iff_singular {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) (C β : ℝ) (hC : 0 < C)
    (hβ : 0 < β) :
    let Θ : Set (Space n × ℝ) :=
      (PParabolic.Examples.powerDomain (n := n) C β)
    ∀ ζ : frontier Θ, (ζ : Space n × ℝ) = 0 →
        (IsRegularBoundaryPoint p Θ ζ ↔ 1 / p.val ≤ β) := by
  exact (Internal.Legacy.Examples.power_domain_regularity_singular hn p hp C β hC hβ).2.2.2

end PParabolic.Examples

open scoped BigOperators Topology

namespace PParabolic


/-- The critical height of a power domain with coefficient `C`. -/
def Examples.powerDomainCriticalHeight (p : Exponent) (C : ℝ) : ℝ :=
  (2 * C ^ p.val) ^ (1 / (p.val - 2))

/-- A reception factor fixed before the domain coefficient and shared by both height bounds. -/
structure CriticalHeightCertificate {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (Cstar : ℝ) (hCstar : 0 < Cstar) where
  /-- The time reception factor. -/
  η : ℝ
  /-- The time factor is positive. -/
  η_pos : 0 < η
  /-- The time factor is less than one. -/
  η_lt_one : η < 1
  /-- Small heights give empty tests, zero terms, and summability. -/
  below : ∀ (C : ℝ), 0 < C → ∀ T : IntrinsicData n p,
    T.theta = PParabolic.Examples.powerDomain (n := n) C (1/p.val) → T.threshold = Cstar →
    ∀ (a : ℝ) (ha : 0 < a), a < Examples.powerDomainCriticalHeight p C →
      (∃ j₀ : ℕ, ∀ j ≥ j₀,
        (∀ (q : ℝ) (hq : 0 < q), q ≤ a → intrinsicTestSet T j q hq = ∅) ∧
        intrinsicWienerTerm hn p (Or.inr hp) T a ha j = 0) ∧
      Summable (intrinsicWienerTerm hn p (Or.inr hp) T a ha)
  /-- Large heights give a positive lower bound on every term from index three. -/
  above : ∀ (C : ℝ), 0 < C → ∀ T : IntrinsicData n p,
    T.theta = PParabolic.Examples.powerDomain (n := n) C (1/p.val) → T.threshold = Cstar →
    ∀ qs : ℝ, 0 < qs → 4*C*4^(1/p.val) ≤ qs^((p.val-2)/p.val) →
    ∀ (a : ℝ) (ha : 0 < a), qs/η ≤ a → ∀ j : ℕ, 3 ≤ j →
      qs ≤ intrinsicWienerTerm hn p (Or.inr hp) T a ha j

/-- The power-domain critical-height theorem supplies a common reception factor. -/
theorem criticalHeightCertificate_exists {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (Cstar : ℝ) (hCstar : 0 < Cstar) :
    Nonempty (CriticalHeightCertificate hn p hp hpn Cstar hCstar) := by
  have divergence_iff_not_summable (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
      Analysis.Internal.Selection.DivergesNonnegativeSeries f ↔ ¬ Summable f := by
    classical
    unfold Analysis.Internal.Selection.DivergesNonnegativeSeries
    constructor
    · intro hdiv hsum
      apply hdiv
      refine ⟨∑' j, f j, ?_⟩
      rintro _ ⟨N, rfl⟩
      exact hsum.sum_le_tsum _ (fun i _ => hf i)
    · intro hsum hbounded
      obtain ⟨C, hC⟩ := hbounded
      apply hsum
      apply summable_of_sum_range_le hf (c := f 0 + C)
      intro N
      have hsub : Finset.range N ⊆ insert 0 (Finset.Icc 1 N) := by
        intro j hj
        simp only [Finset.mem_range] at hj
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hf j)
      have hn : 0 ∉ Finset.Icc 1 N := by simp
      rw [Finset.sum_insert hn] at hle
      exact hle.trans (add_le_add (le_refl (f 0)) (hC ⟨N, rfl⟩))
  have omega_divergence_iff (T : IntrinsicData n p) (a : ℝ) (ha : 0 < a) :
      Analysis.Internal.Selection.DivergesNonnegativeSeries
        (Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha) ↔
      ¬ Summable (Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha) := by
    apply divergence_iff_not_summable
    intro j
    change 0 ≤ sSup (Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet
      hn p (Or.inr hp) T a ha j ∪ {0})
    have hB : BddAbove (Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet
        hn p (Or.inr hp) T a ha j ∪ {0}) := by
      refine ⟨a, ?_⟩
      rintro x (hx | hx)
      · exact hx.2.2.1
      · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
    exact le_csSup hB (Or.inr (Set.mem_singleton 0))
  obtain ⟨η,hη,hη1,h⟩ :=
    Examples.Internal.Legacy.Examples.power_domain_critical_heights hn p hp hpn Cstar hCstar
  refine ⟨{ η := η, η_pos := hη, η_lt_one := hη1, below := ?_, above := ?_ }⟩
  · intro C hC T hT hthreshold
    simpa only [Examples.powerDomain, Examples.powerDomainCriticalHeight, intrinsicWienerTerm,
      omega_divergence_iff, not_not] using (h C hC T hT hthreshold).1
  · intro C hC T hT hthreshold
    exact (h C hC T hT hthreshold).2

/-- Recombine the small- and large-height conclusions using the same reception factor. -/
theorem CriticalHeightCertificate.reconstruct_joint {n : ℕ} {hn : 2 ≤ n} {p : Exponent} {hp : 2 < p.val}
 {hpn : p.val < n} {Cstar : ℝ} {hCstar : 0 < Cstar}
 (c : CriticalHeightCertificate hn p hp hpn Cstar hCstar) :
 ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      ∀ C : ℝ, 0 < C →
        let Θ : Set (Space n × ℝ) :=
          (PParabolic.Examples.powerDomain (n := n) C (1 / p.val))
        ∀ T : IntrinsicData n p, T.theta = Θ → T.threshold = Cstar →
          (∀ (a : ℝ) (ha : 0 < a), a < (2 * C ^ p.val) ^ (1 / (p.val - 2)) →
            (∃ j₀ : ℕ, ∀ j ≥ j₀,
              (∀ (q : ℝ) (hq : 0 < q), q ≤ a → intrinsicTestSet T j q hq = ∅) ∧
              intrinsicWienerTerm hn p (Or.inr hp) T a ha j = 0) ∧
            Summable (intrinsicWienerTerm hn p (Or.inr hp) T a ha)) ∧
          ∀ qs : ℝ, 0 < qs → 4 * C * 4 ^ (1 / p.val) ≤ qs ^ ((p.val - 2) / p.val) →
            ∀ (a : ℝ) (ha : 0 < a), qs / η ≤ a →
              ∀ j : ℕ, 3 ≤ j → qs ≤ intrinsicWienerTerm hn p (Or.inr hp) T a ha j := by
  refine ⟨c.η,c.η_pos,c.η_lt_one,?_⟩
  intro C hC
  dsimp only
  intro T hT hthreshold
  exact ⟨c.below C hC T hT hthreshold, c.above C hC T hT hthreshold⟩

/-- The intrinsic Wiener terms are summable below the critical height. -/
theorem CriticalHeightCertificate.summable_below {n : ℕ} {hn : 2 ≤ n}
    {p : Exponent} {hp : 2 < p.val} {hpn : p.val < n} {Cstar : ℝ} {hCstar : 0 < Cstar}
    (c : CriticalHeightCertificate hn p hp hpn Cstar hCstar)
    (C : ℝ) (hC : 0 < C) (T : IntrinsicData n p)
    (hT : T.theta = PParabolic.Examples.powerDomain (n := n) C (1/p.val))
    (hthreshold : T.threshold = Cstar) (a : ℝ) (ha : 0 < a)
    (hbelow : a < Examples.powerDomainCriticalHeight p C) :
    Summable (intrinsicWienerTerm hn p (Or.inr hp) T a ha) :=
  (c.below C hC T hT hthreshold a ha hbelow).2

/-- The intrinsic Wiener terms eventually vanish below the critical height. -/
theorem CriticalHeightCertificate.eventually_zero_below {n : ℕ} {hn : 2 ≤ n}
    {p : Exponent} {hp : 2 < p.val} {hpn : p.val < n} {Cstar : ℝ} {hCstar : 0 < Cstar}
    (c : CriticalHeightCertificate hn p hp hpn Cstar hCstar)
    (C : ℝ) (hC : 0 < C) (T : IntrinsicData n p)
    (hT : T.theta = PParabolic.Examples.powerDomain (n := n) C (1/p.val))
    (hthreshold : T.threshold = Cstar) (a : ℝ) (ha : 0 < a)
    (hbelow : a < Examples.powerDomainCriticalHeight p C) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, intrinsicWienerTerm hn p (Or.inr hp) T a ha j = 0 := by
  obtain ⟨j₀,h⟩ := (c.below C hC T hT hthreshold a ha hbelow).1
  exact ⟨j₀,fun j hj => (h j hj).2⟩

/-- All admissible compact tests eventually become empty below the critical height. -/
theorem CriticalHeightCertificate.eventually_empty_below {n : ℕ} {hn : 2 ≤ n}
    {p : Exponent} {hp : 2 < p.val} {hpn : p.val < n} {Cstar : ℝ} {hCstar : 0 < Cstar}
    (c : CriticalHeightCertificate hn p hp hpn Cstar hCstar)
    (C : ℝ) (hC : 0 < C) (T : IntrinsicData n p)
    (hT : T.theta = PParabolic.Examples.powerDomain (n := n) C (1/p.val))
    (hthreshold : T.threshold = Cstar) (a : ℝ) (ha : 0 < a)
    (hbelow : a < Examples.powerDomainCriticalHeight p C) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ (q : ℝ) (hq : 0 < q), q ≤ a → intrinsicTestSet T j q hq = ∅ := by
  obtain ⟨j₀,h⟩ := (c.below C hC T hT hthreshold a ha hbelow).1
  exact ⟨j₀,fun j hj => (h j hj).1⟩

/-- The intrinsic Wiener terms have a uniform positive lower bound above the stated height. -/
theorem CriticalHeightCertificate.lower_bound_above {n : ℕ} {hn : 2 ≤ n}
    {p : Exponent} {hp : 2 < p.val} {hpn : p.val < n} {Cstar : ℝ} {hCstar : 0 < Cstar}
    (c : CriticalHeightCertificate hn p hp hpn Cstar hCstar)
    (C : ℝ) (hC : 0 < C) (T : IntrinsicData n p)
    (hT : T.theta = PParabolic.Examples.powerDomain (n := n) C (1/p.val))
    (hthreshold : T.threshold = Cstar) (qs : ℝ) (hqs : 0 < qs)
    (hscale : 4*C*4^(1/p.val) ≤ qs^((p.val-2)/p.val))
    (a : ℝ) (ha : 0 < a) (habove : qs/c.η ≤ a) (j : ℕ) (hj : 3 ≤ j) :
    qs ≤ intrinsicWienerTerm hn p (Or.inr hp) T a ha j :=
  c.above C hC T hT hthreshold qs hqs hscale a ha habove j hj

/-- A power domain admits a certificate for both critical-height regimes. -/
theorem Examples.powerDomain_critical_heights {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (Cstar : ℝ) (hCstar : 0 < Cstar) :
    Nonempty (CriticalHeightCertificate hn p hp hpn Cstar hCstar) :=
  criticalHeightCertificate_exists hn p hp hpn Cstar hCstar

end PParabolic
