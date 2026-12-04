/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Perron
public import PParabolic.Capacity.IntrinsicCapacity
import PParabolic.Examples.LipschitzCritical.CriticalIrregularity
import PParabolic.Examples.Lipschitz.LipschitzApplications
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.PotentialTheory Wiener.Sufficiency Wiener.Selection

/-- The Lipschitz critical irregularity result (see `prop:g-lipschitz-critical-irregular`).
The Wiener-series clauses hold for every intrinsic data on `Θ_M` (every `L>4`, `C_*>0`).
-/
theorem _root_.PParabolic.Examples.Internal.Legacy.Examples.lipschitz_critical_domain {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (M : ℝ) (hM : 0 < M) :
    let Θ : Set (PParabolic.Space n × ℝ) :=
      {z | PParabolic.spatialLength z.1 < 1 ∧ -1 < z.2 ∧ z.2 < 1 ∧
        -M * |z.2| ^ (1 / p.val) < z.1 ⟨n - 1, by omega⟩}
    IsOpen Θ ∧ Bornology.IsBounded Θ ∧ (0 : PParabolic.Space n × ℝ) ∈ frontier Θ ∧
      (∀ ζ : frontier Θ, (ζ : PParabolic.Space n × ℝ) = 0 → ¬ PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ζ) ∧
      ∀ T : PParabolic.IntrinsicData n p, T.theta = Θ →
        (∀ (a : ℝ) (ha : 0 < a), a < (2 * M ^ p.val) ^ (1 / (p.val - 2)) →
          (∃ j₀ : ℕ, ∀ j ≥ j₀, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j = 0) ∧
          ¬ PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha)) ∧
        ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ (a : ℝ) (ha : 0 < a), a₀ ≤ a →
          PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha) := by
  have hpone : 1 < p.val := by linarith [p.pos]
  let Θroot : Set (PParabolic.Space n × ℝ) :=
    {z | PParabolic.spatialLength z.1 < 1 ∧ -1 < z.2 ∧ z.2 < 1 ∧
      -M * |z.2| ^ (1 / p.val) < z.1 ⟨n - 1, by omega⟩}
  have hdomain : Θroot = PParabolic.Examples.lipschitzCriticalDomain hn p M := by
    ext z
    simp only [Θroot, PParabolic.Examples.lipschitzCriticalDomain, Set.mem_setOf_eq, neg_mul]
  have hbasic := PParabolic.Examples.Internal.Examples.lipschitz_critical_domain_basic hn p hpone M hM
  have hrootBasic : IsOpen Θroot ∧ Bornology.IsBounded Θroot ∧
      (0 : PParabolic.Space n × ℝ) ∈ frontier Θroot := by
    cases hdomain
    exact hbasic
  refine ⟨hrootBasic.1, hrootBasic.2.1, hrootBasic.2.2, ?_, ?_⟩
  · intro ζ hζzero
    have hnot := PParabolic.Examples.Internal.Examples.lipschitz_critical_irregular_via_main hn p hp hpn M hM
    let hfrontier : frontier Θroot = frontier (PParabolic.Examples.lipschitzCriticalDomain hn p M) :=
      congrArg frontier hdomain
    let ζd : frontier (PParabolic.Examples.lipschitzCriticalDomain hn p M) := hfrontier ▸ ζ
    have hζd : ζd = ⟨0, hbasic.2.2⟩ := by
      apply Subtype.ext
      exact hζzero
    have htransport : PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θroot ζ →
        PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p (PParabolic.Examples.lipschitzCriticalDomain hn p M) ζd := by
      intro hreg
      cases hdomain
      exact hreg
    intro hreg
    have hregD := htransport hreg
    exact hnot (hζd ▸ hregD)
  · intro T hT
    have hTdomain : T.theta = PParabolic.Examples.lipschitzCriticalDomain hn p M := by
      change T.theta = Θroot at hT
      cases hdomain
      exact hT
    constructor
    · intro a ha hsmall
      obtain ⟨j₀, hzeroTail⟩ :=
        PParabolic.Examples.Internal.Examples.lipschitz_critical_zero_tail hn p hp hpn M hM a ha hsmall
      have hsum := PParabolic.Examples.Internal.Examples.lipschitz_critical_small_height_convergence
        hn p hp hpn M hM a ha hsmall T hTdomain
      have hnonneg (j : ℕ) : 0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j := by
        classical
        let A := PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inr hp) T a ha j
        have hB : BddAbove (A ∪ {0}) := by
          refine ⟨a, ?_⟩
          rintro x (hx | hx)
          · rcases hx with ⟨_hj, _hq, hqa, _hcap⟩
            exact hqa
          · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
        change 0 ≤ sSup (A ∪ {0})
        exact le_csSup hB (Or.inr (Set.mem_singleton 0))
      have hnotdiv : ¬ PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha) := by
        intro hdiv
        unfold PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries at hdiv
        apply hdiv
        refine ⟨∑' j : ℕ, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j, ?_⟩
        rintro _ ⟨N, rfl⟩
        exact hsum.sum_le_tsum (Finset.Icc 1 N) (fun j _ => hnonneg j)
      exact ⟨⟨j₀, fun j hj => hzeroTail T hTdomain j hj⟩, hnotdiv⟩
    · obtain ⟨a₀, ha₀, hlarge⟩ :=
        PParabolic.Examples.Internal.Examples.lipschitz_critical_large_height_divergence hn p hp hpn M hM
          T.threshold T.threshold_pos
      exact ⟨a₀, ha₀, fun a _ha hcut => hlarge T hTdomain rfl a hcut⟩

end Wiener.Examples
