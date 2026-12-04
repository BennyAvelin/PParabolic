/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.PotentialWienerDefinitions
public import PParabolic.Boundary.Necessity.PotentialWienerDegenerateComparison
public import PParabolic.Boundary.Necessity.PotentialWienerSingularComparison
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set Wiener Wiener.Sufficiency Wiener.Necessity Wiener.Capacity Wiener.Comparison Wiener.PotentialTheory
namespace Wiener.Necessity

theorem _root_.PParabolic.Boundary.Internal.Legacy.Necessity.potential_wiener_criterion {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val) :
    ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (_hbΘ : Bornology.IsBounded Θ)
      (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
      PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0,hzero⟩ ↔
        ∀ (a : ℝ) (ha : 0 < a), PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
          (PParabolic.potentialWienerTerm p Θ hΘ a ha) := by
  intro Θ hΘ hbΘ hzero
  rcases hp with ⟨hpc,hp2⟩ | hp2
  · exact PParabolic.Boundary.Internal.Necessity.potential_singular_criterion hn p hpc hp2 Θ hΘ hbΘ hzero
  · let pp : {p : PParabolic.Exponent // 2 < p.val} := ⟨p,hp2⟩
    obtain ⟨w⟩ := (PParabolic.Boundary.Necessity.remainder_waiting_to_staged_statement hn pp).witness_exists hn pp
    exact PParabolic.Boundary.Internal.Necessity.potential_degenerate_criterion hn pp w Θ hΘ hbΘ hzero

end Wiener.Necessity
end
