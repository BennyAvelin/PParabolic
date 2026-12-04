/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Analysis.Series.SeriesDivergence
public import PParabolic.Boundary.API.PotentialCriterion
public import PParabolic.Boundary.Necessity.PotentialWienerCriterion
public import PParabolic.Boundary.Necessity.PotentialWienerDefinitions.Core
public import PParabolic.Perron.API.IsRegularBoundaryPoint

/-! Comparator solution declarations for PotentialCriterion. -/

@[expose] public section

namespace PParabolic.Comparator.PotentialCriterion
end PParabolic.Comparator.PotentialCriterion

namespace PParabolic.Boundary.Internal.Legacy.Necessity

section solution_001

open Set Wiener Wiener.Sufficiency Wiener.Necessity Wiener.Capacity Wiener.Comparison Wiener.PotentialTheory

open Wiener.Necessity

theorem _root_.PParabolic.Comparator.PotentialCriterion.potential_wiener_criterion {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val) :
    ∀ (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (_hbΘ : Bornology.IsBounded Θ)
      (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ),
      PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0,hzero⟩ ↔
        ∀ (a : ℝ) (ha : 0 < a), PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
          (PParabolic.potentialWienerTerm p Θ hΘ a ha) := by
  first | exact PParabolic.Boundary.Internal.Legacy.Necessity.potential_wiener_criterion | (apply PParabolic.Boundary.Internal.Legacy.Necessity.potential_wiener_criterion; all_goals assumption)

end solution_001

end PParabolic.Boundary.Internal.Legacy.Necessity

namespace PParabolic.Comparator.PotentialCriterion

end PParabolic.Comparator.PotentialCriterion

namespace PParabolic

section solution_002

open Set

open scoped BigOperators

open PParabolic

theorem _root_.PParabolic.Comparator.PotentialCriterion.wienerCriterion {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (_hbΘ : Bornology.IsBounded Θ)
    (hzero : (0 : Space n × ℝ) ∈ frontier Θ) :
    IsRegularBoundaryPoint p Θ ⟨0, hzero⟩ ↔
      ∀ (a : ℝ) (ha : 0 < a), ¬ Summable (potentialWienerTerm p Θ hΘ a ha) := by
  first | exact PParabolic.wienerCriterion | (apply PParabolic.wienerCriterion; all_goals assumption)

end solution_002

end PParabolic

namespace PParabolic.Comparator.PotentialCriterion

end PParabolic.Comparator.PotentialCriterion
