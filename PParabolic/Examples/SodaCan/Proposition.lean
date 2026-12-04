/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import PParabolic.Examples.SodaCan.PartI
import PParabolic.Examples.SodaCan.Divergence
import PParabolic.Examples.SodaCan.RegularApplication
public import PParabolic.Examples.SodaCan.Irregular
import PParabolic.Examples.BallBand.Final
import PParabolic.Examples.SodaCan.BallInComplement
public import PParabolic.Equation.Scaling.IntrinsicGeometry
public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.Analysis.Series.SeriesDivergence
public import PParabolic.Perron.Perron
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Basic
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples

open Set MeasureTheory Wiener Wiener.Sufficiency Wiener.Selection Wiener.PotentialTheory
open scoped Topology

/-- The full soda-can proposition, combining both geometric regimes, the
series statements at every height, and the intrinsic-Wiener regularity test. -/
theorem _root_.PParabolic.Examples.Internal.Examples.soda_can_regular_proposition
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hpn : p.val < n) (l theta : ℝ) (hl : 0 < l) (htheta : 0 < theta)
    (Cstar : ℝ) (hCstar : 0 < Cstar) :
    (∀ a : ℝ, (ha : 0 < a) →
      ((p.val ≤ l →
          ∃ q0 : ℝ, ∃ _ : 0 < q0, ∃ j0 : ℕ, 1 ≤ j0 ∧
            q0 ≤ a ∧ ∀ (T : PParabolic.IntrinsicData n p),
              T.theta = PParabolic.Examples.cuspDomain l theta → T.threshold = Cstar →
              ∀ j : ℕ, j0 ≤ j →
                q0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j) ∧
        (l < p.val →
          let lam : ℝ := (n : ℝ) * (p.val - 2) + p.val
          ∃ j0 : ℕ, 1 ≤ j0 ∧
            ∀ (C' : ℝ) (hC' : 0 < C') (T : PParabolic.IntrinsicData n p),
              T.theta = PParabolic.Examples.cuspDomain l theta → T.threshold = C' →
              ∀ j : ℕ, j0 ≤ j →
                PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j ≤
                  PParabolic.Examples.Internal.Examples.sodaCanAdmissibleBoundConstant hn p hp C' hC' *
                    a ^ (p.val * (p.val - 1) / lam) *
                    (4 / theta) ^ (p.val * ((n : ℝ) - p.val) / (l * lam)) *
                    (2 : ℝ) ^ (-(j : ℝ) * ((n : ℝ) - p.val) * (p.val - l) /
                      (l * lam))))) ∧
    (∀ (T : PParabolic.IntrinsicData n p), T.theta = PParabolic.Examples.cuspDomain l theta →
      T.threshold = Cstar →
      ((p.val ≤ l → ∀ a : ℝ, (ha : 0 < a) →
          PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha)) ∧
        (l < p.val → ∀ a : ℝ, (ha : 0 < a) →
          Summable (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha)) ∧
        (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p (PParabolic.Examples.cuspDomain l theta)
          ⟨0, (PParabolic.Examples.Internal.Examples.soda_can_domain_bounded_open_boundary hn p hp hpn l theta hl htheta).2.2.2.2.2⟩ ↔
            p.val ≤ l))) := by
  have hdomain := PParabolic.Examples.Internal.Examples.soda_can_domain_bounded_open_boundary hn p hp hpn l theta hl htheta
  have hfront : (0 : PParabolic.Space n × ℝ) ∈ frontier (PParabolic.Examples.cuspDomain l theta) :=
    hdomain.2.2.2.2.2
  have hitems : ∀ a : ℝ, (ha : 0 < a) →
      ((p.val ≤ l →
          ∃ q0 : ℝ, ∃ _ : 0 < q0, ∃ j0 : ℕ, 1 ≤ j0 ∧
            q0 ≤ a ∧ ∀ (T : PParabolic.IntrinsicData n p),
              T.theta = PParabolic.Examples.cuspDomain l theta → T.threshold = Cstar →
              ∀ j : ℕ, j0 ≤ j → q0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j) ∧
        (l < p.val →
          let lam : ℝ := (n : ℝ) * (p.val - 2) + p.val
          ∃ j0 : ℕ, 1 ≤ j0 ∧
            ∀ (C' : ℝ) (hC' : 0 < C') (T : PParabolic.IntrinsicData n p),
              T.theta = PParabolic.Examples.cuspDomain l theta → T.threshold = C' →
              ∀ j : ℕ, j0 ≤ j →
                PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j ≤
                  PParabolic.Examples.Internal.Examples.sodaCanAdmissibleBoundConstant hn p hp C' hC' *
                    a ^ (p.val * (p.val - 1) / lam) *
                    (4 / theta) ^ (p.val * ((n : ℝ) - p.val) / (l * lam)) *
                    (2 : ℝ) ^ (-(j : ℝ) * ((n : ℝ) - p.val) * (p.val - l) /
                      (l * lam)))) := by
    intro a ha
    constructor
    · intro hlp
      obtain ⟨q0, hq0, j0, hj0, hq0a, htail⟩ :=
        PParabolic.Examples.Internal.Examples.soda_can_regular_part_i hn p hp hpn l theta hl hlp htheta
          Cstar hCstar a ha
      exact ⟨q0, hq0, j0, hj0, hq0a, htail⟩
    · intro hlp
      obtain ⟨j0, hj0, hdecay⟩ :=
        PParabolic.Examples.Internal.Examples.soda_can_irregular_decay hn p hp hpn l theta hl hlp htheta a ha
      exact ⟨j0, hj0, hdecay⟩
  have hrest : ∀ (T : PParabolic.IntrinsicData n p), T.theta = PParabolic.Examples.cuspDomain l theta →
      T.threshold = Cstar →
      ((p.val ≤ l → ∀ a : ℝ, (ha : 0 < a) →
          PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha)) ∧
        (l < p.val → ∀ a : ℝ, (ha : 0 < a) →
          Summable (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha)) ∧
        (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p (PParabolic.Examples.cuspDomain l theta)
          ⟨0, hfront⟩ ↔ p.val ≤ l)) := by
    intro T hT hTstar
    have hseries :
        (p.val ≤ l → ∀ a : ℝ, (ha : 0 < a) →
          PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha)) ∧
        (l < p.val → ∀ a : ℝ, (ha : 0 < a) →
          Summable (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha)) := by
      constructor
      · intro hlp a ha
        exact PParabolic.Examples.Internal.Examples.soda_can_regular_divergence hn p hp hpn l theta hl hlp htheta T hT a ha
      · intro hlp a ha
        exact PParabolic.Examples.Internal.Examples.soda_can_irregular_series_converges hn p hp hpn Cstar hCstar
          l theta hl hlp htheta T hT hTstar a ha
    have hregular :
        (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p (PParabolic.Examples.cuspDomain l theta) ⟨0, hfront⟩ ↔ p.val ≤ l) := by
      constructor
      · intro hregular
        by_contra hnot
        have hlp : l < p.val := lt_of_not_ge hnot
        exact PParabolic.Examples.Internal.Examples.soda_can_irregular_application hn p hp hpn l theta hl hlp htheta hregular
      · intro hlp
        exact PParabolic.Examples.Internal.Examples.soda_can_regular_application hn p hp hpn l theta hl hlp htheta
    refine ⟨hseries.1, hseries.2, hregular⟩
  exact ⟨hitems, hrest⟩

end Wiener.Examples
