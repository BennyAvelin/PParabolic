/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import PParabolic.Examples.SodaCan.Divergence
public import PParabolic.Examples.SodaCan.Irregular
import PParabolic.Boundary.Necessity.IntrinsicWienerCriterion
public import PParabolic.Perron.Perron
import PParabolic.Equation.Scaling.IntrinsicGeometry
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples

open Set MeasureTheory Wiener Wiener.Sufficiency Wiener.Necessity Wiener.Selection
open Wiener.PotentialTheory
open scoped Topology

/-- The divergence half of the soda-can classification implies regularity by
the intrinsic Wiener criterion. -/
theorem _root_.PParabolic.Examples.Internal.Examples.soda_can_regular_application
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hpn : p.val < n) (l theta : ℝ) (hl : 0 < l) (hlp : p.val ≤ l)
    (htheta : 0 < theta) :
    PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p (PParabolic.Examples.cuspDomain l theta)
      ⟨0, (PParabolic.Examples.Internal.Examples.soda_can_domain_bounded_open_boundary hn p hp hpn l theta hl htheta).2.2.2.2.2⟩ := by
  have hdomain := PParabolic.Examples.Internal.Examples.soda_can_domain_bounded_open_boundary hn p hp hpn l theta hl htheta
  have hfront : (0 : PParabolic.Space n × ℝ) ∈ frontier (PParabolic.Examples.cuspDomain l theta) :=
    hdomain.2.2.2.2.2
  rcases PParabolic.Boundary.Internal.Legacy.Necessity.intrinsic_wiener_criterion hn p (Or.inr hp) with
    ⟨L, Cstar, c₀, η, hL, hC, hLs, hrest⟩
  rcases hrest with ⟨_hc, _hc1, _hη, _hη4, _hrec, hcriterion⟩
  let T : PParabolic.IntrinsicData n p :=
    ⟨PParabolic.Examples.cuspDomain l theta, L, Cstar, hdomain.1, hdomain.2.2.1,
      hfront, hL, hC, hLs⟩
  have hcrit := hcriterion (PParabolic.Examples.cuspDomain l theta) hdomain.1
    hdomain.2.2.1 hfront
  apply hcrit.1.mpr
  intro a ha
  exact PParabolic.Examples.Internal.Examples.soda_can_regular_divergence hn p hp hpn l theta hl
    hlp htheta T rfl a ha

end Wiener.Examples
