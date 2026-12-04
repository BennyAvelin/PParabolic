/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

-- MODULE: PParabolic.Examples.PowerDomain.RegularApplication
public import PParabolic.Perron.Perron
public import PParabolic.Examples.PowerDomain.PowerDomain
import PParabolic.Examples.PowerDomain.Divergence
import PParabolic.Examples.BallBand.RadialWeak
import PParabolic.Boundary.Necessity.IntrinsicWienerCriterion
import PParabolic.Capacity.IntrinsicCapacity
import PParabolic.Analysis.Series.SeriesDivergence
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.PotentialTheory Wiener.Sufficiency Wiener.Selection Wiener.Examples.BallBand MeasureTheory

/-- The intrinsic Wiener criterion applies to every supercritical power domain:
part (i) gives divergence at every height for the criterion's prescribed
intrinsic constants. The radial profile estimate supplies the ball-band bound.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.power_domain_regular_application
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hpn : p.val < n) (C beta : ℝ) (hC : 0 < C)
    (hbeta : 1 / p.val < beta) :
    PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p (PParabolic.Examples.powerDomain (n := n) C beta) ⟨0,
      (PParabolic.Examples.Internal.Examples.power_domain_bounded_open_boundary hn C beta hC
        (lt_trans (one_div_pos.mpr p.pos) hbeta)).2.2⟩ := by
  classical
  let Θ : Set (PParabolic.Space n × ℝ) := PParabolic.Examples.powerDomain (n := n) C beta
  have htopo := PParabolic.Examples.Internal.Examples.power_domain_bounded_open_boundary hn C beta hC
    (lt_trans (one_div_pos.mpr p.pos) hbeta)
  obtain ⟨L, Cstar, c₀, η, hL, hCstar, hLs, hc₀, hc₀le, hη, hη4,
      _hrec, hcriterion⟩ :=
    PParabolic.Boundary.Internal.Legacy.Necessity.intrinsic_wiener_criterion hn p (Or.inr hp)
  let T : PParabolic.IntrinsicData n p :=
    ⟨Θ, L, Cstar, htopo.1, htopo.2.1, htopo.2.2, hL, hCstar, hLs⟩
  have hdiv : ∀ (a : ℝ) (ha : 0 < a),
      PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha) := by
    intro a ha
    obtain ⟨eta, heta, heta1, hpart⟩ := PParabolic.Examples.Internal.Examples.power_domain_divergence_supercritical
      (fun {n} hn p hp hpn r sigma g hr hsigma hsigma1 hg y =>
        PParabolic.Examples.Internal.Examples.ball_band_radial_profile hn p hpn r sigma g hr hsigma hsigma1 hg y)
      hn p hp hpn Cstar hCstar
    obtain ⟨N, hN, htail⟩ := hpart C hC beta hbeta a ha
    exact (htail T rfl rfl).2
  have hcrit := hcriterion Θ htopo.1 htopo.2.1 htopo.2.2
  exact hcrit.1.mpr hdiv

end Wiener.Examples
