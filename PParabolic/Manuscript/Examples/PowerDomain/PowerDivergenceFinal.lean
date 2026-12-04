/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Examples.PowerDomain.PowerDomain
public import PParabolic.Examples.PowerDomain.GeometricBounds
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
public import PParabolic.Equation.Scaling.IntrinsicGeometry
public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.Analysis.Series.SeriesDivergence
import PParabolic.Examples.PowerDomain.Divergence
import PParabolic.Examples.BallBand.RadialWeak
public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.Sufficiency Wiener.Selection
open Set Filter MeasureTheory
open scoped Topology

/-- Unconditional supercritical power-domain divergence:
`power_domain_divergence_supercritical` with its radial-profile hypothesis
proved.
-/
theorem power_domain_divergence_supercritical_final
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) :
    ∀ Cstar : ℝ, 0 < Cstar →
      ∃ eta : ℝ, 0 < eta ∧ eta < 1 ∧
      ∀ C : ℝ, 0 < C →
      ∀ beta : ℝ, 1 / p.val < beta →
      ∀ a : ℝ, (ha : 0 < a) →
      ∃ N : ℕ, 3 ≤ N ∧
        ∀ T : PParabolic.IntrinsicData n p,
          T.theta = PParabolic.Examples.powerDomain (n := n) C beta → T.threshold = Cstar →
          (∀ j : ℕ, N ≤ j →
            eta * a ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j) ∧
          PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
            (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha) := by
  let hprofile := fun {m : ℕ} (hm : 2 ≤ m) (pp : PParabolic.Exponent)
      (_hpp : 1 < pp.val) (hpm : pp.val < m)
      (rr ss gg : ℝ) (hrr : 0 < rr) (hss : 0 < ss) (hss1 : ss < 1)
      (hgg : 0 < gg) (yy : PParabolic.Space m) =>
    PParabolic.Examples.Internal.Examples.ball_band_radial_profile hm pp hpm rr ss gg hrr hss hss1 hgg yy
  exact PParabolic.Examples.Internal.Examples.power_domain_divergence_supercritical hprofile hn p hp hpn

/-- Unconditional critical large-height estimate:
`power_domain_critical_large_height` with its radial-profile hypothesis proved.
-/
theorem power_domain_critical_large_height_final
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) :
    ∀ Cstar : ℝ, 0 < Cstar →
      ∃ eta : ℝ, 0 < eta ∧ eta < 1 ∧
      ∀ C : ℝ, 0 < C →
      ∀ T : PParabolic.IntrinsicData n p,
        T.theta = PParabolic.Examples.powerDomain (n := n) C (1 / p.val) → T.threshold = Cstar →
      ∀ qs : ℝ, (hqs : 0 < qs) →
        4 * C * 4 ^ (1 / p.val) ≤ qs ^ ((p.val - 2) / p.val) →
      ∀ a : ℝ, (ha : 0 < a) → qs / eta ≤ a →
      ∀ j : ℕ, 3 ≤ j →
        let r := PParabolic.intrinsicRadius p j qs hqs
        C * (4 * PParabolic.intrinsicTime j) ^ (1 / p.val) ≤ r / 4 ∧
        PParabolic.Examples.Internal.Examples.powerDomainOffsetBall hn r ×ˢ
          Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) ⊆
            PParabolic.intrinsicTestSet T j qs hqs ∧
        qs ∈ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inr hp) T a ha j ∧
        qs ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j := by
  let hprofile := fun {m : ℕ} (hm : 2 ≤ m) (pp : PParabolic.Exponent)
      (_hpp : 1 < pp.val) (hpm : pp.val < m)
      (rr ss gg : ℝ) (hrr : 0 < rr) (hss : 0 < ss) (hss1 : ss < 1)
      (hgg : 0 < gg) (yy : PParabolic.Space m) =>
    PParabolic.Examples.Internal.Examples.ball_band_radial_profile hm pp hpm rr ss gg hrr hss hss1 hgg yy
  exact PParabolic.Examples.Internal.Examples.power_domain_critical_large_height hprofile hn p hp hpn

end Wiener.Examples
