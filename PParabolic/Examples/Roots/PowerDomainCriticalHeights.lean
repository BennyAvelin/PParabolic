/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Perron
public import PParabolic.Capacity.IntrinsicCapacity
import PParabolic.Examples.PowerDomain.PowerDomain
import PParabolic.Examples.PowerDomain.Divergence
import PParabolic.Examples.BallBand.RadialWeak
import PParabolic.Examples.Geometry.ClosedBall
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.PotentialTheory Wiener.Sufficiency Wiener.Selection

/-- The paper's power-domain example (Proposition
`prop:g-power-divergence`(iii) and its proof), with the constant conventions
and the (unnumbered) definition of `η_σ` following `lem:g-ball-band`.
For the critical power `β = 1/p`, `2<p<n`: at small heights the test sets vanish
eventually and the series converges; at large heights the terms are bounded below.
`η` (the source's `η_{1/8}`) depends only on `n, p, C_*`; every `L>4` is allowed.
-/
theorem _root_.PParabolic.Examples.Internal.Legacy.Examples.power_domain_critical_heights {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) :
    ∀ Cstar : ℝ, 0 < Cstar → ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      ∀ C : ℝ, 0 < C →
        let Θ : Set (PParabolic.Space n × ℝ) :=
          {z | PParabolic.spatialLength z.1 < C * (-z.2) ^ (1 / p.val) ∧ -1 < z.2 ∧ z.2 < 0}
        ∀ T : PParabolic.IntrinsicData n p, T.theta = Θ → T.threshold = Cstar →
          (∀ (a : ℝ) (ha : 0 < a), a < (2 * C ^ p.val) ^ (1 / (p.val - 2)) →
            (∃ j₀ : ℕ, ∀ j ≥ j₀,
              (∀ (q : ℝ) (hq : 0 < q), q ≤ a → PParabolic.intrinsicTestSet T j q hq = ∅) ∧
              PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j = 0) ∧
            ¬ PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha)) ∧
          ∀ qs : ℝ, 0 < qs → 4 * C * 4 ^ (1 / p.val) ≤ qs ^ ((p.val - 2) / p.val) →
            ∀ (a : ℝ) (ha : 0 < a), qs / η ≤ a →
              ∀ j : ℕ, 3 ≤ j → qs ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j := by
  classical
  intro Cstar hCstar
  obtain ⟨eta, heta, heta1, hlargeAll⟩ :=
    PParabolic.Examples.Internal.Examples.power_domain_critical_large_height
      (fun {n} hn p hp hpn r sigma g hr hsigma hsigma1 hg y =>
        PParabolic.Examples.Internal.Examples.ball_band_radial_profile hn p hpn r sigma g hr hsigma hsigma1 hg y)
      hn p hp hpn Cstar hCstar
  refine ⟨eta, heta, heta1, ?_⟩
  intro C hC
  dsimp only
  intro T hT hTstar
  have hTdom : T.theta = PParabolic.Examples.powerDomain (n := n) C (1 / p.val) := by
    simpa [PParabolic.Examples.powerDomain] using hT
  have htopo := PParabolic.Examples.Internal.Examples.power_domain_bounded_open_boundary hn C (1 / p.val) hC
    (one_div_pos.mpr p.pos)
  constructor
  · intro a ha hsmall
    obtain ⟨j₀, hj₀, hempty⟩ := PParabolic.Examples.Internal.Examples.power_domain_vanishing_critical
      hn p hp hpn C hC a ha hsmall
    have hconv := PParabolic.Examples.Internal.Examples.power_domain_vanishing_to_convergence hn p hp hpn
      (PParabolic.Examples.powerDomain (n := n) C (1 / p.val)) htopo.1 htopo.2.1 htopo.2.2
      T hTdom a ha j₀ (hempty T hTdom)
    refine ⟨⟨j₀, ?_⟩, hconv.2⟩
    intro j hj
    exact ⟨hempty T hTdom j hj, hconv.1 j hj⟩
  · intro qs hqs hlarge a ha hheight j hj
    exact (hlargeAll C hC T hTdom hTstar qs hqs hlarge a ha hheight j hj).2.2.2


end Wiener.Examples
