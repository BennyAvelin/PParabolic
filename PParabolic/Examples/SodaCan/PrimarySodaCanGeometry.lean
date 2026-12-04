/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Examples.SodaCan.CriticalSodaCanWienerTest
public import PParabolic.Examples.SodaCan.SupercriticalGeometry
public import PParabolic.Examples.BallBand.SingularRatio
public import PParabolic.Equation.Scaling.IntrinsicGeometry
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples

open Wiener.Sufficiency

/-- Combining l=p and l>p gives one admissible scale and an eventual
complement-ball inequality for every l≥p. -/
theorem _root_.PParabolic.Examples.Internal.Examples.soda_can_regular_q0_geometry {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < n)
    (l theta a Cstar : ℝ) (hlp : p.val ≤ l) (htheta : 0 < theta)
    (ha : 0 < a) (hCstar : 0 < Cstar) :
    ∃ q0 : ℝ, ∃ hq0 : 0 < q0,
      q0 ≤ PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 2) Cstar hn p.one_lt hpn
        (by norm_num) (by norm_num) hCstar * a ∧
      PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 2) Cstar hn p.one_lt hpn
        (by norm_num) (by norm_num) hCstar * a ≤ a ∧
      ∃ j0 : ℕ, 1 ≤ j0 ∧
        ∀ j : ℕ, j0 ≤ j →
          theta * PParabolic.intrinsicRadius p j q0 hq0 ^ l ≤ PParabolic.intrinsicTime j := by
  rcases lt_or_eq_of_le hlp with hlt | heq
  · obtain ⟨q0, hq0, _hqeq, hqeta, heta, _hratio, _hlimit, j0, hj0, htail⟩ :=
      PParabolic.Examples.Internal.Examples.soda_can_regular_supercritical_geometry hn p hp hpn l theta a Cstar
        hlt htheta ha hCstar
    exact ⟨q0, hq0, hqeta, heta, j0, hj0, htail⟩
  · subst l
    obtain ⟨q0, hq0, _hqeq, hqeta, heta, hcritical⟩ :=
      PParabolic.Examples.Internal.Examples.soda_can_regular_critical_q0 hn p hp hpn theta a Cstar htheta ha hCstar
    refine ⟨q0, hq0, hqeta, heta, 1, by norm_num, ?_⟩
    intro j hj
    have h := hcritical j hj
    simpa using h.2

end Wiener.Examples
