/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import PParabolic.Examples.SodaCan.PrimarySodaCanGeometry
import PParabolic.Examples.SodaCan.BallInComplement
import PParabolic.Examples.BallBand.FixedIncrement
public import PParabolic.Equation.Scaling.IntrinsicGeometry
public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
import Mathlib.MeasureTheory.Integral.IntegrableOn
import PParabolic.Examples.BallBand.Final
import Mathlib.Tactic
public import PParabolic.Examples.SodaCan.Irregular
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples

open Set MeasureTheory Wiener Wiener.Sufficiency
open scoped Topology

/-- Part (i) of the soda-can proposition, using unconditional ball-band
admissibility. -/
theorem _root_.PParabolic.Examples.Internal.Examples.soda_can_regular_part_i
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hpn : p.val < n) (l theta : ℝ) (hl : 0 < l) (hlp : p.val ≤ l)
    (htheta : 0 < theta) (Cstar : ℝ) (hCstar : 0 < Cstar)
    (a : ℝ) (ha : 0 < a) :
    ∃ q0 : ℝ, 0 < q0 ∧ ∃ j0 : ℕ, 1 ≤ j0 ∧
      q0 ≤ a ∧ ∀ (T : PParabolic.IntrinsicData n p), T.theta = PParabolic.Examples.cuspDomain l theta →
        T.threshold = Cstar → ∀ j : ℕ, j0 ≤ j →
          q0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j := by
  have hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val := by
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hfrac : 2 * (n : ℝ) / ((n : ℝ) + 1) < 2 := by
      apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2
      nlinarith
    exact hfrac.trans hp
  obtain ⟨q0, hq0, hqeta, heta, j0, hj0, hgeometry⟩ :=
    PParabolic.Examples.Internal.Examples.soda_can_regular_q0_geometry hn p hp hpn l theta a Cstar hlp htheta ha hCstar
  refine ⟨q0, hq0, j0, hj0, hqeta.trans heta, ?_⟩
  intro T hT hTstar j hj
  have hgeom := hgeometry j hj
  have hband := PParabolic.Examples.Internal.Examples.soda_can_regular_ball_in_complement hn p hp hpn l theta hl htheta
    T hT j (hj0.trans hj) q0 hq0 hgeom
  have hradius : (1 / 2 : ℝ) * PParabolic.intrinsicRadius p j q0 hq0 =
      PParabolic.intrinsicRadius p j q0 hq0 / 2 := by ring
  have hball :
      closure (PParabolic.Examples.euclideanBallAt (0 : PParabolic.Space n)
        ((1 / 2 : ℝ) * PParabolic.intrinsicRadius p j q0 hq0)) ⊆
      PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q0 hq0) := by
    rw [hradius]
    exact hband.2.2.2
  have hK :
      closure (PParabolic.Examples.euclideanBallAt (0 : PParabolic.Space n)
        ((1 / 2 : ℝ) * PParabolic.intrinsicRadius p j q0 hq0)) ×ˢ
          Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) ⊆
        PParabolic.intrinsicTestSet T j q0 hq0 := by
    rw [hradius]
    exact hband.2.2.1
  have hqetaT : q0 ≤
      PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 2) T.threshold hn p.one_lt hpn
        (by norm_num) (by norm_num) T.threshold_pos * a := by
    simpa [hTstar] using hqeta
  exact (PParabolic.Examples.Internal.Examples.BallBand.singular_ratio_admissible hn p hpc hpn (ne_of_gt hp)
    (1 / 2) (by norm_num) (by norm_num) T a ha j (hj0.trans hj) q0 hq0
    hqetaT (0 : PParabolic.Space n) hball hK).2.2.2

end Wiener.Examples
