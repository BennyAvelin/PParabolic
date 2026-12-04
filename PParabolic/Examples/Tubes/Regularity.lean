/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Examples.Tubes.Domains
public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.Euclidean
public import PParabolic.Examples.Geometry.ClosedBall
public import PParabolic.Perron.Perron
import PParabolic.Examples.Tubes.Divergence
import PParabolic.Boundary.Necessity.IntrinsicWienerCriterion
import PParabolic.Examples.PowerDomain.CriticalRadiusRegular
import PParabolic.Equation.Scaling.IntrinsicGeometry
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.Sufficiency Wiener.Selection Set
open Wiener.PotentialTheory
open Filter
open scoped Topology

/-- The small-tube divergence estimate implies regularity through the
intrinsic Wiener criterion, with its prescribed constants. -/
theorem _root_.PParabolic.Examples.Internal.Examples.small_tube_regular_application
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hpn : p.val < n) (ζ : ℝ → ℝ)
    (hζpos : ∀ t ∈ Ioo (-1 : ℝ) 0, 0 < ζ t)
    (hζc : ContinuousOn ζ (Ioo (-1) 0))
    (hζo : Tendsto (fun t => ζ t / (-t) ^ (1 / p.val)) (𝓝[<] 0) (𝓝 0))
    (hb : Bornology.IsBounded (PParabolic.Examples.Internal.Legacy.Examples.smallTubeDomain hn ζ)) :
    PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p (PParabolic.Examples.Internal.Legacy.Examples.smallTubeDomain hn ζ)
      ⟨0, (PParabolic.Examples.Internal.Examples.small_tube_bounded_open_boundary hn p ζ hζpos hζc hζo hb).2.2⟩ := by
  obtain ⟨hopen, hbounded, hzero⟩ :=
    PParabolic.Examples.Internal.Examples.small_tube_bounded_open_boundary hn p ζ hζpos hζc hζo hb
  obtain ⟨L, Cstar, c₀, η, hL, hC, hLs, _hc, _hc1, _hη, _hη4, _hrec, happly⟩ :=
    PParabolic.Boundary.Internal.Legacy.Necessity.intrinsic_wiener_criterion hn p (Or.inr hp)
  let T : PParabolic.IntrinsicData n p := ⟨PParabolic.Examples.Internal.Legacy.Examples.smallTubeDomain hn ζ, L, Cstar,
    hopen, hbounded, hzero, hL, hC, hLs⟩
  have hdiv := PParabolic.Examples.Internal.Examples.small_tube_divergence hn p hp hpn ζ
    hζpos hζc hζo hb T rfl
  have hregular := (happly (PParabolic.Examples.Internal.Legacy.Examples.smallTubeDomain hn ζ) hopen hbounded hzero).1
  exact hregular.mpr hdiv

/-- The logarithmic radius lies in the degenerate range of the small-tube
criterion, so its domain is regular at the origin. -/
theorem _root_.PParabolic.Examples.Internal.Examples.logarithmic_tube_degenerate_regular
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hpn : p.val < n) (γ : ℝ) (hγ : 0 < γ) :
    PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p (PParabolic.Examples.Internal.Legacy.Examples.logarithmicTubeDomain hn p γ hγ)
      ⟨0, (PParabolic.Examples.Internal.Examples.logarithmic_tube_bounded_open_boundary hn p γ hγ).2.2⟩ := by
  obtain ⟨hpos, hcont, _himageBounded, hlittle, _hradBound⟩ :=
    PParabolic.Examples.Internal.Examples.logarithmic_tube_radius_facts p γ hγ
  have hdomain := PParabolic.Examples.Internal.Examples.logarithmic_tube_bounded_open_boundary hn p γ hγ
  have hEq : PParabolic.Examples.Internal.Legacy.Examples.smallTubeDomain hn (PParabolic.Examples.logarithmicTubeRadius p γ) =
      PParabolic.Examples.Internal.Legacy.Examples.logarithmicTubeDomain hn p γ hγ := by
    ext z
    rcases z with ⟨x, t⟩
    rfl
  have hb : Bornology.IsBounded (PParabolic.Examples.Internal.Legacy.Examples.smallTubeDomain hn (PParabolic.Examples.logarithmicTubeRadius p γ)) := by
    rw [hEq]
    exact hdomain.2.1
  have hregular := PParabolic.Examples.Internal.Examples.small_tube_regular_application hn p hp hpn
    (PParabolic.Examples.logarithmicTubeRadius p γ) hpos hcont hlittle hb
  exact hregular

/-- The logarithmic radius is bounded by the critical singular radius, so the
critical-radius regularity claim applies in the singular exponent range. -/
theorem _root_.PParabolic.Examples.Internal.Examples.logarithmic_tube_singular_regular
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val < 2)
    (γ : ℝ) (hγ : 0 < γ) :
    PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p (PParabolic.Examples.Internal.Legacy.Examples.logarithmicTubeDomain hn p γ hγ)
      ⟨0, (PParabolic.Examples.Internal.Examples.logarithmic_tube_bounded_open_boundary hn p γ hγ).2.2⟩ := by
  have hdomain := PParabolic.Examples.Internal.Examples.logarithmic_tube_bounded_open_boundary hn p γ hγ
  have hradius := PParabolic.Examples.Internal.Examples.logarithmic_tube_radius_facts p γ hγ
  have hsections : ∀ t ∈ Ioo (-1 : ℝ) 0,
      {x : PParabolic.Space n | (x, t) ∈ PParabolic.Examples.Internal.Legacy.Examples.logarithmicTubeDomain hn p γ hγ} ⊆
        closure (PParabolic.Examples.euclideanBallAt (0 : PParabolic.Space n) ((-t) ^ (1 / p.val))) := by
    intro t ht x hx
    change PParabolic.spatialLength x < PParabolic.Examples.logarithmicTubeRadius p γ t ∧ -1 < t ∧ t < 0 at hx
    have hradpos : 0 < (-t) ^ (1 / p.val) :=
      Real.rpow_pos_of_pos (by linarith [ht.2]) _
    have hclosed := PParabolic.Examples.closure_euclideanBallAt_eq (0 : PParabolic.Space n) hradpos
    rw [hclosed]
    change PParabolic.spatialLength (x - (0 : PParabolic.Space n)) ≤ (-t) ^ (1 / p.val)
    have hle : PParabolic.spatialLength x ≤ (-t) ^ (1 / p.val) :=
      hx.1.le.trans (hradius.2.2.2.2 t ht)
    simpa using hle
  exact PParabolic.Examples.Internal.Examples.singular_power_critical_radius_regular hn p hpc hp2
    (PParabolic.Examples.Internal.Legacy.Examples.logarithmicTubeDomain hn p γ hγ) hdomain.1 hdomain.2.1 hdomain.2.2
    1 1 (by norm_num) (by norm_num) (by simpa using hsections)

end Wiener.Examples
