/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

-- MODULE: PParabolic.Examples.PowerDomain.IrregularApplication
public import PParabolic.Perron.Perron
public import PParabolic.Examples.PowerDomain.PowerDomain
import PParabolic.Examples.Roots.PowerDomainCriticalHeights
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
open Wiener Wiener.PotentialTheory Wiener.Sufficiency Wiener.Selection
open MeasureTheory Set

theorem _root_.PParabolic.Examples.Internal.Examples.power_domain_irregular_application
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hpn : p.val < n) (C beta : ℝ) (hC : 0 < C)
    (hbeta : 0 < beta) (hbeta_le : beta ≤ 1 / p.val) :
    ¬ PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p (PParabolic.Examples.powerDomain (n := n) C beta) ⟨0,
      (PParabolic.Examples.Internal.Examples.power_domain_bounded_open_boundary hn C beta hC hbeta).2.2⟩ := by
  classical
  let Θ : Set (PParabolic.Space n × ℝ) := PParabolic.Examples.powerDomain (n := n) C beta
  have htopo := PParabolic.Examples.Internal.Examples.power_domain_bounded_open_boundary hn C beta hC hbeta
  obtain ⟨L, Cstar, c₀, η, hL, hCstar, hLs, hc₀, hc₀le, hη, hη4,
      _hrec, hcriterion⟩ :=
    PParabolic.Boundary.Internal.Legacy.Necessity.intrinsic_wiener_criterion hn p (Or.inr hp)
  let T : PParabolic.IntrinsicData n p :=
    ⟨Θ, L, Cstar, htopo.1, htopo.2.1, htopo.2.2, hL, hCstar, hLs⟩
  have hTdom : T.theta = PParabolic.Examples.powerDomain (n := n) C beta := rfl
  have hcrit := hcriterion Θ htopo.1 htopo.2.1 htopo.2.2
  intro hregular
  have hdiv := hcrit.1.mp hregular
  rcases lt_or_eq_of_le hbeta_le with hsub | hcritical
  · obtain ⟨j₀, hj₀, hpart⟩ :=
      PParabolic.Examples.Internal.Examples.power_domain_part_ii hn p hp hpn C beta hC hbeta hsub 1 (by norm_num)
    have hresults := hpart T hTdom
    have hnotdiv := hresults.2.2
    exact hnotdiv (hdiv 1 (by norm_num))
  · subst beta
    have hbase : 0 < 2 * C ^ p.val := by positivity
    let H : ℝ := (2 * C ^ p.val) ^ (1 / (p.val - 2))
    have hH : 0 < H := Real.rpow_pos_of_pos hbase _
    let a : ℝ := H / 2
    have ha : 0 < a := by dsimp [a]; linarith
    have hsmall : a < H := by dsimp [a]; linarith
    obtain ⟨eta, heta, heta1, hcriticalAll⟩ :=
      PParabolic.Examples.Internal.Legacy.Examples.power_domain_critical_heights
        hn p hp hpn Cstar hCstar
    have hcritical := hcriticalAll C hC T (by rfl) rfl
    have hnotdiv := (hcritical.1 a ha hsmall).2
    exact hnotdiv (hdiv a ha)

end Wiener.Examples
