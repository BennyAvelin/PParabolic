/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Scaling.IntrinsicGeometry
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
public import PParabolic.Supersolutions.Properties
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples


public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.Sufficiency Filter
open scoped Topology

private theorem power_radius_ratio_identity (p : PParabolic.Exponent) (C β q : ℝ) (j : ℕ)
    (hq : 0 < q) :
    C * (4 * PParabolic.intrinsicTime j) ^ β / PParabolic.intrinsicRadius p j q hq =
      C * 4 ^ β * q ^ (-(p.val - 2) / p.val) *
        PParabolic.intrinsicTime j ^ (β - 1 / p.val) := by
  have hs : 0 < PParabolic.intrinsicTime j := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).1
  have hqbase : 0 < q ^ (p.val - 2) := Real.rpow_pos_of_pos hq _
  have hr : PParabolic.intrinsicRadius p j q hq =
      q ^ ((p.val - 2) / p.val) * PParabolic.intrinsicTime j ^ (1 / p.val) := by
    rw [PParabolic.intrinsicRadius, Real.mul_rpow (le_of_lt hqbase) hs.le,
      ← Real.rpow_mul hq.le]
    congr 1
    ring
  rw [hr]
  calc
    C * (4 * PParabolic.intrinsicTime j) ^ β /
        (q ^ ((p.val - 2) / p.val) * PParabolic.intrinsicTime j ^ (1 / p.val)) =
        4 ^ β * C * (q ^ ((p.val - 2) / p.val))⁻¹ *
          (PParabolic.intrinsicTime j ^ β / PParabolic.intrinsicTime j ^ (1 / p.val)) := by
            rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hs.le]
            ring
    _ = C * 4 ^ β * q ^ (-(p.val - 2) / p.val) *
          PParabolic.intrinsicTime j ^ (β - 1 / p.val) := by
            rw [← Real.rpow_neg hq.le ((p.val - 2) / p.val),
              ← Real.rpow_sub hs]
            have hexp : -((p.val - 2) / p.val) = -(p.val - 2) / p.val := by ring
            rw [hexp]
            ring

/-- For fixed positive height coefficient and exponent above the intrinsic threshold,
the normalized power-domain radius ratio tends to zero.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.power_radius_ratio_vanishes {n : ℕ} (p : PParabolic.Exponent)
    (_hp : 2 < p.val) (_hpn : p.val < n) (C : ℝ) (_hC : 0 < C)
    (β : ℝ) (hβ : 1 / p.val < β) (q : ℝ) (hq : 0 < q) :
    (∀ j : ℕ, 1 ≤ j →
      C * (4 * PParabolic.intrinsicTime j) ^ β / PParabolic.intrinsicRadius p j q hq =
        C * 4 ^ β * q ^ (-(p.val - 2) / p.val) *
          PParabolic.intrinsicTime j ^ (β - 1 / p.val)) ∧
    Tendsto (fun j : ℕ => C * (4 * PParabolic.intrinsicTime j) ^ β /
      PParabolic.intrinsicRadius p j q hq) atTop (𝓝 0) := by
  constructor
  · intro j hj
    exact Wiener.Examples.power_radius_ratio_identity p C β q j hq
  · have htime : Tendsto PParabolic.intrinsicTime atTop (𝓝 (0 : ℝ)) := by
      change Tendsto (fun j : ℕ => ((2 : ℝ)⁻¹) ^ j) atTop (𝓝 0)
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hδ : 0 < β - 1 / p.val := by linarith
    have hpower : Tendsto (fun j : ℕ => PParabolic.intrinsicTime j ^ (β - 1 / p.val))
        atTop (𝓝 (0 : ℝ)) := by
      have hcomp := ((Real.continuous_rpow_const hδ.le).tendsto 0).comp htime
      have hcomp' : Tendsto (fun j : ℕ => PParabolic.intrinsicTime j ^ (β - 1 / p.val))
          atTop (𝓝 ((0 : ℝ) ^ (β - 1 / p.val))) := hcomp
      simpa only [Real.zero_rpow hδ.ne'] using hcomp' 
    let A : ℝ := C * 4 ^ β * q ^ (-(p.val - 2) / p.val)
    have hprod : Tendsto (fun j : ℕ => A * PParabolic.intrinsicTime j ^ (β - 1 / p.val))
        atTop (𝓝 (A * 0)) := tendsto_const_nhds.mul hpower
    have hratio : ∀ j : ℕ,
        C * (4 * PParabolic.intrinsicTime j) ^ β / PParabolic.intrinsicRadius p j q hq =
          A * PParabolic.intrinsicTime j ^ (β - 1 / p.val) := by
      intro j
      exact (Wiener.Examples.power_radius_ratio_identity p C β q j hq).trans (by rfl)
    simpa only [mul_zero] using
      hprod.congr' (Filter.Eventually.of_forall fun j => (hratio j).symm)

end Wiener.Examples
end
