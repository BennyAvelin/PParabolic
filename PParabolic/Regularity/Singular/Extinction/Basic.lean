/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Equation.Evolution.Equation
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.OrderConsumer
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Literal torsion formulas, singular amplitude and structural extinction constant. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution Wiener.Replacement
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower (p : PParabolic.Exponent) : ℝ := p.val / (p.val - 1)

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile {n : ℕ} (p : PParabolic.Exponent) (R₁ : ℝ) (x : PParabolic.Space n) : ℝ :=
  R₁ ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p - PParabolic.spatialLength x ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient {n : ℕ} (p : PParabolic.Exponent) (x : PParabolic.Space n) : PParabolic.HilbertVec n :=
  (-(PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p) * PParabolic.spatialLength x ^ (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p - 2)) • PParabolic.HilbertVec.ofVec x

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad (n : ℕ) (p : PParabolic.Exponent) : ℝ :=
  (n : ℝ) * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p ^ (p.val - 1)

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude (p : PParabolic.Exponent) (_hp : p.val < 2) (M k A : ℝ)
    (_hM : 0 < M) (_hk : 0 < k) (_hA : 0 ≤ A) (c t : ℝ) : ℝ :=
  (max (A ^ (2 - p.val) - (2 - p.val) * k * (t - c) / M) 0) ^
    (1 / (2 - p.val))

def _root_.PParabolic.Regularity.Internal.Legacy.LocalEnergy.Singular.singularExtinctionConstant (n : ℕ) (_hn : 2 ≤ n)
    (p : PParabolic.Exponent) (_hp : p.val < 2) : ℝ :=
  (7 : ℝ) ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p /
    (((7 : ℝ) ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p - (6 : ℝ) ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p) ^ (2 - p.val) *
      ((2 - p.val) * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p))

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_one (p : PParabolic.Exponent) : 1 < PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p := by
  rw [PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower, lt_div_iff₀ (sub_pos.mpr p.one_lt)]
  linarith

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad_pos {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) : 0 < PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p := by
  exact mul_pos (by exact_mod_cast (by omega : 0 < n))
    (Real.rpow_pos_of_pos (lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_one p)) _)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGap_pos (p : PParabolic.Exponent) {R : ℝ} (hR : 0 < R) :
    0 < (7 * R) ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p - (6 * R) ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p := by
  apply sub_pos.mpr
  exact Real.rpow_lt_rpow (by positivity) (by linarith)
    (lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_one p))

end Wiener.LocalEnergy.Singular
