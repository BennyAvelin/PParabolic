/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Singular.Exponents
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.Regularity.Power.JointCutoff
public import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Singular
end Wiener.LocalEnergy.Moser.Singular


/-! The actual product-gradient formula and singular power bound. -/

@[expose] public section
noncomputable section

namespace Wiener.LocalEnergy.Moser.Singular

/-- Literal localized Sobolev function f=zeta*w^gamma. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.localizedPower {n : ℕ} (p m : ℝ) (w phi : PParabolic.Space n × ℝ → ℝ)
    (y : PParabolic.Space n × ℝ) : ℝ := phi y * w y ^ PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p m

/-- Literal physical weak product gradient. The cutoff gradient is its actual
spatial derivative, and g is the original solution's physical weak gradient. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.localizedGradient {n : ℕ} (p m : ℝ) (w : PParabolic.Space n × ℝ → ℝ)
    (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (phi : PParabolic.Space n × ℝ → ℝ)
    (y : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p m * w y ^ (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p m-1) * phi y) • g y +
    w y ^ PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p m • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y

/-- A physical norm bound with the exact principal power m-2. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.product_gradient_bound {n : ℕ} (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    {m w zeta : ℝ} (hm : 2 ≤ m) (hw : 1 ≤ w) (hzeta : 0 ≤ zeta)
    (g d : PParabolic.HilbertVec n) :
    ‖(PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m * w ^ (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m-1) * zeta) • g +
        w ^ PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m • d‖ ^ p.val ≤
      (2 : ℝ) ^ (p.val-1) *
        (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m ^ p.val * w ^ (m-2) * ‖g‖ ^ p.val * zeta ^ p.val +
          w ^ m * ‖d‖ ^ p.val) := by
  have hw0 : 0 ≤ w := zero_le_one.trans hw
  have hgamma := PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma_pos p.pos hm
  have hcoef : 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m * w ^ (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m-1) * zeta :=
    mul_nonneg (mul_nonneg hgamma.le (Real.rpow_nonneg hw0 _)) hzeta
  have hsum := NNReal.rpow_add_le_mul_rpow_add_rpow
    ‖(PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m * w ^ (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m-1) * zeta) • g‖₊
    ‖w ^ PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m • d‖₊ p.one_lt.le
  have hsum' :
      (‖(PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m * w ^ (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m-1) * zeta) • g‖ +
        ‖w ^ PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m • d‖) ^ p.val ≤ (2 : ℝ) ^ (p.val-1) *
        (‖(PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m * w ^ (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m-1) * zeta) • g‖ ^ p.val +
          ‖w ^ PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m • d‖ ^ p.val) := by exact_mod_cast hsum
  have hfirst : ‖(PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m * w ^ (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m-1) * zeta) • g‖ ^ p.val =
      PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m ^ p.val * w ^ (m-2) * ‖g‖ ^ p.val * zeta ^ p.val := by
    rw [norm_smul, Real.norm_of_nonneg hcoef,
      Real.mul_rpow hcoef (norm_nonneg _),
      Real.mul_rpow (mul_nonneg hgamma.le (Real.rpow_nonneg hw0 _)) hzeta,
      Real.mul_rpow hgamma.le (Real.rpow_nonneg hw0 _),
      ← Real.rpow_mul hw0, PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma_identity p.pos.ne']
    ring
  have hsecond : ‖w ^ PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m • d‖ ^ p.val ≤ w ^ m * ‖d‖ ^ p.val := by
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hw0 _),
      Real.mul_rpow (Real.rpow_nonneg hw0 _) (norm_nonneg _), ← Real.rpow_mul hw0]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
    apply Real.rpow_le_rpow_of_exponent_le hw
    dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma]
    rw [div_mul_cancel₀ _ p.pos.ne']
    linarith only [hp]
  calc
    _ ≤ (‖(PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m * w ^ (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m-1) * zeta) • g‖ +
        ‖w ^ PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m • d‖) ^ p.val :=
      Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) p.pos.le
    _ ≤ _ := hsum'.trans (mul_le_mul_of_nonneg_left (add_le_add (le_of_eq hfirst) hsecond)
      (Real.rpow_nonneg (by norm_num) _))

/-- The transformed time moment is bounded by the original energy moment. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.localized_time_power_le (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    {m w zeta : ℝ} (hm : 2 ≤ m) (hw : 1 ≤ w)
    (hzeta : 0 ≤ zeta) (hzeta1 : zeta ≤ 1) :
    |zeta * w ^ PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m| ^ (m / PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m) ≤ w ^ m * zeta ^ p.val := by
  have hw0 := zero_le_one.trans hw
  have hg := PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma_pos p.pos hm
  rw [abs_of_nonneg (mul_nonneg hzeta (Real.rpow_nonneg hw0 _)),
    Real.mul_rpow hzeta (Real.rpow_nonneg hw0 _), ← Real.rpow_mul hw0,
    mul_div_cancel₀ _ hg.ne']
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hw0 _)
  exact Real.rpow_le_rpow_of_exponent_ge' hzeta hzeta1 p.pos.le
    (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.sobolev_time_power_ge p.pos hp hm)

end Wiener.LocalEnergy.Moser.Singular
