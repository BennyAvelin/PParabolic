/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Singular.Necessity.InteriorMassSmoothing
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set
namespace Wiener.Necessity

/-- The actual double-ball inverse volume is bounded by the source radius
power with a dimensional constant, independent of center and radius. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.inverse_double_ball_volume_le (n : ℕ) (x : PParabolic.Space n) (r : ℝ) (hr : 0 < r) :
    (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x (2*r))).toReal⁻¹ ≤
      (volume (PParabolic.euclideanBall (n := n) 1)).toReal⁻¹*r^(-(n:ℝ)) := by
  let V := (volume (PParabolic.euclideanBall (n := n) 1)).toReal
  have hV : 0 < V := by
    simpa only [V,PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
      PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_pos (0 : PParabolic.Space n) (by norm_num : (0:ℝ)<1)
  have he : V⁻¹*r^(-(n:ℝ)) = (r^n*V)⁻¹ := by
    rw [Real.rpow_neg hr.le,Real.rpow_natCast]
    simp only [mul_inv_rev]
  change _ ≤ V⁻¹*r^(-(n:ℝ))
  rw [he,PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_toReal x (by linarith : 0 < 2*r)]
  apply (inv_le_inv₀ (mul_pos (pow_pos (by linarith : 0 < 2*r) n) hV)
    (mul_pos (pow_pos hr n) hV)).mpr
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le (by linarith) n) hV.le
end Wiener.Necessity
