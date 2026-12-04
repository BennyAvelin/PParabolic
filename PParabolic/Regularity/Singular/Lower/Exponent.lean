/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.ExponentGuards

public import PParabolic.Equation.Evolution.Equation
public import PParabolic.Analysis.Geometry.EuclideanBall
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular.Lower
end Wiener.LocalEnergy.Singular.Lower


/-! The singular source range supplies the existing L2 embedding threshold. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Singular.Lower

/-- The singular exponent range lies in the energy embedding range. -/
theorem _root_.PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) :
    PParabolic.IsEnergyExponent n p := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
  exact lt_trans (div_lt_div_of_pos_left (mul_pos (by norm_num) hn0)
    (by positivity) (by linarith only [])) hpLow

end Wiener.LocalEnergy.Singular.Lower
