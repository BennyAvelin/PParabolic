/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.Comparison.TimeShiftSubparabolicComposition
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
namespace Wiener.Comparison
open Set Wiener

/-- A smooth nondecreasing time shift preserves subparabolicity. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.time_shift_subparabolic_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (v : PParabolic.Space n × ℝ → EReal) (hv : PParabolic.IsSubparabolic p U v)
    (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hmono : Monotone a) :
    PParabolic.IsSubparabolic p U (fun z => v z - (a z.2 : EReal)) :=
  (PParabolic.Dirichlet.Internal.Comparison.time_shift_subparabolic_parent_source hn p hp U hU v hv a ha hmono).1

end Wiener.Comparison
