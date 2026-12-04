/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.DifferenceTruncation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal ContDiff
namespace Wiener.LocalEnergy.Weak
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.source_signed_truncation_calculus (e : ℝ) (he : 0 < e) :
    (∀ r, 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e r ∧ PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e r ≤ e*|r|) ∧
    (∀ r, r ≠ -e → r ≠ e →
      HasDerivAt (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e) (if |r| < e then 1 else 0) r) := by
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.signed_truncation_calculus e he
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.source_difference_signed_truncation_gradient {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (ui uj : PParabolic.Space n × ℝ → ℝ) (gi gj : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hi : PParabolic.IsWeakSupersolutionWith p U ui gi) (hj : PParabolic.IsWeakSupersolutionWith p U uj gj)
    (M : ℝ) (hbound : ∀ᵐ y ∂volume.restrict U,
      0 ≤ ui y ∧ ui y ≤ M ∧ 0 ≤ uj y ∧ uj y ≤ M)
    (Q : Set (PParabolic.Space n × ℝ)) (hQ : IsCompact (closure Q)) (hQU : closure Q ⊆ U)
    (e : ℝ) (he : 0 < e) :
    (∃ zeta : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ ∞ zeta ∧
      HasCompactSupport zeta ∧ tsupport zeta ⊆ U ∧
      (∀ y, 0 ≤ zeta y) ∧ ∀ y ∈ Q, zeta y = 1) ∧
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e (ui y-uj y))
      (fun y => if |ui y-uj y| < e then gi y-gj y else 0) := by
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.difference_signed_truncation_gradient p U hU ui uj gi gj hi hj M hbound Q hQ hQU e he
end Wiener.LocalEnergy.Weak
