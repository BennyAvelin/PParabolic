/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.Testing.NonlinearTests
public import PParabolic.Equation.Weak.Testing.FluxAverages
public import PParabolic.Equation.Weak.Testing.ScalarPrimitive
public import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
public import PParabolic.Analysis.EssentialLowerLimit
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Raw
end Wiener.LocalEnergy.Weak.Raw

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal ContDiff NNReal

/-! Raw-gradient local energy and weak supersolutions on open space-time sets (external proofs),
and the scalar truncation profiles used by the difference and lower truncation arguments. -/

namespace Wiener.LocalEnergy.Weak.Raw

/-- Local energy on an arbitrary open set, without temporal continuity. -/
@[expose] def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) : Prop :=
  AEStronglyMeasurable u (volume.restrict U) ∧
  AEStronglyMeasurable g (volume.restrict U) ∧
  ∀ (D : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
    ∀ a b : ℝ, a < b → closure D ×ˢ Icc a b ⊆ U → PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u g
/-- Literal supersolution sign on arbitrary open U. -/
@[expose] def _root_.PParabolic.IsWeakSupersolutionWith {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) : Prop :=
  PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u g ∧
  ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ y, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y) →
    0 ≤ ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g φ y ∂volume.restrict U
@[expose] def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation (e r : ℝ) : ℝ := max (-e) (min r e)
@[expose] def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive (e r : ℝ) : ℝ := ∫ s in (0:ℝ)..r, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e s
@[expose] def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest (k d r : ℝ) : ℝ := min 1 (max 0 ((k-r)/d))
@[expose] def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationPrimitive (k d r : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..r, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest k d s

end Wiener.LocalEnergy.Weak.Raw
