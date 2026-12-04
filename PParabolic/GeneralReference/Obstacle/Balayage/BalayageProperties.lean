-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Capacity.API.ParabolicCapacity
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Supersolutions.API.RieszMeasureAndTruncation
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.ObstacleDatum
public import PParabolic.GeneralReference.Balayage
public import PParabolic.GeneralReference.HasZeroReferenceValues

public import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties.Proof

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.GeneralReference

/-- Source properties are conclusions, never fields of a reference datum. -/
theorem balayage_properties {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (D : ReferenceDomain n) (b : ℝ)
    (ψ : ObstacleDatum D b) :
    ∃ u : Space n × ℝ → ℝ,
      (∀ z : continuation D b, (u z.val : EReal) = balayage p D b ψ z) ∧
      IsSuperparabolic p (continuation D b) (fun z => (u z : EReal)) ∧
      IsWeakSupersolution p (continuation D b) u ∧
      (∀ z ∈ continuation D b, 0 ≤ u z) ∧
      (∀ a : ℝ, (∀ z, ψ.function z ≤ a) → ∀ z ∈ continuation D b, u z ≤ a) ∧
      HasZeroReferenceValues p D b u ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ spaceTimeCylinder D.carrier b (b+ε), u z = 0) ∧
      IsPParabolic p (continuation D b \ tsupport ψ.function) u :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierC.balayage_properties (hp := hp) (hn := hn) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic.GeneralReference
-- FROZEN_ANCHOR_SUFFIX_END
