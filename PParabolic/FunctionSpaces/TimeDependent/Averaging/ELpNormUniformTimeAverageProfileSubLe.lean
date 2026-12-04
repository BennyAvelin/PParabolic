-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.TimeDependent.TimeAverageApproximation
public import PParabolic.Equation.Evolution.SpaceTimeDualOperators
public import PParabolic.FunctionSpaces.TimeDependent.Averaging.ELpNormUniformTimeAverageProfileSubLe.Proof

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
open PParabolic PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution
open PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace
open PParabolic.FunctionSpaces.Internal.Evolution
variable {n : ℕ} {D : Set (Space n)} (hn : 2 ≤ n)
  (p : Exponent) (ho : IsOpen D) (hb : Bornology.IsBounded D)
local notation "V" => DirichletSpace hn p ho hb
local notation "Vstar" => StrongDual ℝ V
local notation "H" => ValueLp D

namespace PParabolic.FunctionSpaces.Evolution

/-- Source (manuscript, `supp:lem:cell-testing`). -/
theorem eLpNorm_uniformTimeAverageProfile_sub_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (r : Exponent) {b T : ℝ} (hbt : b < T) {N : ℕ} (hN : 0 < N)
    (v vprime : Time b T → E)
    (hv : MemLp v r.q (timeMeasure b T))
    (hvprime : MemLp vprime r.q (timeMeasure b T))
    (hder : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo b T →
      (∫ t : Time b T, deriv φ t.val • v t ∂timeMeasure b T) =
        -(∫ t : Time b T, φ t.val • vprime t ∂timeMeasure b T)) :
    eLpNorm (fun t => uniformTimeAverageProfile hbt hN v t - v t) r.q
      (timeMeasure b T) ≤ ENNReal.ofReal (uniformStep b T N) *
        eLpNorm vprime r.q (timeMeasure b T) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierA.eLpNorm_uniformTimeAverageProfile_sub_le (hder := hder) (hvprime := hvprime) (hv := hv) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic.FunctionSpaces.Evolution
-- FROZEN_ANCHOR_SUFFIX_END
