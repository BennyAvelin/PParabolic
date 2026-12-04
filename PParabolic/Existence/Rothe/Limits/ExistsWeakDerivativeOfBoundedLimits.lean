-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Existence.Rothe.Variational.EulerEnergyLimits
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity
public import PParabolic.Existence.Rothe.Limits.ExistsWeakDerivativeOfBoundedLimits.Proof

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

namespace PParabolic.Existence.Rothe

/-- General supplied-family form; no uniform partition is assumed. -/
theorem exists_weak_derivative_of_bounded_limits
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {b T : ℝ} (hbt : b < T)
    (Vbar Vhat : ℕ → Lp V p.q (timeMeasure b T))
    (Uhat : ℕ → HPath D b T)
    (ds : ℕ → Lp Vstar p.dual.q (timeMeasure b T))
    (z : Lp V p.q (timeMeasure b T))
    (hvalues : ∀ j, ∀ᵐ t ∂timeMeasure b T,
      toValueLp hp (Vhat j t) = (Uhat j).interior t)
    (hfinite : ∀ j, HasDistributionalTimeDerivative hn p ho hb hp (Uhat j)
      (fun t => ds j t))
    (hbound : ∃ B : ℝ, ∀ j,
      ‖Vbar j‖ ≤ B ∧ ‖Vhat j‖ ≤ B ∧
      eLpNorm (fun t => toValueLp hp (Vbar j t)) ∞ (timeMeasure b T) ≤ ENNReal.ofReal B ∧
      eLpNorm (Uhat j).interior ∞ (timeMeasure b T) ≤ ENNReal.ofReal B ∧ ‖ds j‖ ≤ B)
    (hgap : Tendsto (fun j => eLpNorm (fun t =>
      hToDual (hn := hn) (ho := ho) (hb := hb) hp
        ((Uhat j).interior t - toValueLp hp (Vbar j t)))
          p.dual.q (timeMeasure b T)) atTop (𝓝 0))
    (hweak : ∀ L : StrongDual ℝ (Lp V p.q (timeMeasure b T)),
      Tendsto (fun j => L (Vbar j)) atTop (𝓝 (L z)))
    (hstrong : Tendsto (fun j => eLpNorm (fun t =>
      toValueLp hp (Vbar j t) - toValueLp hp (z t)) p.q (timeMeasure b T))
        atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (d : Lp Vstar p.dual.q (timeMeasure b T)),
      StrictMono σ ∧
      (∀ L : StrongDual ℝ (Lp Vstar p.dual.q (timeMeasure b T)),
        Tendsto (fun j => L (ds (σ j))) atTop (𝓝 (L d))) ∧
      ‖d‖ ≤ liminf (fun j => ‖ds j‖) atTop ∧
      MemLp (fun t => hToDual (hn := hn) (ho := ho) (hb := hb) hp (toValueLp hp (z t)))
        p.dual.q (timeMeasure b T) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo b T →
        (∫ t : Time b T, deriv φ t.val •
          hToDual (hn := hn) (ho := ho) (hb := hb) hp (toValueLp hp (z t))
            ∂timeMeasure b T) =
        -(∫ t : Time b T, φ t.val • d t ∂timeMeasure b T)) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierA.exists_weak_derivative_of_bounded_limits (hstrong := hstrong) (hweak := hweak) (hgap := hgap) (hbound := hbound) (hfinite := hfinite) (hvalues := hvalues) (hbt := hbt) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic.Existence.Rothe
-- FROZEN_ANCHOR_SUFFIX_END
