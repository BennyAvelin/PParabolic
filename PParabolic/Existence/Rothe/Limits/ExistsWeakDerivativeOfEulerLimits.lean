-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Existence.Rothe.Variational.EulerEnergyLimits
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity
public import PParabolic.Existence.Rothe.Limits.ExistsWeakDerivativeOfEulerLimits.Proof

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

/-- Source (manuscript, `supp:lem:weak-derivative`). -/
theorem exists_weak_derivative_of_euler_limits
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {b T : ℝ} (hbt : b < T) (K : ℕ → ℕ) (hK : ∀ j, 0 < K j)
    (a : (j : ℕ) → Fin (K j + 1) → V)
    (z : Lp V p.q (timeMeasure b T))
    (hmesh : Tendsto (fun j => uniformStep b T (K j)) atTop (𝓝 0)) :
    let i := toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp
    let Ubar := fun j => uniformStepProfile hbt (hK j) (fun k => i (a j k.succ))
    let Vbar := fun j => uniformStepProfile hbt (hK j) (fun k => a j k.succ)
    let Vhat := fun j t => affineProfile hbt (hK j) (a j) (Time.toClosed t)
    let Uhat := fun j => affinePath hbt (hK j) (fun k => i (a j k))
    let dLp := fun j => affineDualDerivativeTimeLp hp hbt (hK j) (fun k => i (a j k))
    (∃ B : ℝ, ∀ j,
      eLpNorm (Vbar j) p.q (timeMeasure b T) ≤ ENNReal.ofReal B ∧
      eLpNorm (Vhat j) p.q (timeMeasure b T) ≤ ENNReal.ofReal B ∧
      eLpNorm (Ubar j) ∞ (timeMeasure b T) ≤ ENNReal.ofReal B ∧
      eLpNorm (HPath.interior (Uhat j)) ∞ (timeMeasure b T) ≤ ENNReal.ofReal B ∧
      ‖dLp j‖ ≤ B) →
    Tendsto (fun j => eLpNorm (fun t =>
      hToDual (hn := hn) (ho := ho) (hb := hb) hp (HPath.interior (Uhat j) t - Ubar j t))
        p.dual.q (timeMeasure b T)) atTop (𝓝 0) →
    (∀ L : StrongDual ℝ (Lp V p.q (timeMeasure b T)),
      Tendsto (fun j => L ((memLp_uniformStepProfile hbt (hK j)
        (fun k => a j k.succ) p.q).toLp (Vbar j))) atTop (𝓝 (L z))) →
    Tendsto (fun j => eLpNorm (fun t => Ubar j t - i (z t)) p.q
      (timeMeasure b T)) atTop (𝓝 0) →
    ∃ (σ : ℕ → ℕ) (d : Lp Vstar p.dual.q (timeMeasure b T)),
      StrictMono σ ∧
      (∀ L : StrongDual ℝ (Lp Vstar p.dual.q (timeMeasure b T)),
        Tendsto (fun j => L (dLp (σ j))) atTop (𝓝 (L d))) ∧
      ‖d‖ ≤ liminf (fun j => ‖dLp j‖) atTop ∧
      MemLp (fun t => hToDual (hn := hn) (ho := ho) (hb := hb) hp (i (z t)))
        p.dual.q (timeMeasure b T) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo b T →
        (∫ t : Time b T, deriv φ t.val •
          hToDual (hn := hn) (ho := ho) (hb := hb) hp (i (z t)) ∂timeMeasure b T) =
        -(∫ t : Time b T, φ t.val • d t ∂timeMeasure b T)) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierA.exists_weak_derivative_of_euler_limits (hn := hn) (p := p) (ho := ho) (hb := hb) (hp := hp) (hbt := hbt) (K := K) (hK := hK) (a := a) (z := z) (hmesh := hmesh)
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic.Existence.Rothe
-- FROZEN_ANCHOR_SUFFIX_END
