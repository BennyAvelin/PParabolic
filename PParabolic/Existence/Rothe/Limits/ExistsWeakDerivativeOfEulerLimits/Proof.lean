/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Existence.Rothe.Variational.EulerEnergyLimits
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity
public import PParabolic.Existence.Rothe.Limits.ExistsWeakDerivativeOfEulerLimits.EulerLimits
public import PParabolic.Existence.Rothe.Limits.ExistsWeakDerivativeOfBoundedLimits.Proof

/-! Proof module for `PParabolic.Existence.Rothe.exists_weak_derivative_of_euler_limits`. -/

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

namespace PParabolic.Internal.TierA

/-- Convert the given Euler arrays to the
bounded affine-family interface and apply the bounded-limits derivative provider, preserving its
selected subsequence, derivative, liminf bound, and distributional identity. -/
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
        -(∫ t : Time b T, φ t.val • d t ∂timeMeasure b T)) := by
  intro i Ubar Vbar Vhat Uhat dLp hbound hgap hweak hstrong
  have _hmesh := hmesh
  let vbarLp : ℕ → Lp V p.q (timeMeasure b T) := fun j =>
    (memLp_uniformStepProfile hbt (hK j) (fun k => a j k.succ) p.q).toLp
      (uniformStepProfile hbt (hK j) (fun k => a j k.succ))
  let vhatLp : ℕ → Lp V p.q (timeMeasure b T) := fun j =>
    (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hbt (hK j)
      (a j) p.q).toLp
      (fun t => affineProfile hbt (hK j) (a j) (Time.toClosed t))
  obtain ⟨B, hB⟩ := hbound
  have hprofile (j : ℕ) :
      (fun t => Ubar j t) =ᵐ[timeMeasure b T]
        (fun t => toValueLp hp
          (uniformStepProfile hbt (hK j) (fun k => a j k.succ) t)) := by
    filter_upwards [] with t
    simp only [Ubar, i, uniformStepProfile_apply,
      PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_apply]
  have hboundConversion :
      ∃ B : ℝ, ∀ j,
        eLpNorm
          (uniformStepProfile hbt (hK j) (fun k => a j k.succ))
          p.q (timeMeasure b T) ≤ ENNReal.ofReal B ∧
        eLpNorm
          (fun t : Time b T => affineProfile hbt (hK j) (a j) (Time.toClosed t))
          p.q (timeMeasure b T) ≤ ENNReal.ofReal B ∧
        eLpNorm
          (fun t => toValueLp hp
            (uniformStepProfile hbt (hK j) (fun k => a j k.succ) t))
          ∞ (timeMeasure b T) ≤ ENNReal.ofReal B ∧
        eLpNorm
          (HPath.interior
            (affinePath hbt (hK j) (fun k => i (a j k))))
          ∞ (timeMeasure b T) ≤ ENNReal.ofReal B ∧
        ‖affineDualDerivativeTimeLp (hn := hn) (p := p) (ho := ho) (hb := hb)
          hp hbt (hK j) (fun k => i (a j k))‖ ≤ B := by
    refine ⟨B, fun j => ?_⟩
    refine ⟨(hB j).1, (hB j).2.1, ?_, (hB j).2.2.2.1, (hB j).2.2.2.2⟩
    calc
      eLpNorm
          (fun t => toValueLp hp
            (uniformStepProfile hbt (hK j) (fun k => a j k.succ) t))
          ∞ (timeMeasure b T) = eLpNorm (Ubar j) ∞ (timeMeasure b T) := by
        exact eLpNorm_congr_ae (hprofile j).symm
      _ ≤ ENNReal.ofReal B := (hB j).2.2.1
  have hconverted :=
    PParabolic.Internal.TierA.ExistsWeakDerivativeOfEulerLimits.exists_derivative_data_of_euler_estimates
      (hn := hn) (p := p) (ho := ho) (hb := hb) hp hbt K hK a hboundConversion
  obtain ⟨hstep, hvalues, hfinite, hconvertedBound⟩ := hconverted
  have hgapEquality (j : ℕ) :
      eLpNorm (fun t =>
        hToDual (hn := hn) (ho := ho) (hb := hb) hp
          (HPath.interior (Uhat j) t - toValueLp hp (vbarLp j t)))
        p.dual.q (timeMeasure b T) =
      eLpNorm (fun t =>
        hToDual (hn := hn) (ho := ho) (hb := hb) hp
          (HPath.interior (Uhat j) t - Ubar j t))
        p.dual.q (timeMeasure b T) := by
    apply eLpNorm_congr_ae
    filter_upwards [hstep j] with t ht
    rw [ht]
    simp only [Ubar, i, uniformStepProfile_apply,
      PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_apply]
  have hstrongEquality (j : ℕ) :
      eLpNorm (fun t => toValueLp hp (vbarLp j t) - toValueLp hp (z t))
        p.q (timeMeasure b T) =
      eLpNorm (fun t => Ubar j t - i (z t)) p.q (timeMeasure b T) := by
    apply eLpNorm_congr_ae
    filter_upwards [hstep j] with t ht
    rw [ht]
    simp only [Ubar, i, uniformStepProfile_apply,
      PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_apply]
  have hstrong' : Tendsto (fun j => eLpNorm (fun t =>
      toValueLp hp (vbarLp j t) - toValueLp hp (z t))
      p.q (timeMeasure b T)) atTop (𝓝 0) := by
    have heq :
        (fun j => eLpNorm (fun t => toValueLp hp (vbarLp j t) - toValueLp hp (z t))
          p.q (timeMeasure b T)) =ᶠ[atTop]
        (fun j => eLpNorm (fun t => Ubar j t - i (z t)) p.q (timeMeasure b T)) :=
      Filter.Eventually.of_forall hstrongEquality
    exact Filter.Tendsto.congr' heq.symm hstrong
  have hgap' : Tendsto (fun j => eLpNorm (fun t =>
      hToDual (hn := hn) (ho := ho) (hb := hb) hp
        (HPath.interior (Uhat j) t - toValueLp hp (vbarLp j t)))
      p.dual.q (timeMeasure b T)) atTop (𝓝 0) := by
    have heq :
        (fun j => eLpNorm (fun t =>
          hToDual (hn := hn) (ho := ho) (hb := hb) hp
            (HPath.interior (Uhat j) t - toValueLp hp (vbarLp j t)))
          p.dual.q (timeMeasure b T)) =ᶠ[atTop]
        (fun j => eLpNorm (fun t =>
          hToDual (hn := hn) (ho := ho) (hb := hb) hp
            (HPath.interior (Uhat j) t - Ubar j t))
          p.dual.q (timeMeasure b T)) :=
      Filter.Eventually.of_forall hgapEquality
    exact Filter.Tendsto.congr' heq.symm hgap
  exact PParabolic.Internal.TierA.exists_weak_derivative_of_bounded_limits
    (hn := hn) (p := p) (ho := ho) (hb := hb) hp hbt
    vbarLp vhatLp Uhat dLp z hvalues hfinite hconvertedBound hgap' hweak hstrong'

end PParabolic.Internal.TierA

end
