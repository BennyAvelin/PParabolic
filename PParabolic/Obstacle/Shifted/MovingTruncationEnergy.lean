/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.PositivePartEnergy
public import PParabolic.FunctionSpaces.Sobolev.Energy.Space
public import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.CanonicalDual
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.FunctionSpaces.TimeDependent.TimeDifferenceQuotients
public import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.Banach
public import PParabolic.FunctionSpaces.TimeDependent.PositivePartTimeChain
public import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
public import PParabolic.Obstacle.Shifted.MovingTruncationSpatial
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import PParabolic.FunctionSpaces.GelfandTriple.Source.LionsMagenesEnergyPath
import PParabolic.FunctionSpaces.GelfandTriple.Source.PositivePartEnergyChainRule
import PParabolic.Obstacle.Shifted.SourceGraphLattice
import PParabolic.FunctionSpaces.TimeDependent.TimeBoundaryIdentity
import PParabolic.FunctionSpaces.TimeDependent.BochnerPrimitive
import PParabolic.Equation.Evolution.PositiveDifferenceTestDensity
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

import PParabolic.Obstacle.Shifted.MovingTruncationScalarIncrements
import PParabolic.Obstacle.Shifted.MovingBoundaryPrimitive
import PParabolic.Obstacle.Shifted.MovingTruncationEnergyIdentity
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
public import PParabolic.Equation.Evolution.Equation
import PParabolic.Existence.Rothe.Variational.AffineDerivativeCompactness
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! The source moving-boundary positive-part energy chain. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology ContDiff
namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106gGraphNormedSpace3 {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106gCLMNormedSpace3 (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := E) (F := F) (𝕜' := ℝ)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106gCLMModule3 (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Module ℝ (E →L[ℝ] F) := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106gCLMNormedSpace3 E F |>.toModule

private def rn106AbstractPositivePathQuotient
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Set (PParabolic.Space n)} {T : ℝ} (J : V →L[ℝ] PParabolic.FunctionSpaces.ValueLp D)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T) {δ h : ℝ} (hδ : 0 < δ)
    (hh : 0 < h) (hsmall : h < δ)
    (t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ)) : StrongDual ℝ V :=
  h⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual J
    (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) -
      U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)))

private theorem rn106_all_positive_step_test_limits
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {D : Set (PParabolic.Space n)} {T : ℝ} (hT : 0 < T)
    (j : V →L[ℝ] PParabolic.FunctionSpaces.ValueLp D) (U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    {p : PParabolic.Exponent} {f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ V}
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U t) -
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U s) =
          ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    {w : PParabolic.FunctionSpaces.Evolution.Time 0 T → V}
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioo 0 T)
    {δ : ℝ} (hδ : 0 < δ) (hsδ : tsupport φ ⊆ Ioo (0+δ) (T-δ)) :
    Tendsto (fun r : ℝ => if hr : 0 < r then if hsmall : r < δ then
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
        PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hT hδ hr hsmall f t -
          PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ f t) p.dual.q
          (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) else 0 else 0)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
    Tendsto (fun r : ℝ => if hr : 0 < r then if hsmall : r < δ then
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
        PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hr hsmall w t -
          PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) p.q
          (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) else 0 else 0)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
    Tendsto (fun r : ℝ => if hr : 0 < r then if hsmall : r < δ then
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
        ((r⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
          (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hr hsmall t) -
            U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))))
          (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t))
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ) else 0 else 0)
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, φ t.val * f t (w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) ∧
    Tendsto (fun r : ℝ => if hr : 0 < r then if hsmall : r < δ then
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
        ((r⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
          (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hr hsmall t) -
            U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))))
          (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hr hsmall w t))
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ) else 0 else 0)
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, φ t.val * f t (w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) ∧
    Tendsto (fun r : ℝ => if hr : 0 < r then if hsmall : r < δ then
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
        ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
            (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hr hsmall t)) 0 -
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy
            (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / r)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ) else 0 else 0)
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (-(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0 *
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))) := by
  let step : ℝ → ℝ := fun r => if hr : 0 < r then
    if hs : r < δ/2 then r else δ/4 else δ/4
  have hstepPos (r : ℝ) : 0 < step r := by
    by_cases hr : 0 < r
    · by_cases hs : r < δ/2
      · simp [step, hr, hs]
      · have hδ4 : 0 < δ/4 := by linarith
        simpa [step, hr, hs] using hδ4
    · have hδ4 : 0 < δ/4 := by linarith
      simpa [step, hr] using hδ4
  have hstepSmall (r : ℝ) : step r < δ := by
    by_cases hr : 0 < r
    · by_cases hs : r < δ/2
      · simp [step, hr, hs]; linarith
      · simp [step, hr, hs]; linarith
    · simp [step, hr]; linarith
  have hlt : ∀ᶠ r : ℝ in nhdsWithin 0 (Ioi 0), r < δ/2 :=
    (eventually_lt_nhds (by linarith : (0 : ℝ) < δ/2)).filter_mono
      nhdsWithin_le_nhds
  have hstepEq : step =ᶠ[nhdsWithin 0 (Ioi 0)] fun r => r := by
    filter_upwards [self_mem_nhdsWithin, hlt] with r hr hs
    change 0 < r at hr
    simp [step, hr, hs]
  have hid : Tendsto (fun r : ℝ => r) (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hstepTendsto : Tendsto step (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
    hid.congr' hstepEq.symm
  have hstepSmallHalf (r : ℝ) (hr : 0 < r) (hsr : r < δ/2) :
      step r = r := by simp [step, hr, hsr]
  have hconvF := PParabolic.FunctionSpaces.Internal.Evolution.tendsto_eLpNorm_primitiveDifferenceQuotient_sub
    p.dual hT hδ hf hstepPos hstepSmall hstepTendsto
  have hconvW := PParabolic.FunctionSpaces.Internal.Evolution.tendsto_eLpNorm_shiftedInnerTimeProfile_sub
    p hδ hw hstepPos hstepSmall hstepTendsto
  have houter := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_abstractPathQuotient_pairing_limits hT j U hf hinc hw
    hδ hstepPos hstepSmall hstepTendsto hφ.continuous
  have hmiddle := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_scalar_middle_limit U hφ hc hs hδ hsδ
    hstepPos hstepSmall hstepTendsto
  have hpos : ∀ᶠ r : ℝ in nhdsWithin 0 (Ioi 0), 0 < r := self_mem_nhdsWithin
  have hsmallEvent : ∀ᶠ r : ℝ in nhdsWithin 0 (Ioi 0), r < δ := by
    filter_upwards [hlt] with r hr
    linarith
  have htarget :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ f t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, φ t.val * f t (w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
    let g : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ := fun t => f t (w t)
    have hsSupport : support φ ⊆ Ioo (0+δ) (T-δ) := by
      intro x hx
      exact hsδ (subset_tsupport φ hx)
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ),
          φ t.val * PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ g t
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun t => by rfl
      _ = _ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_integral_innerProfile hδ g hsSupport
  have hFextEq :
      (fun r : ℝ => if hr : 0 < r then if hsmall : r < δ then
        eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
          PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hT hδ hr hsmall f t -
            PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ f t) p.dual.q
            (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) else 0 else 0) =ᶠ[
        nhdsWithin 0 (Ioi 0)] (fun r => eLpNorm
          (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
            PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hT hδ (hstepPos r)
              (hstepSmall r) f t - PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ f t)
          p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ))) := by
    filter_upwards [hpos, hlt] with r hr hs
    have hsδr : r < δ := by linarith
    have heq := hstepSmallHalf r hr hs
    simp [hr, hsδr, heq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hconvF.congr' hFextEq.symm
  · have hWextEq :
      (fun r : ℝ => if hr : 0 < r then if hsmall : r < δ then
        eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
          PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hr hsmall w t -
            PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) p.q
            (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) else 0 else 0) =ᶠ[
        nhdsWithin 0 (Ioi 0)] (fun r => eLpNorm
          (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
            PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ (hstepPos r)
              (hstepSmall r) w t - PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
          p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ))) := by
      filter_upwards [hpos, hlt] with r hr hs
      have hsδr : r < δ := by linarith
      have heq := hstepSmallHalf r hr hs
      simp [hr, hsδr, heq]
    exact hconvW.congr' hWextEq.symm
  · have hleftEq :
      (fun r : ℝ => if hr : 0 < r then if hsmall : r < δ then
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
          ((r⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
            (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hr hsmall t) -
              U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))))
            (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t))
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ) else 0 else 0) =ᶠ[
        nhdsWithin 0 (Ioi 0)] (fun r => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ),
          φ t.val * rn106AbstractPositivePathQuotient j U hδ
            (hstepPos r) (hstepSmall r) t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) := by
      filter_upwards [hpos, hlt] with r hr hs
      have hsδr : r < δ := by linarith
      have heq := hstepSmallHalf r hr hs
      simp [rn106AbstractPositivePathQuotient, hr, hsδr, heq]
    have hleft' := houter.1.congr' hleftEq.symm
    convert hleft' using 1
    exact congrArg (fun x : ℝ => 𝓝 x) htarget.symm
  · have hrightEq :
      (fun r : ℝ => if hr : 0 < r then if hsmall : r < δ then
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
          ((r⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
            (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hr hsmall t) -
              U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))))
            (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hr hsmall w t))
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ) else 0 else 0) =ᶠ[
        nhdsWithin 0 (Ioi 0)] (fun r => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ),
          φ t.val * rn106AbstractPositivePathQuotient j U hδ
            (hstepPos r) (hstepSmall r) t
            (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ (hstepPos r) (hstepSmall r) w t)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) := by
      filter_upwards [hpos, hlt] with r hr hs
      have hsδr : r < δ := by linarith
      have heq := hstepSmallHalf r hr hs
      simp [rn106AbstractPositivePathQuotient, hr, hsδr, heq]
    have hright' := houter.2.1.congr' hrightEq.symm
    convert hright' using 1
    exact congrArg (fun x : ℝ => 𝓝 x) htarget.symm
  · have hmiddleEq :
      (fun r : ℝ => if hr : 0 < r then if hsmall : r < δ then
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
          ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
              (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hr hsmall t)) 0 -
            PParabolic.Analysis.Internal.Analysis.positivePartEnergy
              (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / r)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ) else 0 else 0) =ᶠ[
        nhdsWithin 0 (Ioi 0)] (fun r => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
          ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
              (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hstepPos r) (hstepSmall r) t)) 0 -
            PParabolic.Analysis.Internal.Analysis.positivePartEnergy
              (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / step r)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) := by
      filter_upwards [hpos, hlt] with r hr hs
      have hsδr : r < δ := by linarith
      have heq := hstepSmallHalf r hr hs
      simp [hr, hsδr, heq]
    have hmiddle' := hmiddle.congr' hmiddleEq.symm
    have hcomm : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        deriv φ t.val * PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0 *
            deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by ring
    convert hmiddle' using 1
    exact congrArg (fun x : ℝ => 𝓝 (-x)) hcomm.symm

private def rn106_hpath_boundary_shift {n : ℕ} {D : Set (PParabolic.Space n)} {T : ℝ}
    (C : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ)) (one : PParabolic.FunctionSpaces.ValueLp D)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T) : PParabolic.FunctionSpaces.Evolution.HPath D 0 T := by
  have hCOne : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T => C t • one) :=
    (ContinuousLinearMap.toSpanSingleton ℝ one).continuous.comp C.continuous
  have hcont : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T => -C t • one - U t) := by
    convert hCOne.neg.sub U.continuous using 1
    funext t
    simp [neg_smul]
  exact ⟨fun t => -C t • one - U t, hcont⟩

private theorem rn106_hpath_boundary_shift_apply {n : ℕ} {D : Set (PParabolic.Space n)} {T : ℝ}
    (C : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ)) (one : PParabolic.FunctionSpaces.ValueLp D)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T) :
    rn106_hpath_boundary_shift C one U t = -C t • one - U t := by
  rfl

private def sourceMovingFluxDifferenceQuotientErrorNorm
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : ℝ} {p : PParabolic.Exponent} (hT : 0 < T) {δ : ℝ} (hδ : 0 < δ)
    (f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ V) :
    {r : ℝ // 0 < r ∧ r < δ} → ℝ≥0∞ :=
  fun r => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
      PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hT hδ r.property.1 r.property.2 f t -
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ f t)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ))

private def sourceMovingShiftedProfileErrorNorm
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : ℝ} {p : PParabolic.Exponent} {δ : ℝ} (hδ : 0 < δ)
    (w : PParabolic.FunctionSpaces.Evolution.Time 0 T → V) :
    {r : ℝ // 0 < r ∧ r < δ} → ℝ≥0∞ :=
  fun r => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
      PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ r.property.1 r.property.2 w t -
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ))

private def sourceMovingInnerPairingTestCurve
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Set (PParabolic.Space n)} {T : ℝ}
    (j : V →L[ℝ] PParabolic.FunctionSpaces.ValueLp D) {δ : ℝ} (hδ : 0 < δ)
    (Y : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T → PParabolic.FunctionSpaces.ValueLp D)
    (w : PParabolic.FunctionSpaces.Evolution.Time 0 T → V) (φ : ℝ → ℝ) :
    {r : ℝ // 0 < r ∧ r < δ} → ℝ :=
  fun r => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
      ((r.val⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
        (Y (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ r.property.1 r.property.2 t) -
          Y (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))))
        (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t))
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)

private def sourceMovingShiftedPairingTestCurve
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Set (PParabolic.Space n)} {T : ℝ}
    (j : V →L[ℝ] PParabolic.FunctionSpaces.ValueLp D) {δ : ℝ} (hδ : 0 < δ)
    (Y : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T → PParabolic.FunctionSpaces.ValueLp D)
    (w : PParabolic.FunctionSpaces.Evolution.Time 0 T → V) (φ : ℝ → ℝ) :
    {r : ℝ // 0 < r ∧ r < δ} → ℝ :=
  fun r => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
      ((r.val⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
        (Y (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ r.property.1 r.property.2 t) -
          Y (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))))
        (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ r.property.1 r.property.2 w t))
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)

private def sourceMovingEnergyQuotientTestCurve
    {n : ℕ} {D : Set (PParabolic.Space n)} {T : ℝ} {δ : ℝ} (hδ : 0 < δ)
    (Y : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T → PParabolic.FunctionSpaces.ValueLp D) (φ : ℝ → ℝ) :
    {r : ℝ // 0 < r ∧ r < δ} → ℝ :=
  fun r => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
      ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (Y (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ r.property.1 r.property.2 t)) 0 -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (Y (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / r.val)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)

private theorem rn106_source_moving_test_limit_exports
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {D : Set (PParabolic.Space n)} {T : ℝ} (hT : 0 < T)
    (p : PParabolic.Exponent) (j : V →L[ℝ] PParabolic.FunctionSpaces.ValueLp D)
    (Y : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    (f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ V)
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (Y t) -
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (Y s) =
          ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    (w : PParabolic.FunctionSpaces.Evolution.Time 0 T → V)
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    ∀ (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      ∃ δ : ℝ, ∃ hδ : 0 < δ, tsupport φ ⊆ Ioo (0+δ) (T-δ) ∧
        Tendsto (sourceMovingFluxDifferenceQuotientErrorNorm (p := p) hT hδ f)
          (Filter.comap (fun r : {r : ℝ // 0 < r ∧ r < δ} => (r : ℝ))
            (nhdsWithin 0 (Ioi 0))) (𝓝 0) ∧
        Tendsto (sourceMovingShiftedProfileErrorNorm (T := T) (p := p) hδ w)
          (Filter.comap (fun r : {r : ℝ // 0 < r ∧ r < δ} => (r : ℝ))
            (nhdsWithin 0 (Ioi 0))) (𝓝 0) ∧
        Tendsto (sourceMovingInnerPairingTestCurve j hδ
          (fun t => Y t) w φ)
          (Filter.comap (fun r : {r : ℝ // 0 < r ∧ r < δ} => (r : ℝ))
            (nhdsWithin 0 (Ioi 0)))
          (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, φ t.val * f t (w t)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) ∧
        Tendsto (sourceMovingShiftedPairingTestCurve j hδ
          (fun t => Y t) w φ)
          (Filter.comap (fun r : {r : ℝ // 0 < r ∧ r < δ} => (r : ℝ))
            (nhdsWithin 0 (Ioi 0)))
          (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, φ t.val * f t (w t)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) ∧
        Tendsto (sourceMovingEnergyQuotientTestCurve hδ (fun t => Y t) φ)
          (Filter.comap (fun r : {r : ℝ // 0 < r ∧ r < δ} => (r : ℝ))
            (nhdsWithin 0 (Ioi 0)))
          (𝓝 (-(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
            PParabolic.Analysis.Internal.Analysis.positivePartEnergy (Y (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0 *
              deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))) := by
  intro φ hφ hcφ hs
  obtain ⟨δ, hδ, hδsupport⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_exists_test_margin_basic hcφ hs hT
  have hlimits := rn106_all_positive_step_test_limits hT j Y hf hinc hw
    hφ hcφ hs hδ hδsupport
  rcases hlimits with ⟨hFluxLimit, hProfileLimit, hPairingLimit,
    hShiftedLimit, hEnergyLimit⟩
  let ValidStep := {r : ℝ // 0 < r ∧ r < δ}
  let stepFilter := Filter.comap (fun r : ValidStep => (r : ℝ))
    (nhdsWithin 0 (Ioi 0))
  have hval : Tendsto (fun r : ValidStep => (r : ℝ)) stepFilter
      (nhdsWithin 0 (Ioi 0)) := Filter.tendsto_comap
  have hFlux : Tendsto (sourceMovingFluxDifferenceQuotientErrorNorm
      (p := p) hT hδ f) stepFilter (𝓝 0) := by
    have hcomp := hFluxLimit.comp hval
    apply hcomp.congr'
    exact Filter.Eventually.of_forall fun r => by
      simp [sourceMovingFluxDifferenceQuotientErrorNorm, r.property.1, r.property.2]
  have hProfile : Tendsto (sourceMovingShiftedProfileErrorNorm
      (T := T) (p := p) hδ w) stepFilter (𝓝 0) := by
    have hcomp := hProfileLimit.comp hval
    apply hcomp.congr'
    exact Filter.Eventually.of_forall fun r => by
      simp [sourceMovingShiftedProfileErrorNorm, r.property.1, r.property.2]
  have hPairing : Tendsto (sourceMovingInnerPairingTestCurve j hδ
      (fun t => Y t) w φ) stepFilter
      (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, φ t.val * f t (w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) := by
    have hcomp := hPairingLimit.comp hval
    apply hcomp.congr'
    exact Filter.Eventually.of_forall fun r => by
      simp [sourceMovingInnerPairingTestCurve, r.property.1, r.property.2]
  have hShifted : Tendsto (sourceMovingShiftedPairingTestCurve j hδ
      (fun t => Y t) w φ) stepFilter
      (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, φ t.val * f t (w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) := by
    have hcomp := hShiftedLimit.comp hval
    apply hcomp.congr'
    exact Filter.Eventually.of_forall fun r => by
      simp [sourceMovingShiftedPairingTestCurve, r.property.1, r.property.2]
  have hEnergy : Tendsto (sourceMovingEnergyQuotientTestCurve hδ
      (fun t => Y t) φ) stepFilter
      (𝓝 (-(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (Y (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0 *
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))) := by
    have hcomp := hEnergyLimit.comp hval
    apply hcomp.congr'
    exact Filter.Eventually.of_forall fun r => by
      simp [sourceMovingEnergyQuotientTestCurve, r.property.1, r.property.2]
  refine ⟨δ, hδ, ?_, hFlux, hProfile, hPairing, hShifted, hEnergy⟩
  simpa using hδsupport

private theorem rn106_source_moving_endpoint_exports
    {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {T : ℝ} (hT : 0 < T)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (hweakW : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 T →
      (∫ t, G.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure T) =
        -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure T))
    {c : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ} {dc : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ}
    (hc : MemLp c p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hdc : MemLp dc p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hweakC : ∀ (v : ℝ) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        ((dc t) • (ContinuousLinearMap.id ℝ ℝ)) v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          inner ℝ (c t) v * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    {C : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ)}
    (hCAE : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => c t) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] fun t => C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (hCnonneg : ∀ t, 0 ≤ C t) :
    ∃ one : PParabolic.FunctionSpaces.ValueLp D,
      ((one : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => (1 : ℝ))) ∧
    ∃ U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T,
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
    ∃ y : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T → PParabolic.FunctionSpaces.ValueLp D,
      y = (fun t => -C t • one - U t) ∧
    ∃ z : ℝ → PParabolic.MixedGraph p hD,
      z = PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u ∧
      (∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time 0 T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z t.val) =
          Lp.posPart (y (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) ∧
      Continuous y ∧ Continuous (fun t => Lp.posPart (y t)) ∧
      let j : PParabolic.MixedGraph p hD →L[ℝ] PParabolic.FunctionSpaces.ValueLp D := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
      let f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
        fun t => -G.1 t.val - dc t • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD one
      let w : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD := fun t => z t.val
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (-C t • one - U t) -
          PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (-C s • one - U s) =
            ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, t.val ≤ s.val →
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (-C t • one - U t) -
          PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (-C s • one - U s) =
            -(∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure t s)) ∧
      Integrable (fun t => f t (w t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ∧
      (∀ (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo 0 T →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy (-C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) • one -
            U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0 * deriv φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, f t (w t) * φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) ∧
      ∃ E : ℝ → ℝ, AbsolutelyContinuousOnInterval E 0 T ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T,
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy (-C t • one - U t) 0 = E t.val) ∧
        (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
          E t.val - E s.val = ∫ τ, f τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ∧
      MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ∧
      (∀ a b : PParabolic.FunctionSpaces.ValueLp D,
        inner ℝ (Lp.posPart a) (b-a) ≤
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy b 0 - PParabolic.Analysis.Internal.Analysis.positivePartEnergy a 0 ∧
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy b 0 - PParabolic.Analysis.Internal.Analysis.positivePartEnergy a 0 ≤
          inner ℝ (Lp.posPart b) (b-a)) := by
  have hCore := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_sourceMovingTruncationEnergy_core hn hD hDb hT u G
    hweakW hc hdc hweakC hCAE hCnonneg
  rcases hCore with ⟨one, hOne, U, hU, y, hy, z, hz, hshared,
    hyCont, hposCont, hconvex, hBoundary, hFlux, hEnergyTest⟩
  rcases hFlux with ⟨flux, hfluxEq, hfluxLp⟩
  subst flux
  let j : PParabolic.MixedGraph p hD →L[ℝ] PParabolic.FunctionSpaces.ValueLp D := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
  let f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    fun t => -G.1 t.val - dc t • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD one
  let w : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD := fun t => z t.val
  have hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
    simpa only [f] using hfluxLp
  have hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
    simpa only [w, hz] using
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_movingProfile_memLp_time hn hD hDb hT C C.continuous hCnonneg u
  have hinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (-C t • one - U t) -
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (-C s • one - U s) =
          ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
    simpa only [j, f] using hBoundary
  have htest : ∀ (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (-C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) • one -
          U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0 * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, f t (w t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
    simpa only [f, w, hz] using hEnergyTest
  have hE := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_explicit_energy_ac hT p
    (rn106_hpath_boundary_shift C one U) hf hw htest
  rcases hE with ⟨E, hEac, hE, hEincr, hpair⟩
  refine ⟨one, hOne, U, hU, y, hy, z, hz, hshared, hyCont, hposCont,
    ?_, ?_, hpair, htest, ?_⟩
  · exact hinc
  · exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_reverse_difference_aux
      (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T =>
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (-C t • one - U t))
      (fun s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T => s.val ≤ t.val)
      (fun s t => ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) hinc
  · refine ⟨E, hEac, ?_, hEincr, hw, hf, hconvex⟩
    intro t
    simpa only [rn106_hpath_boundary_shift_apply] using hE t


private theorem sourceMovingTruncationEnergy_from_source
    {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {T : ℝ} (hT : 0 < T)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (hweakW : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 T →
      (∫ t, G.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure T) =
        -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure T))
    {c : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ} {dc : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ}
    (hc : MemLp c p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hdc : MemLp dc p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hweakC : ∀ (v : ℝ) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        ((dc t) • (ContinuousLinearMap.id ℝ ℝ)) v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          inner ℝ (c t) v * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    {C : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ)}
    (hCAE : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => c t) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] fun t => C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (hCnonneg : ∀ t, 0 ≤ C t) :
    ∃ one : PParabolic.FunctionSpaces.ValueLp D,
      ((one : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => (1 : ℝ))) ∧
    ∃ U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T,
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
    ∃ y : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T → PParabolic.FunctionSpaces.ValueLp D,
      y = (fun t => -C t • one - U t) ∧
    ∃ z : ℝ → PParabolic.MixedGraph p hD,
      z = PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u ∧
      (∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time 0 T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z t.val) =
          Lp.posPart (y (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) ∧
      Continuous y ∧ Continuous (fun t => Lp.posPart (y t)) ∧
      let j : PParabolic.MixedGraph p hD →L[ℝ] PParabolic.FunctionSpaces.ValueLp D := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
      let f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
        fun t => -G.1 t.val - dc t • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD one
      let w : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD := fun t => z t.val
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (-C t • one - U t) -
          PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (-C s • one - U s) =
            ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, t.val ≤ s.val →
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (-C t • one - U t) -
          PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (-C s • one - U s) =
            -(∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure t s)) ∧
      Integrable (fun t => f t (w t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ∧
      (∀ (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo 0 T →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy (-C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) • one -
            U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0 * deriv φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, f t (w t) * φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) ∧
      ∃ E : ℝ → ℝ, AbsolutelyContinuousOnInterval E 0 T ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T,
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy (-C t • one - U t) 0 = E t.val) ∧
        (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
          E t.val - E s.val = ∫ τ, f τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ∧
      MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ∧
      (∀ a b : PParabolic.FunctionSpaces.ValueLp D,
        inner ℝ (Lp.posPart a) (b-a) ≤
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy b 0 - PParabolic.Analysis.Internal.Analysis.positivePartEnergy a 0 ∧
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy b 0 - PParabolic.Analysis.Internal.Analysis.positivePartEnergy a 0 ≤
          inner ℝ (Lp.posPart b) (b-a)) := by
  exact rn106_source_moving_endpoint_exports hn hD hDb hT u G hweakW hc hdc hweakC hCAE hCnonneg



private theorem sourceMovingTruncationEnergy_localLimits_from_source
    {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {T : ℝ} (hT : 0 < T)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (hweakW : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 T →
      (∫ t, G.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure T) =
        -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure T))
    {c : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ} {dc : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ}
    (hc : MemLp c p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hdc : MemLp dc p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hweakC : ∀ (v : ℝ) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        ((dc t) • (ContinuousLinearMap.id ℝ ℝ)) v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          inner ℝ (c t) v * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    {C : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ)}
    (hCAE : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => c t) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] fun t => C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (hCnonneg : ∀ t, 0 ≤ C t) :
    ∃ one : PParabolic.FunctionSpaces.ValueLp D,
      ((one : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => (1 : ℝ))) ∧
      let f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
        fun t => -G.1 t.val - dc t • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD one;
      ((∀ a b : ℝ, 0 < a → a ≤ b → b < T →
        Tendsto (fun h : ℝ => eLpNorm
          (fun t : ℝ => PParabolic.Analysis.Internal.movingTimeAverage h
            (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f) t -
              PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f t)
          p.dual.q (volume.restrict (Icc a b)))
          (nhdsWithin 0 (Ioi 0)) (𝓝 0)) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → b < T →
        Tendsto (fun h : ℝ => eLpNorm
          (fun t : ℝ => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend
              (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
                PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u τ.val)
                (t+h) - PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend
              (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
                PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u τ.val) t)
          p.q (volume.restrict (Icc a b)))
          (nhdsWithin 0 (Ioi 0)) (𝓝 0))) := by
  have hCore := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_sourceMovingTruncationEnergy_core hn hD hDb hT u G
    hweakW hc hdc hweakC hCAE hCnonneg
  rcases hCore with ⟨one, hOne, U, hU, y, hy, z, hz, hshared,
    hyCont, hposCont, hconvex, hBoundary, hFlux, hEnergyTest⟩
  rcases hFlux with ⟨flux, hfluxEq, hfluxLp⟩
  subst flux
  let f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    fun t => -G.1 t.val - dc t • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD one
  have hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
    simpa only [f] using hfluxLp
  have hzTime : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
      PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u t.val)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_movingProfile_memLp_time hn hD hDb hT C C.continuous hCnonneg u
  have hLocal := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_source_moving_local_limits_part hn hT u C hCnonneg hf hzTime
  exact ⟨one, hOne, hLocal⟩


private theorem sourceMovingTruncationEnergy_testRows_from_source
    {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {T : ℝ} (hT : 0 < T)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (hweakW : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 T →
      (∫ t, G.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure T) =
        -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure T))
    {c : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ} {dc : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ}
    (hc : MemLp c p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hdc : MemLp dc p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hweakC : ∀ (v : ℝ) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        ((dc t) • (ContinuousLinearMap.id ℝ ℝ)) v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          inner ℝ (c t) v * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    {C : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ)}
    (hCAE : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => c t) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] fun t => C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (hCnonneg : ∀ t, 0 ≤ C t) :
    ∃ one : PParabolic.FunctionSpaces.ValueLp D,
      ((one : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => (1 : ℝ))) ∧
    ∃ U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T,
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
    ∃ z : ℝ → PParabolic.MixedGraph p hD,
      z = PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u ∧
      let j : PParabolic.MixedGraph p hD →L[ℝ] PParabolic.FunctionSpaces.ValueLp D := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
      let Y : PParabolic.FunctionSpaces.Evolution.HPath D 0 T :=
        ⟨fun t => -C t • one - U t,
          C.continuous.neg.smul continuous_const |>.sub U.continuous⟩
      let f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
        fun t => -G.1 t.val - dc t • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD one
      let w : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD := fun t => z t.val
      (∀ (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo 0 T → (∀ x, 0 ≤ φ x) →
        ∀ (h : ℝ) (hh : 0 < h),
          ENNReal.ofReal h <
            (⨅ x : tsupport φ, Metric.infEDist (x : ℝ) ({0, T} : Set ℝ)) →
          ∃ δ : ℝ, ∃ hδ : 0 < δ, ∃ hsmall : h < δ,
            tsupport φ ⊆ Ioo δ (T-δ) ∧
            (∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ)
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ),
              (h⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
                (Y (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) -
                  Y (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))))
                  (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) =
                PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hT hδ hh hsmall f t
                  (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)) ∧
            (∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ)
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ),
              (h⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
                (Y (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) -
                  Y (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))))
                  (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t) =
                PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hT hδ hh hsmall f t
                  (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t)) ∧
            (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
              PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hT hδ hh hsmall f t
                (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) ≤
            ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
              ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                  (Y (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) 0 -
                PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                  (Y (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / h)
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ) ∧
            (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
                ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                    (Y (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) 0 -
                  PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                    (Y (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / h)
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) ≤
              ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
                PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hT hδ hh hsmall f t
                  (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t)
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) := by
  have hCore := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_sourceMovingTruncationEnergy_core hn hD hDb hT u G
    hweakW hc hdc hweakC hCAE hCnonneg
  rcases hCore with ⟨one, hOne, U, hU, y, hy, z, hz, hshared,
    hyCont, hposCont, hconvex, hBoundary, hFlux, hEnergyTest⟩
  rcases hFlux with ⟨flux, hfluxEq, hfluxLp⟩
  subst flux
  let j : PParabolic.MixedGraph p hD →L[ℝ] PParabolic.FunctionSpaces.ValueLp D := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
  let Y : PParabolic.FunctionSpaces.Evolution.HPath D 0 T :=
    ⟨fun t => -C t • one - U t,
      C.continuous.neg.smul continuous_const |>.sub U.continuous⟩
  let f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    fun t => -G.1 t.val - dc t • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD one
  let w : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD := fun t => z t.val
  have hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
    simpa only [f] using hfluxLp
  have hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
    simpa only [w, hz] using
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_movingProfile_memLp_time hn hD hDb hT C C.continuous hCnonneg u
  have hinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (Y t) - PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (Y s) =
        ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
    intro s t hst
    simpa only [j, f, Y, ContinuousMap.coe_mk] using hBoundary s t hst
  have hsharedY : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      j (w t) = Lp.posPart (Y (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
    filter_upwards [hshared] with t ht
    simpa only [j, w, Y, hy, ContinuousMap.coe_mk] using ht
  have hsteps := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_every_admissible_test_step hT j Y hf hinc hw hsharedY
  refine ⟨one, hOne, U, hU, z, hz, ?_⟩
  simpa only [j, Y, f, w, ContinuousMap.coe_mk] using hsteps


private theorem rn106_source_moving_testLimits_from_source_raw
    {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {T : ℝ} (hT : 0 < T)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (hweakW : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 T →
      (∫ t, G.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure T) =
        -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure T))
    {c : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ} {dc : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ}
    (hc : MemLp c p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hdc : MemLp dc p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hweakC : ∀ (v : ℝ) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        ((dc t) • (ContinuousLinearMap.id ℝ ℝ)) v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          inner ℝ (c t) v * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    {C : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ)}
    (hCAE : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => c t) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] fun t => C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (hCnonneg : ∀ t, 0 ≤ C t) :
    ∃ one : PParabolic.FunctionSpaces.ValueLp D,
      ((one : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => (1 : ℝ))) ∧
    ∃ U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T,
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
    ∃ z : ℝ → PParabolic.MixedGraph p hD,
      z = PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u ∧
      let j : PParabolic.MixedGraph p hD →L[ℝ] PParabolic.FunctionSpaces.ValueLp D := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
      let Y : PParabolic.FunctionSpaces.Evolution.HPath D 0 T :=
        ⟨fun t => -C t • one - U t,
          C.continuous.neg.smul continuous_const |>.sub U.continuous⟩
      let f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
        fun t => -G.1 t.val - dc t • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD one
      let w : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD := fun t => z t.val
      ∀ (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo 0 T →
        ∃ δ : ℝ, ∃ hδ : 0 < δ, tsupport φ ⊆ Ioo (0+δ) (T-δ) ∧
        Tendsto (sourceMovingFluxDifferenceQuotientErrorNorm (p := p) hT hδ f)
          (Filter.comap (fun r : {r : ℝ // 0 < r ∧ r < δ} => (r : ℝ))
            (nhdsWithin 0 (Ioi 0))) (𝓝 0) ∧
        Tendsto (sourceMovingShiftedProfileErrorNorm (T := T) (p := p) hδ w)
          (Filter.comap (fun r : {r : ℝ // 0 < r ∧ r < δ} => (r : ℝ))
            (nhdsWithin 0 (Ioi 0))) (𝓝 0) ∧
        Tendsto (sourceMovingInnerPairingTestCurve j hδ
          (fun t => Y t) w φ)
          (Filter.comap (fun r : {r : ℝ // 0 < r ∧ r < δ} => (r : ℝ))
            (nhdsWithin 0 (Ioi 0)))
          (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, φ t.val * f t (w t)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) ∧
        Tendsto (sourceMovingShiftedPairingTestCurve j hδ
          (fun t => Y t) w φ)
          (Filter.comap (fun r : {r : ℝ // 0 < r ∧ r < δ} => (r : ℝ))
            (nhdsWithin 0 (Ioi 0)))
          (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, φ t.val * f t (w t)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) ∧
        Tendsto (sourceMovingEnergyQuotientTestCurve hδ (fun t => Y t) φ)
          (Filter.comap (fun r : {r : ℝ // 0 < r ∧ r < δ} => (r : ℝ))
            (nhdsWithin 0 (Ioi 0)))
          (𝓝 (-(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
            PParabolic.Analysis.Internal.Analysis.positivePartEnergy (Y (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0 *
              deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))) := by
  have hCore := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_sourceMovingTruncationEnergy_core hn hD hDb hT u G
    hweakW hc hdc hweakC hCAE hCnonneg
  rcases hCore with ⟨one, hOne, U, hU, y, hy, z, hz, hshared,
    hyCont, hposCont, hconvex, hBoundary, hFlux, hEnergyTest⟩
  rcases hFlux with ⟨flux, hfluxEq, hfluxLp⟩
  subst flux
  let j : PParabolic.MixedGraph p hD →L[ℝ] PParabolic.FunctionSpaces.ValueLp D := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
  let Y : PParabolic.FunctionSpaces.Evolution.HPath D 0 T :=
    ⟨fun t => -C t • one - U t,
      C.continuous.neg.smul continuous_const |>.sub U.continuous⟩
  let f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    fun t => -G.1 t.val - dc t • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD one
  let w : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD := fun t => z t.val
  have hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
    simpa only [f] using hfluxLp
  have hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
    simpa only [w, hz] using
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_movingProfile_memLp_time hn hD hDb hT C C.continuous hCnonneg u
  have hinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (Y t) - PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (Y s) =
        ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
    intro s t hst
    simpa only [j, f, Y, ContinuousMap.coe_mk] using hBoundary s t hst
  have hlimits := rn106_source_moving_test_limit_exports hT p j Y f hf hinc w hw
  refine ⟨one, hOne, U, hU, z, hz, ?_⟩
  simpa only [j, Y, f, w] using hlimits


private theorem sourceMovingTruncationEnergy_testLimits_from_source
    {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {T : ℝ} (hT : 0 < T)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (hweakW : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 T →
      (∫ t, G.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure T) =
        -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure T))
    {c : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ} {dc : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ}
    (hc : MemLp c p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hdc : MemLp dc p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hweakC : ∀ (v : ℝ) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        ((dc t) • (ContinuousLinearMap.id ℝ ℝ)) v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          inner ℝ (c t) v * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    {C : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ)}
    (hCAE : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => c t) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] fun t => C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (hCnonneg : ∀ t, 0 ≤ C t) :
    ∃ one : PParabolic.FunctionSpaces.ValueLp D,
      ((one : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => (1 : ℝ))) ∧
    ∃ U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T,
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
    ∃ z : ℝ → PParabolic.MixedGraph p hD,
      z = PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u ∧
      let j : PParabolic.MixedGraph p hD →L[ℝ] PParabolic.FunctionSpaces.ValueLp D := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
      let Y : PParabolic.FunctionSpaces.Evolution.HPath D 0 T :=
        ⟨fun t => -C t • one - U t,
          C.continuous.neg.smul continuous_const |>.sub U.continuous⟩
      let f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
        fun t => -G.1 t.val - dc t • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD one
      let w : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD := fun t => z t.val
      ∀ (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo 0 T →
        ∃ δ : ℝ, ∃ hδ : 0 < δ,
          tsupport φ ⊆ Ioo (0+δ) (T-δ) ∧
          let ValidStep : Type := {r : ℝ // 0 < r ∧ r < δ}
          let stepFilter : Filter ValidStep :=
            Filter.comap (fun r : ValidStep => (r : ℝ)) (nhdsWithin 0 (Ioi 0))
          let fluxCurve : ValidStep → ℝ≥0∞ := fun r =>
            eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
              PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hT hδ r.property.1 r.property.2 f t -
                PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ f t)
              p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ))
          let profileCurve : ValidStep → ℝ≥0∞ := fun r =>
            eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
              PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ r.property.1 r.property.2 w t -
                PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
              p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ))
          let pairingCurve : ValidStep → ℝ := fun r =>
            ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
              ((r.val⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
                (Y (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ r.property.1 r.property.2 t) -
                  Y (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))))
                (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t))
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)
          let shiftedPairingCurve : ValidStep → ℝ := fun r =>
            ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
              ((r.val⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
                (Y (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ r.property.1 r.property.2 t) -
                  Y (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))))
                (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ r.property.1 r.property.2 w t))
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)
          let energyCurve : ValidStep → ℝ := fun r =>
            ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
              ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                  (Y (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ r.property.1 r.property.2 t)) 0 -
                PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                  (Y (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / r.val)
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)
          Tendsto fluxCurve stepFilter (𝓝 0) ∧
          Tendsto profileCurve stepFilter (𝓝 0) ∧
          Tendsto pairingCurve stepFilter
            (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, φ t.val * f t (w t)
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) ∧
          Tendsto shiftedPairingCurve stepFilter
            (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, φ t.val * f t (w t)
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) ∧
          Tendsto energyCurve stepFilter
            (𝓝 (-(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
              PParabolic.Analysis.Internal.Analysis.positivePartEnergy (Y (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0 *
                deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))) := by
  exact rn106_source_moving_testLimits_from_source_raw
    hn hD hDb hT u G hweakW hc hdc hweakC hCAE hCnonneg


/-- The conjunction of the moving-truncation energy conclusions on the source
domain. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceMovingTruncationEnergy_node_from_source
  {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n) {D : Set (PParabolic.Space n)}
  (hD : IsOpen D) (hDb : Bornology.IsBounded D)
  {T : ℝ} (hT : 0 < T)
  (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
  (hweakW : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ Ioo 0 T →
    (∫ t, G.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure T) =
      -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure T))
  {c : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ} {dc : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ}
  (hc : MemLp c p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
  (hdc : MemLp dc p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
  (hweakC : ∀ (v : ℝ) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
      ((dc t) • (ContinuousLinearMap.id ℝ ℝ)) v * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        inner ℝ (c t) v * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
  {C : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ)}
  (hCAE : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => c t) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] fun t => C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
  (hCnonneg : ∀ t, 0 ≤ C t) :
  (∃ one : PParabolic.FunctionSpaces.ValueLp D,
      ((one : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => (1 : ℝ))) ∧
    ∃ U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T,
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
    ∃ y : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T → PParabolic.FunctionSpaces.ValueLp D,
      y = (fun t => -C t • one - U t) ∧
    ∃ z : ℝ → PParabolic.MixedGraph p hD,
      z = PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u ∧
      (∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time 0 T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z t.val) =
          Lp.posPart (y (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) ∧
      Continuous y ∧ Continuous (fun t => Lp.posPart (y t)) ∧
      let j : PParabolic.MixedGraph p hD →L[ℝ] PParabolic.FunctionSpaces.ValueLp D := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
      let f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
        fun t => -G.1 t.val - dc t • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD one
      let w : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD := fun t => z t.val
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (-C t • one - U t) -
          PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (-C s • one - U s) =
            ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, t.val ≤ s.val →
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (-C t • one - U t) -
          PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (-C s • one - U s) =
            -(∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure t s)) ∧
      Integrable (fun t => f t (w t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ∧
      (∀ (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo 0 T →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy (-C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) • one -
            U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0 * deriv φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, f t (w t) * φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) ∧
      ∃ E : ℝ → ℝ, AbsolutelyContinuousOnInterval E 0 T ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T,
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy (-C t • one - U t) 0 = E t.val) ∧
        (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
          E t.val - E s.val = ∫ τ, f τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ∧
      MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ∧
      (∀ a b : PParabolic.FunctionSpaces.ValueLp D,
        inner ℝ (Lp.posPart a) (b-a) ≤
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy b 0 - PParabolic.Analysis.Internal.Analysis.positivePartEnergy a 0 ∧
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy b 0 - PParabolic.Analysis.Internal.Analysis.positivePartEnergy a 0 ≤
          inner ℝ (Lp.posPart b) (b-a))) ∧
  (∃ one : PParabolic.FunctionSpaces.ValueLp D,
      ((one : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => (1 : ℝ))) ∧
      let f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
        fun t => -G.1 t.val - dc t • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD one;
      ((∀ a b : ℝ, 0 < a → a ≤ b → b < T →
        Tendsto (fun h : ℝ => eLpNorm
          (fun t : ℝ => PParabolic.Analysis.Internal.movingTimeAverage h
            (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f) t -
              PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f t)
          p.dual.q (volume.restrict (Icc a b)))
          (nhdsWithin 0 (Ioi 0)) (𝓝 0)) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → b < T →
        Tendsto (fun h : ℝ => eLpNorm
          (fun t : ℝ => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend
              (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
                PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u τ.val)
                (t+h) - PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend
              (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
                PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u τ.val) t)
          p.q (volume.restrict (Icc a b)))
          (nhdsWithin 0 (Ioi 0)) (𝓝 0)))) ∧
  (∃ one : PParabolic.FunctionSpaces.ValueLp D,
      ((one : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => (1 : ℝ))) ∧
    ∃ U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T,
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
    ∃ z : ℝ → PParabolic.MixedGraph p hD,
      z = PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u ∧
      let j : PParabolic.MixedGraph p hD →L[ℝ] PParabolic.FunctionSpaces.ValueLp D := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
      let Y : PParabolic.FunctionSpaces.Evolution.HPath D 0 T :=
        ⟨fun t => -C t • one - U t,
          C.continuous.neg.smul continuous_const |>.sub U.continuous⟩
      let f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
        fun t => -G.1 t.val - dc t • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD one
      let w : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD := fun t => z t.val
      (∀ (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo 0 T → (∀ x, 0 ≤ φ x) →
        ∀ (h : ℝ) (hh : 0 < h),
          ENNReal.ofReal h <
            (⨅ x : tsupport φ, Metric.infEDist (x : ℝ) ({0, T} : Set ℝ)) →
          ∃ δ : ℝ, ∃ hδ : 0 < δ, ∃ hsmall : h < δ,
            tsupport φ ⊆ Ioo δ (T-δ) ∧
            (∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ)
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ),
              (h⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
                (Y (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) -
                  Y (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))))
                  (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) =
                PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hT hδ hh hsmall f t
                  (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)) ∧
            (∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ)
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ),
              (h⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
                (Y (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) -
                  Y (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))))
                  (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t) =
                PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hT hδ hh hsmall f t
                  (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t)) ∧
            (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
              PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hT hδ hh hsmall f t
                (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) ≤
            ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
              ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                  (Y (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) 0 -
                PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                  (Y (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / h)
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ) ∧
            (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
                ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                    (Y (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) 0 -
                  PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                    (Y (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / h)
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) ≤
              ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
                PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hT hδ hh hsmall f t
                  (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t)
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ))) ∧
  (∃ one : PParabolic.FunctionSpaces.ValueLp D,
      ((one : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => (1 : ℝ))) ∧
    ∃ U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T,
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
    ∃ z : ℝ → PParabolic.MixedGraph p hD,
      z = PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u ∧
      let j : PParabolic.MixedGraph p hD →L[ℝ] PParabolic.FunctionSpaces.ValueLp D := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
      let Y : PParabolic.FunctionSpaces.Evolution.HPath D 0 T :=
        ⟨fun t => -C t • one - U t,
          C.continuous.neg.smul continuous_const |>.sub U.continuous⟩
      let f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
        fun t => -G.1 t.val - dc t • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD one
      let w : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD := fun t => z t.val
      ∀ (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo 0 T →
        ∃ δ : ℝ, ∃ hδ : 0 < δ,
          tsupport φ ⊆ Ioo (0+δ) (T-δ) ∧
          let ValidStep : Type := {r : ℝ // 0 < r ∧ r < δ}
          let stepFilter : Filter ValidStep :=
            Filter.comap (fun r : ValidStep => (r : ℝ)) (nhdsWithin 0 (Ioi 0))
          let fluxCurve : ValidStep → ℝ≥0∞ := fun r =>
            eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
              PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hT hδ r.property.1 r.property.2 f t -
                PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ f t)
              p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ))
          let profileCurve : ValidStep → ℝ≥0∞ := fun r =>
            eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
              PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ r.property.1 r.property.2 w t -
                PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
              p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ))
          let pairingCurve : ValidStep → ℝ := fun r =>
            ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
              ((r.val⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
                (Y (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ r.property.1 r.property.2 t) -
                  Y (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))))
                (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t))
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)
          let shiftedPairingCurve : ValidStep → ℝ := fun r =>
            ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
              ((r.val⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
                (Y (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ r.property.1 r.property.2 t) -
                  Y (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))))
                (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ r.property.1 r.property.2 w t))
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)
          let energyCurve : ValidStep → ℝ := fun r =>
            ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
              ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                  (Y (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ r.property.1 r.property.2 t)) 0 -
                PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                  (Y (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / r.val)
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)
          Tendsto fluxCurve stepFilter (𝓝 0) ∧
          Tendsto profileCurve stepFilter (𝓝 0) ∧
          Tendsto pairingCurve stepFilter
            (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, φ t.val * f t (w t)
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) ∧
          Tendsto shiftedPairingCurve stepFilter
            (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, φ t.val * f t (w t)
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) ∧
          Tendsto energyCurve stepFilter
            (𝓝 (-(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
              PParabolic.Analysis.Internal.Analysis.positivePartEnergy (Y (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0 *
                deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)))) := by
  exact ⟨
    Wiener.Resolutivity.Obstacle.sourceMovingTruncationEnergy_from_source hn hD hDb hT u G
      hweakW hc hdc hweakC hCAE hCnonneg,
    Wiener.Resolutivity.Obstacle.sourceMovingTruncationEnergy_localLimits_from_source hn hD hDb hT u G
      hweakW hc hdc hweakC hCAE hCnonneg,
    Wiener.Resolutivity.Obstacle.sourceMovingTruncationEnergy_testRows_from_source hn hD hDb hT u G
      hweakW hc hdc hweakC hCAE hCnonneg,
    Wiener.Resolutivity.Obstacle.sourceMovingTruncationEnergy_testLimits_from_source hn hD hDb hT u G
      hweakW hc hdc hweakC hCAE hCnonneg⟩


end Wiener.Resolutivity.Obstacle
