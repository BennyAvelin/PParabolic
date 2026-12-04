/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.GraphProjection
public import PParabolic.Comparison.DifferenceEnergy.ProfileResidual
public import PParabolic.Comparison.DifferenceEnergy.JointRepresentation
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener
attribute [local instance] PParabolic.Comparison.Internal.timeDensityGraphNormedAddCommGroup PParabolic.Comparison.Internal.timeDensityGraphNormedSpace

/-- Precomposition in the test argument of an actual continuous bilinear pairing. -/
@[expose] def _root_.PParabolic.Comparison.Internal.precomposeTestPairing {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : Y →L[ℝ] Z →L[ℝ] ℝ) (L : X →L[ℝ] Z) : Y →L[ℝ] X →L[ℝ] ℝ :=
  B.bilinearComp (ContinuousLinearMap.id ℝ _) L

/-- The actual L2 value pairing on the mixed graph. -/
@[expose] def _root_.PParabolic.Comparison.Internal.mixedGraphValuePairing {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : Lp ℝ 2 (volume.restrict D) →L[ℝ]
      PParabolic.Comparison.Internal.zeroTraceL2Graph p hD →L[ℝ] ℝ :=
  by
    exact @PParabolic.Comparison.Internal.precomposeTestPairing (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD)
      (Lp ℝ 2 (volume.restrict D)) (Lp ℝ 2 (volume.restrict D))
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      (innerSL ℝ) (PParabolic.Comparison.Internal.zeroTraceL2Inclusion p hD)

/-- The actual dual flux pairing on the spatial gradient of the mixed graph. -/
@[expose] def _root_.PParabolic.Comparison.Internal.mixedGraphFluxPairing {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : Lp (PParabolic.HilbertVec n) p.dual.q (volume.restrict D) →L[ℝ]
      PParabolic.Comparison.Internal.zeroTraceL2Graph p hD →L[ℝ] ℝ :=
  by
    exact @PParabolic.Comparison.Internal.precomposeTestPairing (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD)
      (Lp (PParabolic.HilbertVec n) p.dual.q (volume.restrict D))
      (Lp (PParabolic.HilbertVec n) p.q (volume.restrict D))
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      (PParabolic.Analysis.Internal.fluxLpPairing p) (PParabolic.Comparison.Internal.zeroTraceL2Gradient p hD)

/-- Value and physical gradient sections give the literal original spatial pairings. -/
theorem _root_.PParabolic.Comparison.Internal.mixedGraphPairings_apply {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (Q : Lp ℝ 2 (volume.restrict D))
    (F : Lp (PParabolic.HilbertVec n) p.dual.q (volume.restrict D))
    (z : PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) :
    PParabolic.Comparison.Internal.mixedGraphValuePairing p hD Q z = ∫ x in D, Q x*z.val.2 x ∧
    PParabolic.Comparison.Internal.mixedGraphFluxPairing p hD F z = ∫ x in D, inner ℝ (F x) (z.val.1.val.snd x) := by
  constructor
  · change inner ℝ Q z.val.2 = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards with x
    simp only [RCLike.inner_apply,conj_trivial,mul_comm]
  · exact PParabolic.Analysis.Internal.fluxLpPairing_apply p F z.val.1.val.snd

/-- The averaged mixed residual is an actual continuous linear functional on time graph profiles. -/
@[expose] def _root_.PParabolic.Comparison.Internal.actualMixedGraphResidual {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (b T : ℝ)
    (Q : Lp (Lp ℝ 2 (volume.restrict D)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (F : Lp (Lp (PParabolic.HilbertVec n) p.dual.q (volume.restrict D)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    Lp (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ] ℝ :=
  PParabolic.Comparison.Internal.mixedProfileResidual (E := PParabolic.Comparison.Internal.zeroTraceL2Graph p hD)
    (Q := Lp ℝ 2 (volume.restrict D))
    (F := Lp (PParabolic.HilbertVec n) p.dual.q (volume.restrict D)) p b T
    (PParabolic.Comparison.Internal.mixedGraphValuePairing p hD) (PParabolic.Comparison.Internal.mixedGraphFluxPairing p hD) Q F
end Wiener
