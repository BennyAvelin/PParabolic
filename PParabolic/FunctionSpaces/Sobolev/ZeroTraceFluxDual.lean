/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceDualMaps
public import PParabolic.Analysis.LpDuality.InnerPairing

/-! Continuous dual functionals induced by flux densities against the zero-trace gradient. -/

@[expose] public section
noncomputable section
section
open MeasureTheory Set Filter
open scoped ENNReal Topology
open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution
namespace PParabolic.SobolevZero
/-- The flux pairing followed by the literal Sobolev-zero gradient projection
defines the canonical dual map (manuscript, `bridge:weighted-power-test` and
`nproof:homogeneous-replacement`). -/
def fluxDensityToDual {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) :
    Lp (PParabolic.HilbertVec n) p.dual.q
        (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ]
      StrongDual ℝ (PParabolic.SobolevZero p ho) :=
  let V := PParabolic.SobolevZero p ho
  let F := Lp (PParabolic.HilbertVec n) p.q
    (PParabolic.FunctionSpaces.spatialMeasure D)
  let G := PParabolic.SobolevZero.gradientContinuousLinearMap p ho
  ((ContinuousLinearMap.flipₗᵢ ℝ (F →L[ℝ] ℝ) (V →L[ℝ] F)
      (V →L[ℝ] ℝ) (ContinuousLinearMap.compL ℝ V F ℝ)) G).comp
    (PParabolic.Analysis.Internal.fluxLpPairing
      (μ := PParabolic.FunctionSpaces.spatialMeasure D) p)

end PParabolic.SobolevZero
end

section
open MeasureTheory Set Filter
open scoped ENNReal Topology
open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution
namespace PParabolic.SobolevZero
/-- The canonical flux dual evaluates by the spatial integral against the actual
zero-trace gradient class (manuscript, `bridge:weighted-power-test` and
`nproof:homogeneous-replacement`). -/
theorem fluxDensityToDual_apply {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D)
    (F : Lp (PParabolic.HilbertVec n) p.dual.q
      (PParabolic.FunctionSpaces.spatialMeasure D))
    (φ : PParabolic.SobolevZero p ho) :
    fluxDensityToDual p ho F φ =
      ∫ x, inner ℝ (F x) (φ.val.snd x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  change PParabolic.Analysis.Internal.fluxLpPairing p F
    (PParabolic.SobolevZero.gradientContinuousLinearMap p ho φ) = _
  rw [PParabolic.Analysis.Internal.fluxLpPairing_apply]
  rfl

end PParabolic.SobolevZero
end
end
