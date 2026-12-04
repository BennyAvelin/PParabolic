/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.Analysis.LipschitzBoundary
import PParabolic.FunctionSpaces.Sobolev.CompactSobolevLocality
import PParabolic.FunctionSpaces.Sobolev.GlobalSobolevChain
namespace Wiener
end Wiener
namespace Wiener.BoundaryTrace
end Wiener.BoundaryTrace


/-! Global compact smooth restrictions in the actual full Sobolev class. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section
namespace Wiener.BoundaryTrace

/-- Global smooth functions have their physical weak gradient on every spatial set. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.hasWeakGradientOn_globalSmooth {n : ℕ} {D : Set (PParabolic.Space n)}
    {φ : PParabolic.Space n → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D φ (fun x i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
  apply PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono (Set.subset_univ D)
  intro i
  exact PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.of_contDiff_univ (hφ.of_le (by norm_num))

/-- Membership uses no support condition at the boundary of the domain. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothPair_mem_sobolevGraph {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (φ : PParabolic.Space n → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D φ hφ hc ∈ PParabolic.FunctionSpaces.Internal.sobolevGraph p hD := by
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := (PParabolic.FunctionSpaces.Internal.BoundaryTrace.hasWeakGradientOn_globalSmooth (D := D) hφ))
    (((hφ.continuous.memLp_of_hasCompactSupport hc).restrict D).coeFn_toLp).symm)
  intro i
  filter_upwards [(PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (D := D) hφ hc).coeFn_toLp] with x hx
  exact congrArg (fun v : PParabolic.HilbertVec n => v i) hx.symm

/-- Restrict a global compact smooth function to the full Sobolev graph. -/
def _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    PParabolic.Sobolev p hD :=
  ⟨PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D φ hφ hc, PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothPair_mem_sobolevGraph p hD φ hφ hc⟩

/-- The constructor represents the actual value and the full physical gradient. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (φ : PParabolic.Space n → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    (((PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD φ hφ hc).val.fst : PParabolic.Space n → ℝ)
      =ᵐ[volume.restrict D] φ) ∧
    (((PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD φ hφ hc).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)
      =ᵐ[volume.restrict D] PParabolic.FunctionSpaces.smoothSpatialGradient φ) := by
  exact ⟨((hφ.continuous.memLp_of_hasCompactSupport hc).restrict D).coeFn_toLp,
    (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p hφ hc).coeFn_toLp⟩


end Wiener.BoundaryTrace
end
