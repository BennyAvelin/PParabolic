/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.TraceMap.Operator
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.ZeroExtensionRestriction
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.TracePositivity.NonnegativeDensity
import Mathlib.MeasureTheory.Function.LpOrder
namespace Wiener
end Wiener
namespace Wiener.BoundaryTrace
end Wiener.BoundaryTrace

/-! Positivity of the genuine spatial trace, including actual Sobolev restriction. -/
public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.BoundaryTrace

/-- The actual trace of every AE nonnegative full Sobolev class is nonnegative
for the actual boundary surface measure. No kernel or zero-boundary premise. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_nonneg {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (z : PParabolic.Sobolev p hD)
    (hz : ∀ᵐ x ∂volume.restrict D, 0 ≤ z.val.fst x) :
    ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D, 0 ≤ PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hD hb hl z ξ := by
  obtain ⟨ψ, hψ, hc, hnψ, _, _, ht⟩ :=
    PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_nonneg_globalSmooth_approximation hn p hD hb hl z hz
  have htrace := (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hD hb hl).continuous.tendsto z |>.comp ht
  have hnonneg (k : ℕ) :
      0 ≤ PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hD hb hl (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD (ψ k) (hψ k) (hc k)) := by
    apply (Lp.coeFn_nonneg _).1
    filter_upwards [PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_globalSmoothClass hn p hD hb hl (ψ k) (hψ k) (hc k)]
      with ξ hξ
    rw [hξ]
    exact hnψ k ξ.toVec
  exact (Lp.coeFn_nonneg _).2 (ge_of_tendsto' htrace hnonneg)

/-- A genuine restriction to a Lipschitz subdomain has nonnegative trace whenever
its scalar value is nonnegative on that subdomain. Its boundedness is derived. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_restrict_nonneg {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D U : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (_hl : PParabolic.Analysis.HasLipschitzBoundary D) (hU : IsOpen U) (hlU : PParabolic.Analysis.HasLipschitzBoundary U)
    (hUD : U ⊆ D) (z : PParabolic.Sobolev p hD)
    (hz : ∀ᵐ x ∂volume.restrict U, 0 ≤ z.val.fst x) :
    ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure U,
      0 ≤ PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hU (hb.subset hUD) hlU
        (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hD hU hUD z) ξ := by
  apply PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_nonneg hn p hU (hb.subset hUD) hlU
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hD hU hUD z)
  filter_upwards [hz,
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_value_ae p hD hU hUD z]
    with x hx heq
  rw [heq]
  exact hx

end Wiener.BoundaryTrace
