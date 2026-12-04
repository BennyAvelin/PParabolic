/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.PhysicalPrimitive
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SourceWeightedTimeIdentity
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter Function MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.sourceNAG {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.sourceNS {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.sourceCS {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    CompleteSpace (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

/-- The source graph test vanishes outside the cutoff time window. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_test_vanishes_outside_window {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a T ρ : ℝ} (_hρ : 0 < ρ)
    (φ : PParabolic.Space n × ℝ → ℝ) (hsφ : tsupport φ ⊆ univ ×ˢ Ioo (a+ρ) (a+T-ρ))
    (w : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD)
    (v : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.Space n → ℝ)
    (hwv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      ((w t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => φ (x,a+t.val) * v t x) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T, t.val ∉ Ioo (0+ρ) (T-ρ) → w t = 0 := by
  filter_upwards [hwv] with t ht hnot
  have hzero : w t = 0 := by
    apply PParabolic.FunctionSpaces.Internal.sourceMixedInclusion_injective p hD
    rw [map_zero]
    apply Lp.ext
    filter_upwards [ht, Lp.coeFn_zero (E := ℝ) (μ := PParabolic.FunctionSpaces.spatialMeasure D) (p := 2)] with x hx hxzero
    have hs : (x,a+t.val) ∉ tsupport φ := by
      intro hs
      have hv := (hsφ hs).2
      apply hnot
      constructor <;> linarith [hv.1,hv.2]
    have hφzero : φ (x,a+t.val) = 0 := image_eq_zero_of_notMem_tsupport hs
    change ((w t).val.snd : PParabolic.FunctionSpaces.ValueLp D) x = (0 : PParabolic.FunctionSpaces.ValueLp D) x
    rw [hxzero, hx, hφzero, zero_mul]
    rfl
  exact hzero

end Wiener.Resolutivity.Dirichlet
end
