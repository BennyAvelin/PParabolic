/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.BoundedCutoffTime
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The original smooth cutoff and source value give the exact Lp-time,
L2-space convergence of the two source-identified entropy test values. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_entropy_bochner_L2_limit {n : ℕ} {D : Set (PParabolic.Space n)}
    (hDb : Bornology.IsBounded D) {a b : ℝ} (r : ℝ≥0∞)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    (s : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Space n → ℝ)
    (w : ℝ → PParabolic.FunctionSpaces.Evolution.Time a b → Lp ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D))
    (z : PParabolic.FunctionSpaces.Evolution.Time a b → Lp ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)) {ε : ℝ} (hε : 0 < ε)
    (hmeas : ∀ δ : ℝ, 0 < δ →
      AEStronglyMeasurable (fun t => w δ t - z t) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hw : ∀ δ : ℝ, 0 < δ → ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      w δ t x = φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (s t x))
    (hz : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      z t x = φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (s t x)) :
    Tendsto (fun δ : ℝ => eLpNorm (fun t => w δ t - z t) r (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  obtain ⟨C,hC⟩ := hφ.norm.bddAbove_range_of_hasCompactSupport hcφ.norm
  let B : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → ℝ := fun y => φ (y.1,y.2.val)
  have hBm : Measurable B := (hφ.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).measurable
  have hbound : ∀ y, ‖B y‖ ≤ max C 0 := fun y => (hC ⟨(y.1,y.2.val),rfl⟩).trans (le_max_left _ _)
  obtain ⟨c,hc,hcs⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_bounded_cutoff_L2_time_path hDb a b r B hBm (max C 0) (le_max_right _ _) hbound
  have hw' : ∀ δ : ℝ, 0 < δ → ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      w δ t x = c t x * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (s t x) := by
    intro δ hδ
    filter_upwards [hw δ hδ,hcs] with t ht hc'
    filter_upwards [ht,hc'] with x hx hx'
    simpa only [B, hx'] using hx
  have hz' : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      z t x = c t x * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (s t x) := by
    filter_upwards [hz,hcs] with t ht hc'
    filter_upwards [ht,hc'] with x hx hx'
    simpa only [B, hx'] using hx
  exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_entropy_bochner_L2_limit (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (PParabolic.FunctionSpaces.spatialMeasure D) r c hc s w z hε hmeas hw' hz'
end Wiener.Resolutivity.Dirichlet
end
