/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.MeasureToPoint.CylinderGeometry
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Degenerate

/-- The backward cylinder lies inside the original cylinder, so an almost-
everywhere lower bound transfers to it. The theorem also gives the volume ratio
and inclusion of the smaller centered cylinder. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.centered_backward_geometry_and_floor {n : ℕ} (p : PParabolic.Exponent)
    (x₀ : PParabolic.Space n) (t₀ r μ : ℝ) (hr : 0 < r)
    (u : PParabolic.Space n × ℝ → ℝ) :
    let τ := t₀ + Real.rpow (3*r/8) p.val / 2
    let Q := PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p
    let B := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ τ (r/2) p
    closure B ⊆ Q ∧
    ((∀ᵐ y ∂volume.restrict Q, μ ≤ u y) → ∀ᵐ y ∂volume.restrict B, μ ≤ u y) ∧
    volume B = ENNReal.ofReal ((2:ℝ) ^ (-((n : ℝ)+p.val)-1)) * volume Q ∧
    PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCenteredFactor p*r) p ⊆
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ τ (3*r/8) p := by
  let τ := t₀ + Real.rpow (3*r/8) p.val / 2
  let Q := PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p
  let B := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ τ (r/2) p
  change closure B ⊆ Q ∧
    ((∀ᵐ y ∂volume.restrict Q, μ ≤ u y) → ∀ᵐ y ∂volume.restrict B, μ ≤ u y) ∧
    volume B = ENNReal.ofReal ((2:ℝ) ^ (-((n : ℝ)+p.val)-1)) * volume Q ∧
    PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCenteredFactor p*r) p ⊆
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ τ (3*r/8) p
  have hR : 0 < r/2 := by positivity
  have hsub : B ⊆ PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ τ (r/2) p := by
    intro y hy
    exact ⟨hy.1, hy.2.1, hy.2.2.trans (lt_add_of_pos_right _ (Real.rpow_pos_of_pos hR _))⟩
  have hcl : closure B ⊆ Q :=
    (closure_mono hsub).trans (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_shifted_outer_closure_subset p x₀ t₀ hr)
  have hfactor : (1/2:ℝ)^((n:ℝ)+p.val)/2 = (2:ℝ)^(-((n:ℝ)+p.val)-1) := by
    rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.rpow_one]
  have hratio : volume B = ENNReal.ofReal ((2:ℝ)^(-((n:ℝ)+p.val)-1))*volume Q := by
    have h := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_backward_centered_volume_ratio p x₀ t₀ τ hr (by norm_num : (0:ℝ)<1/2)
    simpa only [show r*(1/2:ℝ) = r/2 by ring, Real.rpow_eq_pow, hfactor] using h
  refine ⟨hcl, ?_, hratio, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_centered_inner_subset p x₀ t₀ hr⟩
  intro hf
  exact (Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set volume
    (subset_closure.trans hcl))).ae_le hf
end Wiener.LocalEnergy.Degenerate
