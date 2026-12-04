/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.InnerProfileIdentity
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

/-- Equal source test paths have equal actual inner and shifted quotient
pairings and equal fixed-endpoint graph distances for every admissible step. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_equal_test_endpoint_integrals {X : Type*} [NormedAddCommGroup X]
    {b T ρ : ℝ} (hρ : 0 < ρ) (r : ℝ≥0∞)
    (u v : PParabolic.FunctionSpaces.Evolution.Time b T → X) (huv : u =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] v)
    (Q : {h : ℝ // 0 < h ∧ h < ρ} → PParabolic.FunctionSpaces.Evolution.Time (b+ρ) (T-ρ) → X → ℝ)
    (R : {h : ℝ // 0 < h ∧ h < ρ} → PParabolic.FunctionSpaces.Evolution.Time (b+ρ) (T-ρ) → X) :
    ∀ h : {h : ℝ // 0 < h ∧ h < ρ},
      (∫ t, Q h t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ)) =
        ∫ t, Q h t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ) ∧
      (∫ t, Q h t (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hρ h.property.1 h.property.2 u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ)) =
        ∫ t, Q h t (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hρ h.property.1 h.property.2 v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ) ∧
      eLpNorm (R h - PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ u) r (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ)) =
        eLpNorm (R h - PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ v) r (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ)) := by
  intro h
  have heq := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_ae_equal_inner_profiles hρ h.property.1 h.property.2 u v huv
  refine ⟨?_,?_,?_⟩
  · apply integral_congr_ae
    filter_upwards [heq] with t ht
    rw [ht.1]
  · apply integral_congr_ae
    filter_upwards [heq] with t ht
    rw [ht.2]
  · apply eLpNorm_congr_ae
    filter_upwards [heq] with t ht
    simp only [Pi.sub_apply,ht.1]
end Wiener.Resolutivity.Dirichlet
end
