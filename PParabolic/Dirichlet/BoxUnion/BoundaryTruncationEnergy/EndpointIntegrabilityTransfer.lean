/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EndpointTestTransfer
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

/-- AE-equal source test paths have equivalent endpoint pairing
integrability for every admissible positive step. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_equal_test_endpoint_integrability {X : Type*} {b T ρ : ℝ} (hρ : 0 < ρ)
    (u v : PParabolic.FunctionSpaces.Evolution.Time b T → X) (huv : u =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] v)
    (Q : {h : ℝ // 0 < h ∧ h < ρ} → PParabolic.FunctionSpaces.Evolution.Time (b+ρ) (T-ρ) → X → ℝ) :
    ∀ h : {h : ℝ // 0 < h ∧ h < ρ},
      (Integrable (fun t => Q h t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ u t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ)) ↔
        Integrable (fun t => Q h t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ v t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ))) ∧
      (Integrable (fun t => Q h t (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hρ h.property.1 h.property.2 u t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ)) ↔
        Integrable (fun t => Q h t (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hρ h.property.1 h.property.2 v t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ))) := by
  intro h
  have heq := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_ae_equal_inner_profiles hρ h.property.1 h.property.2 u v huv
  have h1 : (fun t => Q h t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ u t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ)]
      (fun t => Q h t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ v t)) := by
    filter_upwards [heq] with t ht
    rw [ht.1]
  have h2 : (fun t => Q h t (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hρ h.property.1 h.property.2 u t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ)]
      (fun t => Q h t (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hρ h.property.1 h.property.2 v t)) := by
    filter_upwards [heq] with t ht
    rw [ht.2]
  exact ⟨⟨fun h => h.congr h1, fun h => h.congr h1.symm⟩,
    ⟨fun h => h.congr h2, fun h => h.congr h2.symm⟩⟩
end Wiener.Resolutivity.Dirichlet
end
