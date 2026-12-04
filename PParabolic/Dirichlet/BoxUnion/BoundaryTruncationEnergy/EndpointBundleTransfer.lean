/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.PositivePartTimeChain
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EndpointIntegrabilityTransfer
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
public import PParabolic.Equation.Evolution.Equation
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal
namespace Wiener.Resolutivity.Dirichlet

/-- Transfer the entire fixed-endpoint sandwich and its filter limits to
an almost-everywhere equal graph test, retaining the same upper test. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_endpoint_bundle_of_ae_eq {X : Type*} [NormedAddCommGroup X]
    {b T ρ : ℝ} (hρ : 0 < ρ) (p : ℝ≥0∞)
    (u v : PParabolic.FunctionSpaces.Evolution.Time b T → X) (huv : u =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] v)
    (g : PParabolic.FunctionSpaces.Evolution.Time b T → X → ℝ)
    (Q : {h : ℝ // 0 < h ∧ h < ρ} → PParabolic.FunctionSpaces.Evolution.Time (b+ρ) (T-ρ) → X → ℝ)
    (R : {h : ℝ // 0 < h ∧ h < ρ} → PParabolic.FunctionSpaces.Evolution.Time (b+ρ) (T-ρ) → X)
    (B : {h : ℝ // 0 < h ∧ h < ρ} → PParabolic.FunctionSpaces.Evolution.Time (b+ρ) (T-ρ) → ℝ)
    (hsand : ∀ h, Integrable (fun t => Q h t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ u t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ)) ∧
      Integrable (B h) (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ)) ∧
      Integrable (fun t => Q h t (R h t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ)) ∧
      (∫ t, Q h t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ)) ≤
        (∫ t, B h t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ)) ∧
      (∫ t, B h t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ)) ≤
        (∫ t, Q h t (R h t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ)))
    (hr : Tendsto (fun h : {h : ℝ // 0 < h ∧ h < ρ} => eLpNorm (R h - PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ u) p
      (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ))) (Filter.comap (fun h => h.val) (nhdsWithin 0 (Ioi 0))) (𝓝 0))
    (hupper : Tendsto (fun h : {h : ℝ // 0 < h ∧ h < ρ} => ∫ t, Q h t (R h t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ))
      (Filter.comap (fun h => h.val) (nhdsWithin 0 (Ioi 0)))
      (𝓝 (∫ t, PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ g t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ))))
    (hmid : Tendsto (fun h : {h : ℝ // 0 < h ∧ h < ρ} => ∫ t, B h t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ))
      (Filter.comap (fun h => h.val) (nhdsWithin 0 (Ioi 0)))
      (𝓝 (∫ t, PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ g t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ)))) :
    (∀ h, Integrable (fun t => Q h t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ v t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ)) ∧
      Integrable (B h) (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ)) ∧
      Integrable (fun t => Q h t (R h t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ)) ∧
      (∫ t, Q h t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ)) ≤
        (∫ t, B h t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ)) ∧
      (∫ t, B h t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ)) ≤
        (∫ t, Q h t (R h t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ))) ∧
    Tendsto (fun h : {h : ℝ // 0 < h ∧ h < ρ} => eLpNorm (R h - PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ v) p
      (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ))) (Filter.comap (fun h => h.val) (nhdsWithin 0 (Ioi 0))) (𝓝 0) ∧
    Tendsto (fun h : {h : ℝ // 0 < h ∧ h < ρ} => ∫ t, Q h t (R h t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ))
      (Filter.comap (fun h => h.val) (nhdsWithin 0 (Ioi 0)))
      (𝓝 (∫ t, PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ g t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ))) ∧
    Tendsto (fun h : {h : ℝ // 0 < h ∧ h < ρ} => ∫ t, B h t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ))
      (Filter.comap (fun h => h.val) (nhdsWithin 0 (Ioi 0)))
      (𝓝 (∫ t, PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ g t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ))) := by
  have hi := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_equal_test_endpoint_integrability hρ u v huv Q
  have he := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_equal_test_endpoint_integrals hρ p u v huv Q R
  have hp : (∫ t, PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ g t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ)) =
      ∫ t, PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ g t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ) := by
    apply integral_congr_ae
    have hx := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_ae_equal_inner_profiles hρ (by positivity : (0 : ℝ) < ρ/2) (by linarith : ρ/2 < ρ) u v huv
    filter_upwards [hx] with t ht
    rw [ht.1]
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    obtain ⟨h1,h2,h3,h4,h5⟩ := hsand h
    exact ⟨(hi h).1.mp h1,h2,h3,(he h).1.symm ▸ h4,h5⟩
  · apply hr.congr'
    exact Filter.Eventually.of_forall (fun h => (he h).2.2)
  · exact hp ▸ hupper
  · exact hp ▸ hmid
end Wiener.Resolutivity.Dirichlet
end
