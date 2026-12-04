/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SpatialSandwich
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The entropy quotient sandwich holds at every pair of admissible endpoints
of the actual L2 path with the cutoff fixed at the earlier time. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_path_fixed_cutoff_sandwich
    {n : ℕ} {D : Set (PParabolic.Space n)} (hDb : Bornology.IsBounded D)
    {a T : ℝ} (Z : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hφpos : ∀ z, 0 ≤ φ z)
    {ε δ ρ h : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hρ : 0 < ρ) (hh : 0 < h) (hsmall : h < ρ)
    (t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ)) :
    let R := Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t))
    let S := Z (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ hh hsmall t)
    let ψ := fun x : PParabolic.Space n => φ (x,a+(PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t).val)
    let H := fun z : ℝ => ∫ v in (0 : ℝ)..z, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ v
    Integrable (fun x => ψ x * (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (R x) * (S x-R x)) / h)
      (PParabolic.FunctionSpaces.spatialMeasure D) ∧
    Integrable (fun x => ψ x * (H (S x)-H (R x)) / h) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
    Integrable (fun x => ψ x * (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (S x) * (S x-R x)) / h)
      (PParabolic.FunctionSpaces.spatialMeasure D) ∧
    (∫ x, ψ x * (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (R x) * (S x-R x)) / h ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
      (∫ x, ψ x * (H (S x)-H (R x)) / h ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
    (∫ x, ψ x * (H (S x)-H (R x)) / h ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
      (∫ x, ψ x * (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (S x) * (S x-R x)) / h ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
  let ψ : PParabolic.Space n → ℝ := fun x => φ (x,a+(PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t).val)
  have hc : Continuous ψ := hφ.continuous.comp (continuous_id.prodMk continuous_const)
  have hK : IsCompact ((tsupport φ).image Prod.fst) := hcφ.image continuous_fst
  have hs : tsupport ψ ⊆ (tsupport φ).image Prod.fst := by
    apply closure_minimal ?_ hK.isClosed
    intro x hx
    have hx' : φ (x,a+(PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t).val) ≠ 0 := by
      simpa only [Function.mem_support, ψ] using hx
    exact ⟨(x,a+(PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t).val), subset_tsupport φ hx', rfl⟩
  have hψc : HasCompactSupport ψ := hK.of_isClosed_subset (isClosed_tsupport ψ) hs
  have hψmem : MemLp ψ ∞ (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (hc.memLp_of_hasCompactSupport hψc).restrict D
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_spatial_endpoint_sandwich (PParabolic.FunctionSpaces.spatialMeasure D)
    (Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)))
    (Z (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ hh hsmall t)) ψ hc.measurable hψmem
      (Eventually.of_forall fun x => hφpos (x,a+(PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t).val)) hε hδ hh

end Wiener.Resolutivity.Dirichlet
end
