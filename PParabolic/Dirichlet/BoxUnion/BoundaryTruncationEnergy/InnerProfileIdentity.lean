/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.NormalizedTestIdentity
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

private theorem dd36_real_restriction {b T : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ x ∂(volume : Measure ℝ), P x) :
    ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, P t.val := by
  have hi : ∀ᵐ x ∂volume.restrict (Ioo b T), P x := ae_restrict_of_ae hP
  rw [← map_comap_subtype_coe measurableSet_Ioo] at hi
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mp hi

private theorem dd36_real_of_time {b T : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, P t.val) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioo b T → P x := by
  have hi : ∀ᵐ x ∂volume.restrict (Ioo b T), P x := by
    rw [← map_comap_subtype_coe measurableSet_Ioo]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mpr hP
  exact (ae_restrict_iff' measurableSet_Ioo).mp hi

/-- Equality of two actual time paths is preserved at the original and
translated inner endpoints for every admissible positive step. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_ae_equal_inner_profiles {X : Type*} {b T ρ h : ℝ} (hρ : 0 < ρ) (hh : 0 < h) (hsmall : h < ρ)
    (u v : PParabolic.FunctionSpaces.Evolution.Time b T → X) (huv : u =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] v) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ),
      PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ u t = PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ v t ∧
      PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hρ hh hsmall u t = PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hρ hh hsmall v t := by
  let P : ℝ → Prop := fun x => ∀ hx : x ∈ Ioo b T, u ⟨x,hx⟩ = v ⟨x,hx⟩
  have hP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, P t.val := by
    filter_upwards [huv] with t ht
    intro hx
    exact ht
  have hreal : ∀ᵐ x ∂(volume : Measure ℝ), P x := by
    filter_upwards [Wiener.Resolutivity.Dirichlet.dd36_real_of_time hP] with x hx
    intro hmem
    exact hx hmem hmem
  have hshift := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hreal
  filter_upwards [Wiener.Resolutivity.Dirichlet.dd36_real_restriction (b := b+ρ) (T := T-ρ) hreal,
    Wiener.Resolutivity.Dirichlet.dd36_real_restriction (b := b+ρ) (T := T-ρ) hshift] with t ht hs
  exact ⟨ht (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t).property, hs (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hρ hh hsmall t).property⟩
end Wiener.Resolutivity.Dirichlet
end
