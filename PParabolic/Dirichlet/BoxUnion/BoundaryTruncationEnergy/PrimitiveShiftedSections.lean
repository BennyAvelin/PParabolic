/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.GlobalEntropyPrimitive
public import PParabolic.FunctionSpaces.TimeDependent.PositivePartTimeChain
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

private theorem dd36_primitive_ae_shifted_profile {b T ρ h : ℝ} (hρ : 0 < ρ) (hh : 0 < h)
    (hs : h < ρ) (P : PParabolic.FunctionSpaces.Evolution.Time b T → Prop)
    (hP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, P t) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ),
      P (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hρ hh hs t) := by
  let Q : ℝ → Prop := fun x => ∀ hx : x ∈ Ioo b T, P ⟨x,hx⟩
  have hQ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, Q t.val := by
    filter_upwards [hP] with t ht
    intro hx
    exact ht
  have hi : ∀ᵐ x ∂volume.restrict (Ioo b T), Q x := by
    rw [← map_comap_subtype_coe measurableSet_Ioo]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mpr hQ
  have hreal : ∀ᵐ x ∂(volume : Measure ℝ), Q x := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hi] with x hx
    intro hm
    exact hx hm hm
  have hshift := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hreal
  have hinner : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ), Q (t.val+h) := by
    have hr : ∀ᵐ x ∂volume.restrict (Ioo (b+ρ) (T-ρ)), Q (x+h) := ae_restrict_of_ae hshift
    rw [← map_comap_subtype_coe measurableSet_Ioo] at hr
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mp hr
  filter_upwards [hinner] with t ht
  exact ht (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hρ hh hs t).property

/-- Both endpoint sections of the same global entropy primitive agree with
the named continuous path for each admissible positive step. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_global_primitive_shifted_sections {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b T ε δ ρ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ) (Z : PParabolic.FunctionSpaces.Evolution.HPath D b T) :
    ∃ W : PParabolic.Space n × ℝ → ℝ,
      Integrable W volume ∧
      (∀ y, y ∉ D ×ˢ Ioo b T → W y = 0) ∧
      ∀ h : {h : ℝ // 0 < h ∧ h < ρ},
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ),
          (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, W (x,t.val) =
            ∫ r in (0 : ℝ)..(Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) ∧
          (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, W (x,t.val+h.val) =
            ∫ r in (0 : ℝ)..(Z (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ h.property.1 h.property.2 t) x), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) := by
  have hglobal := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_global_entropy_primitive hD hDb hε hδ Z
  obtain ⟨W,hW,hWzero,hsec⟩ := hglobal
  refine ⟨W,hW,hWzero,?_⟩
  intro h
  let P : PParabolic.FunctionSpaces.Evolution.Time b T → Prop := fun t => ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
    W (x,t.val) = ∫ r in (0 : ℝ)..(Z.interior t x), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r
  have hshift := Wiener.Resolutivity.Dirichlet.dd36_primitive_ae_shifted_profile hρ h.property.1 h.property.2 P hsec
  have hinner : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ), P (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t) := by
    have hr : ∀ᵐ x ∂volume.restrict (Ioo b T), ∀ hx : x ∈ Ioo b T, P ⟨x,hx⟩ := by
      rw [← map_comap_subtype_coe measurableSet_Ioo]
      apply (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mpr
      filter_upwards [hsec] with t ht
      intro hx
      exact ht
    have hsub : Ioo (b+ρ) (T-ρ) ⊆ Ioo b T := by
      intro x hx
      constructor <;> linarith [hx.1,hx.2]
    have hs : ∀ᵐ x ∂volume.restrict (Ioo (b+ρ) (T-ρ)), ∀ hx : x ∈ Ioo b T, P ⟨x,hx⟩ :=
      ae_restrict_of_ae_restrict_of_subset hsub hr
    rw [← map_comap_subtype_coe measurableSet_Ioo] at hs
    have hh := (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mp hs
    filter_upwards [hh] with t ht
    exact ht (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t).property
  filter_upwards [hinner,hshift] with t ht hs
  exact ⟨ht,hs⟩

end Wiener.Resolutivity.Dirichlet
end
