/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.ShiftedCutoff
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

private theorem entropy_ae_real_restriction {b T : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ x ∂(volume : Measure ℝ), P x) :
    ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, P t.val := by
  have hi : ∀ᵐ x ∂volume.restrict (Ioo b T), P x := ae_restrict_of_ae hP
  rw [← map_comap_subtype_coe measurableSet_Ioo] at hi
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mp hi

private theorem entropy_ae_real_of_time {b T : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, P t.val) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioo b T → P x := by
  have hi : ∀ᵐ x ∂volume.restrict (Ioo b T), P x := by
    rw [← map_comap_subtype_coe measurableSet_Ioo]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mpr hP
  exact (ae_restrict_iff' measurableSet_Ioo).mp hi

/-- Almost-everywhere identification of the positive graph with the named L2
path is preserved simultaneously at the two translated time endpoints. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_positive_graph_shifted_identification {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {T : ℝ}
    (q : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD) (Z : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      (q t).val.snd = Lp.posPart (Z.interior t))
    {ρ h : ℝ} (hρ : 0 < ρ) (hh : 0 < h) (hsmall : h < ρ) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ),
      (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ q t).val.snd =
        Lp.posPart (Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t))) ∧
      (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hρ hh hsmall q t).val.snd =
        Lp.posPart (Z (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ hh hsmall t)) := by
  let P : ℝ → Prop := fun x => ∀ hx : x ∈ Ioo 0 T,
    (q ⟨x,hx⟩).val.snd = Lp.posPart (Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨x,hx⟩))
  have hp : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T, P t.val := by
    filter_upwards [hshared] with t ht
    intro hx
    exact ht
  have hr : ∀ᵐ x ∂(volume : Measure ℝ), P x := by
    filter_upwards [Wiener.Resolutivity.Dirichlet.entropy_ae_real_of_time hp] with x hx
    intro hm
    exact hx hm hm
  have hs := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hr
  filter_upwards [Wiener.Resolutivity.Dirichlet.entropy_ae_real_restriction (b := 0+ρ) (T := T-ρ) hr,
    Wiener.Resolutivity.Dirichlet.entropy_ae_real_restriction (b := 0+ρ) (T := T-ρ) hs] with t ht hs'
  exact ⟨ht (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t).property,
    hs' (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hρ hh hsmall t).property⟩

end Wiener.Resolutivity.Dirichlet
end
