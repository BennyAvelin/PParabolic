/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.GraphCutoffDifference
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.CutoffTimeSection
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.TranslationPerturbation
import PParabolic.Equation.Weak.Renormalized.SpatialDistribution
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

private theorem dd36_ae_shifted_profile {b T ρ h : ℝ} (hρ : 0 < ρ) (hh : 0 < h)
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

/-- The fixed-cutoff upper tests converge strongly to the original lower
weighted graph path whenever their source products have the displayed values
and gradients, for every filter of admissible steps. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_fixed_cutoff_graph_translation_limit
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {b T ρ : ℝ} (hρ : 0 < ρ) {ι : Type*} {l : Filter ι} {h : ι → ℝ}
    (hh : ∀ i, 0 < h i) (hs : ∀ i, h i < ρ) (ht : Tendsto h l (𝓝 0))
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
    (P w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.MixedGraph p hD)
    (hP : MemLp P p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hwv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((w t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => φ (x,t.val) * (P t).val.snd x)
    (hwg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((w t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,t.val) • (P t).val.fst.val.snd x + (P t).val.fst.val.fst x •
          PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => φ (y,t.val)) x)
    (R : ι → PParabolic.FunctionSpaces.Evolution.Time (b+ρ) (T-ρ) → PParabolic.MixedGraph p hD)
    (hR : ∀ i, MemLp (R i) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ)))
    (hRv : ∀ i, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ),
      ((R i t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,t.val) * (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hρ (hh i) (hs i) P t).val.snd x)
    (hRg : ∀ i, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ),
      ((R i t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,t.val) • (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hρ (hh i) (hs i) P t).val.fst.val.snd x +
        (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hρ (hh i) (hs i) P t).val.fst.val.fst x •
          PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => φ (y,t.val)) x) :
    Tendsto (fun i => eLpNorm (R i - PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ))) l (𝓝 0) := by
  obtain ⟨A,B,hA,hB,hbound⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_cutoff_time_section_difference_bounds φ hφ hcφ
  apply PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_fixed_cutoff_graph_limit_of_error hρ p hh hs ht w P hw hP R hR (3*A+B) (by positivity)
  intro i
  have hshiftv := Wiener.Resolutivity.Dirichlet.dd36_ae_shifted_profile hρ (hh i) (hs i) _ hwv
  have hshiftg := Wiener.Resolutivity.Dirichlet.dd36_ae_shifted_profile hρ (hh i) (hs i) _ hwg
  filter_upwards [hRv i,hRg i,hshiftv,hshiftg] with t hrv hrg hwv' hwg'
  let q₀ : PParabolic.Space n → ℝ := fun x => φ (x,t.val)
  let q₁ : PParabolic.Space n → ℝ := fun x => φ (x,t.val+h i)
  have hq₀ : ContDiff ℝ 1 q₀ := (hφ.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hq₁ : ContDiff ℝ 1 q₁ := (hφ.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hc₀ : HasCompactSupport q₀ := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section hcφ t.val
  have hc₁ : HasCompactSupport q₁ := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section hcφ (t.val+h i)
  have hq : ∀ x, ‖q₀ x-q₁ x‖ ≤ A * |h i| := fun x => (hbound x t.val (h i)).1
  have hg : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient q₀ x-PParabolic.FunctionSpaces.smoothSpatialGradient q₁ x‖ ≤ B * |h i| :=
    fun x => (hbound x t.val (h i)).2
  have hsBound := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_graph_difference_cutoffs p hD q₀ q₁ hq₀ hq₁ hc₀ hc₁
    (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hρ (hh i) (hs i) P t)
    (R i t) (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hρ (hh i) (hs i) w t)
    hrv hwv' hrg hwg' (A * |h i|) (B * |h i|)
    (mul_nonneg hA (abs_nonneg _)) (mul_nonneg hB (abs_nonneg _)) hq hg
  convert hsBound using 1
  ring

end Wiener.Resolutivity.Dirichlet
end
