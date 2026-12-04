/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SourcePrimitiveIdentification
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter Function MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The time-window primitive integral is the original source primitive,
for the same fixed lift and any scalar primitive H. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_inner_primitive_identification {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a T ρ : ℝ} (hρ : 0 < ρ)
    (F F₀ : PParabolic.Existence.Replacement.SmoothLifting D a (a+T)) (k : ℝ)
    (u : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.MixedGraph p hD)
    (U L : PParabolic.FunctionSpaces.Evolution.HPath D a (a+T))
    (hU : (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)] U.interior)
    (hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+T), (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => F₀.toFun (x,t.val))
    (φ : PParabolic.Space n × ℝ → ℝ)
    (hnear : ∀ z ∈ tsupport φ, z ∈ closure D ×ˢ Icc a (a+T) →
      F₀.toFun =ᶠ[𝓝 z] fun y => F.toFun y-k) (H : ℝ → ℝ) :
    let Z0 : PParabolic.FunctionSpaces.Evolution.HPath D 0 T :=
      ⟨fun t => (U+L) (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a t),
        (U+L).continuous.comp ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ),
      (∫ x in D, H (Z0 (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x) *
        fderiv ℝ φ (x,a+t.val) ((0 : PParabolic.Space n),(1 : ℝ))) =
      ∫ x in D, H ((u (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t))).val.snd x +
        F.toFun (x,a+t.val)-k) * fderiv ℝ φ (x,a+t.val) ((0 : PParabolic.Space n),(1 : ℝ)) := by
  have hp := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_weighted_primitive_identification p hD F F₀ k u U L hU hL φ hnear H
  let P : PParabolic.FunctionSpaces.Evolution.Time 0 T → Prop := fun t => ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
    H (((U+L) (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) : PParabolic.FunctionSpaces.ValueLp D) x) *
      fderiv ℝ φ (x,a+t.val) ((0 : PParabolic.Space n),(1 : ℝ)) =
    H ((u (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)).val.snd x + F.toFun (x,a+t.val)-k) *
      fderiv ℝ φ (x,a+t.val) ((0 : PParabolic.Space n),(1 : ℝ))
  have hP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T, P t := hp
  have hr : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) T), ∀ hx : x ∈ Ioo (0 : ℝ) T, P ⟨x,hx⟩ := by
    rw [← map_comap_subtype_coe measurableSet_Ioo]
    apply (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mpr
    filter_upwards [hP] with t ht
    intro hx
    exact ht
  have hsub : Ioo (0+ρ) (T-ρ) ⊆ Ioo (0 : ℝ) T := by
    intro x hx
    constructor <;> linarith [hx.1,hx.2]
  have hs := ae_restrict_of_ae_restrict_of_subset hsub hr
  rw [← map_comap_subtype_coe measurableSet_Ioo] at hs
  have ht := (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mp hs
  filter_upwards [ht] with t ht'
  apply integral_congr_ae
  exact ht' (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t).property

end Wiener.Resolutivity.Dirichlet
end
