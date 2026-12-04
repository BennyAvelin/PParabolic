/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SourceSmoothFamilyComplete
public import PParabolic.Equation.Scaling.Reception.TimeTranslation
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

/-- A normalized and a physical source test with the same literal value
are the same mixed-graph path after time translation, almost everywhere. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_normalized_test_eq_physical {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a T : ℝ}
    (v : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD)
    (w : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.MixedGraph p hD)
    (s : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.Space n → ℝ) (φ : PParabolic.Space n × ℝ → ℝ) (h : ℝ → ℝ)
    (hv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T, ((v t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
      φ (x,a+t.val) * h (s (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t) x))
    (hw : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T), ((w t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
      φ (x,t.val) * h (s t x)) :
    v =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] fun t => w (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t) := by
  let shift := PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime (H := T) a
  let mp : MeasurePreserving shift (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) :=
    ⟨(PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_shiftTime a).measurable,
      PParabolic.Equation.Internal.Reception.TimeTranslation.map_shiftTime a⟩
  filter_upwards [hv,mp.quasiMeasurePreserving.ae hw] with t ht ht'
  apply PParabolic.FunctionSpaces.Internal.sourceMixedInclusion_injective p hD
  apply Lp.ext
  filter_upwards [ht,ht'] with x hx hx'
  change ((v t).val.snd : PParabolic.Space n → ℝ) x = ((w (shift t)).val.snd : PParabolic.Space n → ℝ) x
  rw [hx,hx']
  rfl
end Wiener.Resolutivity.Dirichlet
end
