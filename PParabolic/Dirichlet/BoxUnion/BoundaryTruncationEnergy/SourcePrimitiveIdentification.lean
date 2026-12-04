/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SourceEntropyGraphLimit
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

/-- On the derivative support of the fixed cutoff, the normalized path U+L
is the original correction plus F-k, for any scalar primitive. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_weighted_primitive_identification {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a T : ℝ}
    (F F₀ : PParabolic.Existence.Replacement.SmoothLifting D a (a+T)) (k : ℝ)
    (u : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.MixedGraph p hD)
    (U L : PParabolic.FunctionSpaces.Evolution.HPath D a (a+T))
    (hU : (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)] U.interior)
    (hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+T), (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => F₀.toFun (x,t.val))
    (φ : PParabolic.Space n × ℝ → ℝ)
    (hnear : ∀ z ∈ tsupport φ, z ∈ closure D ×ˢ Icc a (a+T) →
      F₀.toFun =ᶠ[𝓝 z] fun y => F.toFun y-k)
    (H : ℝ → ℝ) :
    let Z0 : PParabolic.FunctionSpaces.Evolution.HPath D 0 T :=
      ⟨fun t => (U+L) (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a t),
        (U+L).continuous.comp ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      H (Z0 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x) * fderiv ℝ φ (x,a+t.val) ((0 : PParabolic.Space n),(1 : ℝ)) =
      H ((u (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)).val.snd x + F.toFun (x,a+t.val)-k) *
        fderiv ℝ φ (x,a+t.val) ((0 : PParabolic.Space n),(1 : ℝ)) := by
  let shiftT := PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime (H := T) a
  let mp : MeasurePreserving shiftT (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) :=
    ⟨(PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_shiftTime a).measurable,
      PParabolic.Equation.Internal.Reception.TimeTranslation.map_shiftTime a⟩
  filter_upwards [mp.quasiMeasurePreserving.ae hU] with t ht
  let st := shiftT t
  have hl := hL (PParabolic.FunctionSpaces.Evolution.Time.toClosed st)
  have ha := Lp.coeFn_add (U.interior st) (L.interior st)
  have hu : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u st) = U.interior st := ht
  filter_upwards [hl,ha,ae_restrict_mem hD.measurableSet] with x hlx hax hxD
  by_cases hz : fderiv ℝ φ (x,a+t.val) ((0 : PParabolic.Space n),(1 : ℝ)) = 0
  · simp [hz]
  · have hs : (x,a+t.val) ∈ tsupport φ :=
      (tsupport_fderiv_apply_subset ℝ ((0 : PParabolic.Space n),(1 : ℝ))) (subset_tsupport _ hz)
    have ht' : a+t.val ∈ Icc a (a+T) := by
      have hv := st.property
      change a < a+t.val ∧ a+t.val < a+T at hv
      exact ⟨hv.1.le,hv.2.le⟩
    have he := (hnear (x,a+t.val) hs ⟨subset_closure hxD,ht'⟩).self_of_nhds
    have hv : ((U+L) (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) : PParabolic.FunctionSpaces.ValueLp D) x =
        (u st).val.snd x + F.toFun (x,a+t.val)-k := by
      change ((U.interior st + L.interior st : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) x = _
      rw [hax]
      change (U.interior st : PParabolic.Space n → ℝ) x + (L (PParabolic.FunctionSpaces.Evolution.Time.toClosed st) : PParabolic.FunctionSpaces.ValueLp D) x = _
      rw [← hu,hlx]
      change (u st).val.snd x + F₀.toFun (x,a+t.val) = _
      rw [he]
      ring
    change H (((U+L) (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) : PParabolic.FunctionSpaces.ValueLp D) x) * _ = _
    rw [hv]

end Wiener.Resolutivity.Dirichlet
end
