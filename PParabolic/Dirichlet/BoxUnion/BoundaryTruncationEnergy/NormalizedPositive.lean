/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.ShiftedEndpoint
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

/-- The source positive-part graph is the positive part of the SAME continuous
correction-plus-lift path after normalization of time. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_normalized_positive_graph {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a T : ℝ}
    (u : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.MixedGraph p hD)
    (U L : PParabolic.FunctionSpaces.Evolution.HPath D a (a+T))
    (hUrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)] U.interior)
    (q : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.MixedGraph p hD)
    (hqmem : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)))
    (hq : ∀ t, (q t).val.snd = Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) + L.interior t)) :
    let shiftC := PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime (H := T) a
    let shiftT := PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime (H := T) a
    let Z0 : PParabolic.FunctionSpaces.Evolution.HPath D 0 T :=
      ⟨fun t => (U+L) (shiftC t), (U+L).continuous.comp
        ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩
    let q0 := fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => q (shiftT t)
    MemLp q0 p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ∧
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T, (q0 t).val.snd = Lp.posPart (Z0.interior t) := by
  let shiftC := PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime (H := T) a
  let shiftT := PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime (H := T) a
  let Z0 : PParabolic.FunctionSpaces.Evolution.HPath D 0 T :=
    ⟨fun t => (U+L) (shiftC t), (U+L).continuous.comp
      ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩
  let q0 := fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => q (shiftT t)
  have hm : MemLp q0 p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
    apply MemLp.comp_of_map _ (PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_shiftTime a).measurable.aemeasurable
    rw [PParabolic.Equation.Internal.Reception.TimeTranslation.map_shiftTime]
    exact hqmem
  let mp : MeasurePreserving shiftT (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) :=
    ⟨(PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_shiftTime a).measurable,
      PParabolic.Equation.Internal.Reception.TimeTranslation.map_shiftTime a⟩
  refine ⟨hm,?_⟩
  filter_upwards [mp.quasiMeasurePreserving.ae hUrep] with t ht
  have htime : shiftC (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) = PParabolic.FunctionSpaces.Evolution.Time.toClosed (shiftT t) := by
    apply Subtype.ext
    rfl
  change (q (shiftT t)).val.snd = Lp.posPart ((U+L) (shiftC (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
  rw [htime]
  calc
    (q (shiftT t)).val.snd = Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u (shiftT t)) + L.interior (shiftT t)) := hq (shiftT t)
    _ = Lp.posPart (U.interior (shiftT t) + L.interior (shiftT t)) := by rw [ht]
    _ = _ := rfl

end Wiener.Resolutivity.Dirichlet
end
