/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates
public import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
public import PParabolic.Dirichlet.BoxUnion.LocalGradientStability.NodeDifference
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open MeasureTheory Set Wiener.Evolution Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Time translation preserves the dual increment and both endpoint pairing
limits for every family of admissible positive steps. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_translated_pairing_limits
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {D : Set (PParabolic.Space n)} {a T : ℝ} (hT : 0 < T)
    (j : V →L[ℝ] PParabolic.FunctionSpaces.ValueLp D) (Z : PParabolic.FunctionSpaces.Evolution.HPath D a (a+T))
    (p : PParabolic.Exponent) (f : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → StrongDual ℝ V)
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)))
    (hinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+T), s.val ≤ t.val →
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (Z t) - PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (Z s) =
        ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    (w : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → V) (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T))) :
    let shiftC := PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime (H := T) a
    let shiftT := PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime (H := T) a
    let Z0 : PParabolic.FunctionSpaces.Evolution.HPath D 0 T :=
      ⟨fun t => Z (shiftC t), Z.continuous.comp
        ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩
    let f0 := fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f (shiftT t)
    let w0 := fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => w (shiftT t)
    MemLp f0 p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ∧
    MemLp w0 p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ∧
    (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (Z0 t) - PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (Z0 s) =
        ∫ τ, f0 τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
    ∀ {ρ : ℝ} (hρ : 0 < ρ) {ι : Type*} {l : Filter ι} {h : ι → ℝ}
      (hh : ∀ i, 0 < h i) (hs : ∀ i, h i < ρ) (_ht : Tendsto h l (𝓝 0)),
      Tendsto (fun i => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ),
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient j Z0 hρ (hh i) (hs i) t
          (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w0 t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) l
        (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ),
          PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ f0 t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w0 t)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ))) ∧
      Tendsto (fun i => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ),
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient j Z0 hρ (hh i) (hs i) t
          (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hρ (hh i) (hs i) w0 t)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) l
        (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ),
          PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ f0 t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w0 t)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ))) := by
  let shiftC := PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime (H := T) a
  let shiftT := PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime (H := T) a
  let Z0 : PParabolic.FunctionSpaces.Evolution.HPath D 0 T :=
    ⟨fun t => Z (shiftC t), Z.continuous.comp
      ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩
  let f0 := fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f (shiftT t)
  let w0 := fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => w (shiftT t)
  have hf0 : MemLp f0 p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
    apply MemLp.comp_of_map _ (PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_shiftTime a).measurable.aemeasurable
    rw [PParabolic.Equation.Internal.Reception.TimeTranslation.map_shiftTime]
    exact hf
  have hw0 : MemLp w0 p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
    apply MemLp.comp_of_map _ (PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_shiftTime a).measurable.aemeasurable
    rw [PParabolic.Equation.Internal.Reception.TimeTranslation.map_shiftTime]
    exact hw
  have hinc0 : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (Z0 t) - PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (Z0 s) =
        ∫ τ, f0 τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
    intro s t hst
    have hp : (shiftC s).val ≤ (shiftC t).val := by
      change a + s.val ≤ a + t.val
      linarith
    have hpint : Integrable f (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (shiftC s) (shiftC t)) := by
      rw [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]
      exact (hf.integrable p.dual.q_one_lt.le).mono_measure Measure.restrict_le_self
    have hzint : Integrable f0 (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
      rw [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]
      exact (hf0.integrable p.dual.q_one_lt.le).mono_measure Measure.restrict_le_self
    ext v
    have hs := PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_orderedLift_shiftSliceIntegral (fun τ => f τ v) s t hst
    have hpv := congrArg (fun d : StrongDual ℝ V => d v) (hinc (shiftC s) (shiftC t) hp)
    rw [ContinuousLinearMap.integral_apply hpint v] at hpv
    rw [ContinuousLinearMap.integral_apply hzint v]
    change (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (Z (shiftC t)) -
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (Z (shiftC s))) v = _
    simpa only [shiftC, f0, shiftT] using hpv.trans hs
  refine ⟨hf0, hw0, hinc0, ?_⟩
  intro ρ hρ ι l h hh hs ht
  have hlim := PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient_pairing_limits hT j Z0 hf0 hinc0 hw0
    hρ hh hs ht (φ := fun _ => 1) continuous_const
  exact ⟨by simpa only [one_mul] using hlim.1,
    by simpa only [one_mul] using hlim.2.1⟩

end Wiener.Resolutivity.Dirichlet
end
