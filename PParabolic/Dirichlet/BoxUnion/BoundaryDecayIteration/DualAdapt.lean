/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.LocalCylinder
import PParabolic.Equation.Scaling.Reception.TimeTranslation
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
open Set Filter MeasureTheory Wiener Wiener.Evolution Wiener.LocalEnergy.Weak
open scoped Topology ENNReal ContDiff

/-- The physical-time dual derivative induces the elapsed-time path. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_dual_time_restrict {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (a T : ℝ)
    (d : ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hd : MemLp d p.dual.q (volume.restrict (Ioo a (a+T)))) :
    ∃ f0 : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD),
      MemLp f0 p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T),
        f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) = d t.val := by
  let E := StrongDual ℝ (PParabolic.MixedGraph p hD)
  let inst : NormedAddCommGroup E := inferInstance
  let f : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → E := fun t => d t.val
  have hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) := by
    exact @PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff E inst p.dual.q a (a+T) d |>.mpr hd
  let f0 : PParabolic.FunctionSpaces.Evolution.Time 0 T → E := fun t => f (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)
  have hf0 : MemLp f0 p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
    change MemLp (f ∘ PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a) p.dual.q _
    have hm : MemLp f p.dual.q ((PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T).map
        (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a)) := by
      rw [PParabolic.Equation.Internal.Reception.TimeTranslation.map_shiftTime]
      exact hf
    exact hm.comp_of_map (PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_shiftTime a).measurable.aemeasurable
  refine ⟨f0,hf0,?_⟩
  intro t
  change d (a + (t.val-a)) = d t.val
  congr 1
  linarith

/-- The physical distributional derivative identity on the subtype time carrier. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_dual_time_identity {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (a T : ℝ) (w : ℝ → PParabolic.MixedGraph p hD)
    (d : ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (f0 : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hpoint : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T),
      f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) = d t.val)
    (hderiv : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a (a+T) →
      (∫ t in Ioo a (a+T), inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t) =
        -(∫ t in Ioo a (a+T), d t v * φ t)) :
    ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a (a+T) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T),
        f0 (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T),
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t.val)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) *
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) := by
  intro v φ hφ hcompact hsupport
  calc
    _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T), d t.val v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T) := by
      apply integral_congr_ae
      filter_upwards with t
      rw [hpoint t]
    _ = ∫ t in Ioo a (a+T), d t v * φ t := PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (b := a) (T := a+T) (fun t => d t v * φ t)
    _ = -(∫ t in Ioo a (a+T), inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t) := by
      have h := hderiv v φ hφ hcompact hsupport
      linarith
    _ = _ := by
      congr 1
      exact (PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (b := a) (T := a+T)
        (fun t => inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t)).symm
end Wiener.Resolutivity.Dirichlet
