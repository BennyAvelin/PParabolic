/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.Basic.MeasureAdapters
public import PParabolic.Comparison.DifferenceEnergy.Energy
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Necessity

/-- The actual raw original gradients give genuine product membership of
every clipped level density before integrating the forced pairing estimate. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.raw_difference_band_integrable {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {b T : ℝ}
    (A V : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T A Gu)
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V Gv) (k : ℝ) :
    Integrable (fun y => if A y-V y ≤ k then ‖Gu y-Gv y‖^p.val else 0) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
    Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => if A (y.1,y.2.val)-V (y.1,y.2.val) ≤ k then
      ‖Gu (y.1,y.2.val)-Gv (y.1,y.2.val)‖^p.val else 0) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  have hg := hu.gradient_memLp.sub hv.gradient_memLp
  have hi : Integrable (fun y => ‖Gu y-Gv y‖^p.val) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    simpa only [p.q_toReal,Pi.sub_apply] using hg.integrable_norm_rpow (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
  have hs : NullMeasurableSet {y | A y-V y ≤ k} (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    nullMeasurableSet_le (hu.value_memLp.aestronglyMeasurable.sub hv.value_memLp.aestronglyMeasurable).aemeasurable aemeasurable_const
  have hh := hi.indicator₀ hs
  have he : ({y | A y-V y ≤ k}.indicator (fun y => ‖Gu y-Gv y‖^p.val)) =
      (fun y => if A y-V y ≤ k then ‖Gu y-Gv y‖^p.val else 0) := by
    funext y
    exact Set.indicator_apply _ _ _
  rw [he] at hh
  refine ⟨hh,?_⟩
  exact memLp_one_iff_integrable.mp ((PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff
    (D := D) (b := b) (T := T) (f := fun y => if A y-V y ≤ k then ‖Gu y-Gv y‖^p.val else 0)).mpr
      (memLp_one_iff_integrable.mpr hh))
end Wiener.Necessity
