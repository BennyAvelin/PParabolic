/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.IterationTimeIdentities
public import PParabolic.Equation.Weak.Basic.MeasureAdapters
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open MeasureTheory Set Wiener Wiener.Evolution Wiener.LocalEnergy.Weak

/-- Transport the literal local-budget integral to the iteration time carrier. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_tail_iteration_mass_transport {n : ℕ} (D : Set (PParabolic.Space n))
    (hD : MeasurableSet D) (j : ℤ) (f g : PParabolic.Space n × ℝ → ℝ) (M : ℝ)
    (hfg : ∀ z ∈ D ×ˢ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime j) (-2*PParabolic.Capacity.Necessity.dyadicTime j), f z = g z)
    (hbudget : (∫ z in D ×ˢ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime j) (-2*PParabolic.Capacity.Necessity.dyadicTime j),
      g z ∂(volume.prod volume)) ≤ M) :
    (∫ y, f (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D (PParabolic.Boundary.Necessity.iterationTime (j-1))
      (PParabolic.Boundary.Necessity.iterationTime (j-1) + 2*PParabolic.Capacity.Necessity.dyadicTime j)) ≤ M := by
  have ht : PParabolic.Boundary.Necessity.iterationTime (j-1) = -4*PParabolic.Capacity.Necessity.dyadicTime j := (PParabolic.Boundary.Internal.Necessity.iteration_time_identities j).1
  have ht' : PParabolic.Boundary.Necessity.iterationTime (j-1) + 2*PParabolic.Capacity.Necessity.dyadicTime j = -2*PParabolic.Capacity.Necessity.dyadicTime j := by rw [ht]; ring
  rw [ht',ht,PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure]
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (-4*PParabolic.Capacity.Necessity.dyadicTime j) (-2*PParabolic.Capacity.Necessity.dyadicTime j) =
      (volume.prod volume).restrict (D ×ˢ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime j) (-2*PParabolic.Capacity.Necessity.dyadicTime j)) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
  rw [hμ]
  calc
    (∫ z in D ×ˢ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime j) (-2*PParabolic.Capacity.Necessity.dyadicTime j), f z ∂(volume.prod volume)) =
        ∫ z in D ×ˢ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime j) (-2*PParabolic.Capacity.Necessity.dyadicTime j), g z ∂(volume.prod volume) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (hD.prod measurableSet_Ioo)] with z hz
      exact hfg z hz
    _ ≤ M := hbudget
end Wiener.Necessity
end
