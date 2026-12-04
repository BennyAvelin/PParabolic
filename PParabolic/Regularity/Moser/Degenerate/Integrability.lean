/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Power.BallCaccioppoli
public import PParabolic.Regularity.Power.LocalTests
public import PParabolic.Regularity.Power.SteklovPower
public import PParabolic.Regularity.Power.TimeCutoffFamily
public import PParabolic.Regularity.Power.SteklovPassage
public import PParabolic.Analysis.Geometry.EuclideanBall
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Degenerate
end Wiener.LocalEnergy.Moser.Degenerate


/-! Real integral membership on the full outer cylinders, including Q_1. -/

public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace Wiener.LocalEnergy.Moser.Degenerate

/-- Boundedness above and the positive state lower bound make every real
power integrable on a finite measure space. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.integrable_bounded_power {X : Type*} [MeasurableSpace X]
    {mu : Measure X} [IsFiniteMeasure mu] {v : X → ℝ} {M : ℝ}
    (hv : AEStronglyMeasurable v mu)
    (hrange : ∀ᵐ y ∂mu, 1 ≤ v y ∧ v y ≤ M) (q : ℝ) :
    Integrable (fun y => v y ^ q) mu := by
  apply memLp_one_iff_integrable.mp
  apply MemLp.of_bound
    (PParabolic.Regularity.Internal.LocalEnergy.Power.aestronglyMeasurable_rpow_of_one_le hv (hrange.mono (fun _ hy => hy.1)) q)
    (max 1 (M ^ q))
  exact hrange.mono (fun _ hy => PParabolic.Regularity.Internal.LocalEnergy.Power.rpow_bound_of_one_le hy.1 hy.2)

/-- The original local source supplies measurable powers on the full physical
outer cylinder too; no global gradient energy at its boundary is required. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.source_power_integrable {n : ℕ} {p : PParabolic.Exponent}
    {v : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} {M : ℝ}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p (PParabolic.euclideanBall 2) 0 1 v g)
    (hrange : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 2) 0 1,
      1 ≤ v y ∧ v y ≤ M) {r : ℝ} (hr : r ≤ 1) (q : ℝ) :
    Integrable (fun y => v y ^ q)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (1+r)) ((1-r)/2) 1) := by
  let mu : Measure (PParabolic.Space n) := volume.restrict (PParabolic.euclideanBall (1+r))
  let nu : Measure ℝ := volume.restrict (Ioo ((1-r)/2) 1)
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) (1+r)).measure_lt_top.ne
  let : IsFiniteMeasure nu := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hmu : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (n := n) (PParabolic.euclideanBall (1+r)) ((1-r)/2) 1 ≤
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 2) 0 1 := by
    apply PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono
    · intro x hx
      change PParabolic.spatialLength x < 2
      exact lt_of_lt_of_le (show PParabolic.spatialLength x < 1+r from hx) (by linarith only [hr])
    · intro t ht
      exact ⟨lt_of_le_of_lt (by linarith only [hr]) ht.1, ht.2⟩
  exact PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.integrable_bounded_power (mu := mu.prod nu)
    (h.value_aestronglyMeasurable.mono_measure hmu) (ae_mono hmu hrange) q

end Wiener.LocalEnergy.Moser.Degenerate
