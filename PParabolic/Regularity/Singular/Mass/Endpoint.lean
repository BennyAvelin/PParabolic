/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Evolution.Equation
import PParabolic.FunctionSpaces.TimeDependent.TimeBoundaryIdentity
import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergyLimit
import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Fixed-test flux balance at every ordered pair of continuous L2 slices. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Singular
open Evolution

/-- Integrate the original homogeneous weak equation between any two closed
energy times. The original fixed test is arbitrary in the genuine Dirichlet
space; the balance has no exceptional time and requires no joint continuity. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_fixed_test_balance
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp (fun _ _ _ => 0) u z d)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    Integrable (fun τ => ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z τ).gradientLp x))
      (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
      inner ℝ (u s) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) - inner ℝ (u t) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) =
        ∫ τ, ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z τ).gradientLp x))
          (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    h.2.1.integrable p.dual.q_one_lt.le
  have hdv : Integrable (fun τ => d τ v) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hd
  have hflux : (fun τ => ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z τ).gradientLp x))
      (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] (fun τ => -d τ v) := by
    filter_upwards [h.2.2.2.2] with τ hτ
    have heq := hτ v
    simp only [zero_mul, integral_zero] at heq
    linarith only [heq]
  have hfi := hdv.neg.congr hflux.symm
  let w : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ) :=
    ⟨fun t => inner ℝ (u t) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)), u.continuous.inner continuous_const⟩
  have hprimitive := PParabolic.FunctionSpaces.Internal.Evolution.scalar_path_eq_add_bochnerPrimitive hbt w hdv
    (h.2.2.2.1 v)
  refine ⟨hfi, ?_⟩
  intro s t hst
  have hinc : w t - w s = ∫ τ, d τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
    rw [hprimitive t, hprimitive s, add_sub_add_left_eq_sub]
    exact PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_sub hbt hdv s t hst
  have hrewrite : (∫ τ, ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z τ).gradientLp x))
        (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
      -(∫ τ, d τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
    rw [← integral_neg]
    exact integral_congr_ae (hflux.filter_mono (ae_mono Measure.restrict_le_self))
  rw [hrewrite, ← hinc]
  change w s - w t = -(w t - w s)
  ring

end Wiener.LocalEnergy.Singular
