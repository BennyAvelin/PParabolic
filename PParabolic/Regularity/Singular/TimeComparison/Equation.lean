/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.TimeComparison.Derivative
public import PParabolic.Equation.Scaling.Definitions
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Actual zero-Dirichlet homogeneous energy equation under time-amplitude scaling.
The original Bochner profiles, dual derivative, and initial L² datum are retained. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {c T A : ℝ}

/-- Dilation transports every membership, the same H values, and the actual
all-test nonlinear energy equation. The balance is the literal scaling identity. -/
private theorem evolutionWitness_scaledEnergyPath
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hc : 0 < c) (hA : 0 < A)
    (hbalance : A*c = A^(p.val-1))
    {u : PParabolic.FunctionSpaces.Evolution.HPath D 0 (c*T)} {z : PParabolic.FunctionSpaces.Evolution.Time 0 (c*T) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time 0 (c*T) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hw : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp (fun _ _ _ => 0) u z d) :
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp (fun _ _ _ => 0) (PParabolic.Regularity.Internal.LocalEnergy.Singular.scaledEnergyPath hc A u)
      (fun t => A • z (PParabolic.Regularity.Internal.LocalEnergy.Singular.dilateTime hc t)) (fun t => (A*c) • d (PParabolic.Regularity.Internal.LocalEnergy.Singular.dilateTime hc t)) := by
  have hq := PParabolic.Regularity.Internal.LocalEnergy.Singular.quasiMeasurePreserving_dilateTime (T := T) hc
  refine ⟨(PParabolic.Regularity.Internal.LocalEnergy.Singular.memLp_dilateTime hc hw.1).const_smul A,
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.memLp_dilateTime hc hw.2.1).const_smul (A*c), ?_, ?_, ?_⟩
  · filter_upwards [MeasureTheory.QuasiMeasurePreserving.ae hq hw.2.2.1] with t ht
    rw [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_smul, ht]
    rfl
  · exact PParabolic.Regularity.Internal.LocalEnergy.Singular.derivative_scaledEnergyPath hp hc A
      (hw.2.1.integrable (ENNReal.one_le_ofReal.mpr (Real.HolderConjugate.conjExponent p.one_lt).symm.lt.le)) hw.2.2.2.1
  · filter_upwards [MeasureTheory.QuasiMeasurePreserving.ae hq hw.2.2.2.2] with t ht
    intro v
    have hflux : (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((A • z (PParabolic.Regularity.Internal.LocalEnergy.Singular.dilateTime hc t)).gradientLp x))
        (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        A^(p.val-1) * ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z (PParabolic.Regularity.Internal.LocalEnergy.Singular.dilateTime hc t)).gradientLp x))
          (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      rw [PParabolic.FunctionSpaces.DirichletSpace.gradientLp_smul, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul A (z (PParabolic.Regularity.Internal.LocalEnergy.Singular.dilateTime hc t)).gradientLp] with x hx
      rw [hx, Pi.smul_apply, PParabolic.Equation.Internal.LocalEnergy.Scaling.pFlux_smul_pos p hA, real_inner_smul_left]
    have heq := ht v
    simp only [zero_mul, integral_zero] at heq ⊢
    rw [smul_apply, smul_eq_mul, hflux, ← hbalance, ← mul_add, heq, mul_zero]

/-- The literal dilated path solves the original homogeneous energy equation
with the actual scaled initial datum. No auxiliary solution is chosen. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.evolutionSolution_scaledEnergyPath
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hc : 0 < c) (hT : 0 < T)
    (hA : 0 < A) (hbalance : A*c = A^(p.val-1))
    {u0 : PParabolic.FunctionSpaces.ValueLp D} {u : PParabolic.FunctionSpaces.Evolution.HPath D 0 (c*T)}
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp (mul_pos hc hT) u0 (fun _ _ _ => 0) u) :
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hT (A • u0) (fun _ _ _ => 0)
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.scaledEnergyPath hc A u) := by
  obtain ⟨hi,z,d,hw⟩ := hu
  refine ⟨?_, fun t => A • z (PParabolic.Regularity.Internal.LocalEnergy.Singular.dilateTime hc t),
    fun t => (A*c) • d (PParabolic.Regularity.Internal.LocalEnergy.Singular.dilateTime hc t),
    Wiener.LocalEnergy.Singular.evolutionWitness_scaledEnergyPath hp hc hA hbalance hw⟩
  change A • u (PParabolic.Regularity.Internal.LocalEnergy.Singular.dilateClosedTime hc (PParabolic.FunctionSpaces.Evolution.initialTime hT)) = A • u0
  have he : PParabolic.Regularity.Internal.LocalEnergy.Singular.dilateClosedTime hc (PParabolic.FunctionSpaces.Evolution.initialTime hT) = PParabolic.FunctionSpaces.Evolution.initialTime (mul_pos hc hT) :=
    Subtype.ext (mul_zero c)
  rw [he,hi]

end Wiener.LocalEnergy.Singular
