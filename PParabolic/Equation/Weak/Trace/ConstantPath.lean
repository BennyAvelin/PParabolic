/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.EvolutionSpaces
public import PParabolic.Analysis.API.ExponentGuards
import PParabolic.FunctionSpaces.TimeDependent.AffineTimeDerivative
import Mathlib.Tactic.NormNum

/-! The constant H path has zero distributional time derivative. -/

public section
noncomputable section
open MeasureTheory
namespace PParabolic.FunctionSpaces.Evolution

/-- A constant H path has zero distributional derivative. This adapter uses
the canonical affine path and its distributional derivative. -/
theorem hasDistributionalTimeDerivative_const
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {b T : ℝ} (hp : PParabolic.IsEnergyExponent n p) (hbt : b < T)
    (c : PParabolic.FunctionSpaces.ValueLp D) :
    PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
      hn p ho hb ((PParabolic.isEnergyExponent_iff n p).mp hp)
      (⟨fun _ : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => c,
        continuous_const⟩ : PParabolic.FunctionSpaces.Evolution.HPath D b T)
      (fun _ : PParabolic.FunctionSpaces.Evolution.Time b T =>
        (0 : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)) := by
  let knots : Fin (1 + 1) → PParabolic.FunctionSpaces.ValueLp D := fun _ => c
  let U := PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt
    (by norm_num : 0 < 1) knots
  let d := PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative
    hn p ho hb ((PParabolic.isEnergyExponent_iff n p).mp hp) hbt
    (by norm_num : 0 < 1) knots
  have hU : U = (⟨fun _ => c, continuous_const⟩ :
      PParabolic.FunctionSpaces.Evolution.HPath D b T) := by
    ext t
    simp [U, knots, PParabolic.FunctionSpaces.Internal.Evolution.affinePath,
      PParabolic.FunctionSpaces.Internal.Evolution.affineProfile]
  have hd : d = (fun _ => 0) := by
    funext t
    apply ContinuousLinearMap.ext
    intro η
    simp [d, PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative_apply,
      knots]
  rw [← hU, ← hd]
  exact PParabolic.FunctionSpaces.Internal.Evolution.hasDistributionalTimeDerivative_affinePath
    hn p ho hb ((PParabolic.isEnergyExponent_iff n p).mp hp) hbt
    (by norm_num : 0 < 1) knots

end PParabolic.FunctionSpaces.Evolution
end
