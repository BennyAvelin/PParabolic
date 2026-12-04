/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Mass.Endpoint
public import PParabolic.FunctionSpaces.Sobolev.Replacement.FullDifference
public import PParabolic.Equation.Weak.ForcedEnergyEquation
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
public import PParabolic.Equation.Evolution.MonotonicityPairings
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Original zero-Dirichlet witnesses retain their full Sobolev meaning. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Evolution

/-- Forgetting zero trace retains the actual spatial classes, Bochner profile,
H sharing, weak derivative and homogeneous equation. No estimate is added. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_full_witness
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp (fun _ _ _ => 0) u z d) :
    PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u
      (fun τ => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z τ)) d ∧
    PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0)
      (fun τ => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z τ)) d := by
  constructor
  · refine ⟨PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap.comp_memLp' h.1,h.2.1,?_,h.2.2.2.1⟩
    filter_upwards [h.2.2.1] with τ hτ
    rw [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_fst]
    exact ((z τ).toValueLp_ae hp).symm.trans (by rw [hτ])
  · filter_upwards [h.2.2.2.2] with τ hτ
    intro v
    simpa only [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd,zero_mul] using hτ v

/-- Original PDE data produce the fixed-test endpoint balance without asking
for profiles or a flux identity from the consumer. -/
private theorem mass_solution_fixed_test_balance
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {u0 : PParabolic.FunctionSpaces.ValueLp D} {u : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    (h : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt u0 (fun _ _ _ => 0) u)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z τ)) hp) = u.interior τ) ∧
      Integrable (fun τ => ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z τ).gradientLp x))
        (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        inner ℝ (u s) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) - inner ℝ (u t) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) =
          ∫ τ, ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z τ).gradientLp x))
            (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  obtain ⟨z,d,hw⟩ := h.2
  obtain ⟨hi,hbalance⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_fixed_test_balance hp hbt hw v
  exact ⟨z,hw.1,hw.2.2.1,hi,hbalance⟩

end Wiener.LocalEnergy.Singular
