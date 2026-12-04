/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Upper.Energy.Raw
public import PParabolic.Existence.CauchyDirichlet.HomogeneousOrder
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Upper
end Wiener.LocalEnergy.Upper
namespace Wiener.LocalEnergy.Upper.Energy
end Wiener.LocalEnergy.Upper.Energy


/-! A zero-Dirichlet energy solution satisfies the corresponding raw local PDE. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Upper.Energy
open Evolution

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.exists_raw_of_evolutionWitness {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ} (hbt : b < T)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hE : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp (fun _ _ _ => 0) P z d) :
    ∃ (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D b T u g ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => g (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n)) := by
  have heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0)
      (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)) d := by
    filter_upwards [hE.2.2.2.2] with t ht
    intro v
    simpa only [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using ht v
  obtain ⟨u,g,hu,hs⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.exists_raw_of_fullEnergy hn p ho hb hp hbt P
    (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)) d
    (hE.toFullEnergyWitness hp) heq
  refine ⟨u,g,hu,?_⟩
  filter_upwards [hs] with t ht
  simpa only [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using ht

end Wiener.LocalEnergy.Upper.Energy
