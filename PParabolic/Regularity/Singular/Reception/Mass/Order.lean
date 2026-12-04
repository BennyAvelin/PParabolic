/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.HomogeneousOrder
public import PParabolic.Regularity.Upper.Energy.RawProfiles
namespace Wiener
end Wiener
namespace Wiener.Reception
end Wiener.Reception
namespace Wiener.Reception.Singular
end Wiener.Reception.Singular


/-! Comparison of homogeneous and forced solutions on the same domain, and
identification of their representatives. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Reception.Singular
open Evolution Replacement

theorem _root_.PParabolic.Regularity.Internal.Reception.Singular.homogeneous_le_forced {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hbt : b < T)
    {f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} {v0 u0 : PParabolic.FunctionSpaces.ValueLp D} {v u : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    (hv : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt v0 (fun _ _ _ => 0) v)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt u0 (fun x t _ => f (x,t)) u)
    (hf : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f y)
    (hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v0 x ≤ u0 x) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v t x ≤ u t x := by
  obtain ⟨hvi,zv,dv,hvw⟩ := hv
  obtain ⟨hui,zu,du,huw⟩ := hu
  have hl : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v u := by
    refine ⟨fun t => zv t - zu t,hvw.1.sub huw.1,?_⟩
    filter_upwards [hvw.2.2.1,huw.2.2.1] with t ht hs
    rw [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_sub,ht,hs]
  have heV : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0)
      (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zv t)) dv := by
    filter_upwards [hvw.2.2.2.2] with t ht
    intro w
    simpa only [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using ht w
  have heU : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f
      (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zu t)) du := by
    filter_upwards [huw.2.2.2.2] with t ht
    intro w
    simpa only [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using ht w
  apply PParabolic.Existence.Internal.Replacement.full_energy_homogeneous_le_forced_of_initial_le hp hbt
    (hvw.toFullEnergyWitness hp) (huw.toFullEnergyWitness hp) heV heU hf hl
  simpa only [hvi,hui] using hi

theorem _root_.PParabolic.Regularity.Internal.Reception.Singular.exists_representative_of_evolution_solution {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val} {b T : ℝ} {hbt : b < T}
    {u0 : PParabolic.FunctionSpaces.ValueLp D} {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ} {u : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt u0 g u) :
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      AEStronglyMeasurable U (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ)) := by
  obtain ⟨z,d,hw⟩ := hu.2
  have hfull := hw.toFullEnergyWitness hp
  obtain ⟨U,G,hraw,hshare⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.exists_raw_energy_of_profile ho hb
    (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)) hfull.1
  refine ⟨U,(PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.value_memLp (self := hraw)).aestronglyMeasurable,?_⟩
  filter_upwards [hshare,hfull.2.2.1] with t ht he
  exact ht.1.trans he

end Wiener.Reception.Singular
