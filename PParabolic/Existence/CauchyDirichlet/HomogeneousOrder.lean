/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.UpperComparison
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.IsEvolutionSolution
end Wiener.Evolution.IsEvolutionSolution
namespace Wiener.Evolution.IsEvolutionWitness
end Wiener.Evolution.IsEvolutionWitness
namespace Wiener.Replacement
end Wiener.Replacement


/-! Same-lateral energy comparison with ordered initial values. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Replacement
open Wiener.Evolution
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- Actual energy paths with the same lateral data retain ordered initial data
at every closed time. The positive-part test is constructed internally. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.full_energy_homogeneous_le_forced_of_initial_le
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    {v u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {zv zu : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {dv du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hv : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v zv dv)
    (hu : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u zu du)
    (heV : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) zv dv)
    (heU : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f zu du)
    (hf : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f y)
    (hl : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v u)
    (hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v t x ≤ u t x := by
  obtain ⟨w, hw, hwH, hwG⟩ := PParabolic.Existence.Internal.Replacement.exists_full_difference_positivePart hp hv hu hl
  have hpair := PParabolic.Existence.Internal.Replacement.full_difference_positivePart_pairing_nonpos hp heV heU hf hwH hwG
  obtain ⟨_, hE⟩ := PParabolic.FunctionSpaces.Internal.Evolution.positivePartEnergy_time_identity hp hbt (v - u) 0
    (hv.2.1.sub hu.2.1) hw
    (hv.2.2.2.sub hp hu.2.2.2 hv.2.1 hu.2.1) hwH
  have hzE : PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((v - u) (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) 0 = 0 := by
    apply (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mpr
    filter_upwards [hi, Lp.coeFn_sub (v (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt)),
      Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hs hz
    change (v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) - u (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) x ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x
    rw [hs, hz]
    exact sub_nonpos.mpr hx
  intro t
  have hEt := hE (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t t.property.1
  rw [hzE, sub_zero] at hEt
  have hI : (∫ τ, (dv τ - du τ) (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) ≤ 0 :=
    integral_nonpos_of_ae (hpair.filter_mono (ae_mono Measure.restrict_le_self))
  have he0 := le_antisymm (hEt.trans_le hI)
    (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_nonneg ((v - u) t) 0)
  have ho := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mp he0
  filter_upwards [ho, Lp.coeFn_sub (v t) (u t),
    Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hsub hzero
  change (v t - u t) x ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x at hx
  rw [hsub, hzero] at hx
  exact sub_nonpos.mp hx


end Wiener.Replacement

namespace Wiener.Evolution
open Wiener.Replacement
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- The zero-trace energy witness is in the full Sobolev energy class,
with its actual scalar and gradient classes unchanged. -/
theorem _root_.PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness.toFullEnergyWitness
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u z d) :
    PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u
      (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)) d := by
  refine ⟨(PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (hn := hn) (p := p)
    (ho := ho) (hb := hb)).comp_memLp' h.1, h.2.1, ?_, h.2.2.2.1⟩
  filter_upwards [h.2.2.1] with t ht
  exact ((z t).toValueLp_ae hp).symm.trans (by rw [ht])

/-- Homogeneous zero-Dirichlet solutions preserve the order of their actual
initial L2 values at every time, including both endpoints. -/
theorem _root_.PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.le_of_initial_le
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {v0 u0 : PParabolic.FunctionSpaces.ValueLp D} {v u : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    (hv : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt v0 (fun _ _ _ => 0) v)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt u0 (fun _ _ _ => 0) u)
    (hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v0 x ≤ u0 x) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v t x ≤ u t x := by
  obtain ⟨hvi, zv, dv, hvw⟩ := hv
  obtain ⟨hui, zu, du, huw⟩ := hu
  have hl : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v u := by
    refine ⟨fun t => zv t - zu t, hvw.1.sub huw.1, ?_⟩
    filter_upwards [hvw.2.2.1, huw.2.2.1] with t ht hs
    rw [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_sub, ht, hs]
  have heV : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0)
      (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zv t)) dv := by
    filter_upwards [hvw.2.2.2.2] with t ht
    intro w
    simpa only [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using ht w
  have heU : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0)
      (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zu t)) du := by
    filter_upwards [huw.2.2.2.2] with t ht
    intro w
    simpa only [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using ht w
  apply PParabolic.Existence.Internal.Replacement.full_energy_homogeneous_le_forced_of_initial_le hp hbt
    (hvw.toFullEnergyWitness hp) (huw.toFullEnergyWitness hp) heV heU
    (Eventually.of_forall fun _ => le_rfl) hl
  simpa only [hvi, hui] using hi

end Wiener.Evolution
