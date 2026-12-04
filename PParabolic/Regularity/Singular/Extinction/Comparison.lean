/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Comparison.OrderedLateral
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Energy comparison against a full Sobolev supersolution with nonnegative forcing.
The positive-part test comes from the proved order ideal. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution Wiener.Replacement
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.zeroDirichlet_le_full_forced_of_initial_le
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    {v u : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    {zv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {zu : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {dv du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hv : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp (fun _ _ _ => 0) v zv dv)
    (hu : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u zu du)
    (heU : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f zu du)
    (hf : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f y)
    (hun : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u.interior t x)
    (hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v t x ≤ u t x := by
  obtain ⟨w, hw, hwH, hwG⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_zeroDirichlet_full_positivePart hp hv hu hun
  have heV : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0)
      (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zv t)) dv := by
    filter_upwards [hv.2.2.2.2] with t ht
    intro a
    simpa only [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using ht a
  have hpair := PParabolic.Existence.Internal.Replacement.full_difference_positivePart_pairing_nonpos hp heV heU
    hf hwH hwG
  obtain ⟨_, hE⟩ := PParabolic.FunctionSpaces.Internal.Evolution.positivePartEnergy_time_identity hp hbt (v - u) 0
    (hv.2.1.sub hu.2.1) hw
    (hv.2.2.2.1.sub hp hu.2.2.2 hv.2.1 hu.2.1) hwH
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

end Wiener.LocalEnergy.Singular
