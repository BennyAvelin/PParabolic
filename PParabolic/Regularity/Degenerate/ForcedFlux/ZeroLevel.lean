/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.TruncationEnergy
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Necessity
open Evolution
/-- The zero-level case of the ACTUAL forced truncation test proves the
original gradient difference vanishes on the zero value set. No locality or
zero-set-gradient conclusion is supplied as an additional premise. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.forced_difference_gradient_zero_on_zero_level {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ} (hbt : b < T)
    {u v : PParabolic.FunctionSpaces.Evolution.HPath D b T} {zu zv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {du dv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hu : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u zu du)
    (hv : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v zv dv)
    (hl : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v u)
    (hinit : v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u (PParabolic.FunctionSpaces.Evolution.initialTime hbt))
    (hp2 : 2 < p.val) (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hf : MemLp f ⊤ (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hf0 : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f y)
    (hequ : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f zu du)
    (heqv : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) zv dv)
    (A V : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hrawA : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T A Gu)
    (hrawV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V Gv)
    (hsA : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => A (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((zu t).val.fst : PParabolic.Space n → ℝ) ∧
      (fun x => Gu (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((zu t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
    (hsV : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((zv t).val.fst : PParabolic.Space n → ℝ) ∧
      (fun x => Gv (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((zv t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) :
    ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      A y-V y = 0 → Gu y-Gv y = 0 := by
  obtain ⟨hi,H⟩ := PParabolic.Regularity.Internal.Necessity.forced_difference_truncation_energy hn p ho hb hp hbt hu hv hl hinit hp2 f hf hf0 hequ heqv 0 le_rfl A V Gu Gv hrawA hrawV hsA hsV
  simp only [mul_zero,zero_mul] at H
  have hn : ∀ᵐ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤
      (if A (y.1,y.2.val)-V (y.1,y.2.val) ≤ 0 then ‖Gu (y.1,y.2.val)-Gv (y.1,y.2.val)‖^p.val else 0) := by
    filter_upwards [] with y
    split_ifs
    · exact Real.rpow_nonneg (norm_nonneg _) _
    · exact le_rfl
  have hzI := le_antisymm H (integral_nonneg_of_ae hn)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hzI
  apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp
  filter_upwards [hz] with y hy hw
  change (if A (y.1,y.2.val)-V (y.1,y.2.val) ≤ 0 then ‖Gu (y.1,y.2.val)-Gv (y.1,y.2.val)‖^p.val else 0) = 0 at hy
  rw [if_pos (le_of_eq hw)] at hy
  exact norm_eq_zero.mp ((Real.rpow_eq_zero_iff_of_nonneg (norm_nonneg _)).mp hy).1
end Wiener.Necessity
