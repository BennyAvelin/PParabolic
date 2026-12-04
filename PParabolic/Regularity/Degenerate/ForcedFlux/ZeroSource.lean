/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.ZeroLevel
public import PParabolic.Regularity.Degenerate.ForcedFlux.RawMass
public import PParabolic.Regularity.Degenerate.ForcedFlux.LowDistribution
public import PParabolic.Equation.Weak.Trace.LocalPath
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Necessity
open Evolution
/-- The zero ORIGINAL source mass endpoint has identical actual gradients.
Mass contraction, actual membership and the zero-level truncation result
are consumed internally; no zero-gradient or mass estimate is a premise. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.forced_difference_zero_source_gradient {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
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
      (fun x => Gv (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((zv t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
    (hnw : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ A y-V y) :
    (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) = 0 →
      ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, Gu y=Gv y := by
  intro hM
  have hAu : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => A (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) := by
    filter_upwards [hsA,hu.2.2.1] with t ht hP
    exact ht.1.trans hP
  have hVv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ) := by
    filter_upwards [hsV,hv.2.2.1] with t ht hP
    exact ht.1.trans hP
  have hmass := PParabolic.Regularity.Internal.Necessity.forced_raw_difference_mass_bound hn p ho hb hp hbt hu hv hl hinit hp2 f hf hf0 hequ heqv A V hAu hVv
  have hmassT := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hmass
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  have hi : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => A (y.1,y.2.val)-V (y.1,y.2.val)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    have hh := ((PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hrawA.value_memLp).sub
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hrawV.value_memLp)).integrable p.q_one_lt.le
    have he : ((fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => A (y.1,y.2.val))-(fun y => V (y.1,y.2.val))) =
        (fun y => A (y.1,y.2.val)-V (y.1,y.2.val)) := by funext y; rfl
    rw [he] at hh
    exact hh
  have hnraw : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ A (y.1,y.2.val)-V (y.1,y.2.val) := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr hnw
  have H := (PParabolic.Regularity.Internal.Necessity.low_level_distribution_of_slice_mass (PParabolic.FunctionSpaces.spatialMeasure D) hbt
    (fun y => A (y.1,y.2.val)-V (y.1,y.2.val)) hi hnraw 0 (by
      filter_upwards [hmassT] with t ht
      simpa only [hM] using ht.2)).1
  simp only [mul_zero] at H
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnraw hi).mp (le_antisymm H (integral_nonneg_of_ae hnraw))
  have hzraw : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, A y-V y=0 := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp hz
  have hzg := PParabolic.Regularity.Internal.Necessity.forced_difference_gradient_zero_on_zero_level hn p ho hb hp hbt hu hv hl hinit hp2 f hf hf0 hequ heqv A V Gu Gv hrawA hrawV hsA hsV
  filter_upwards [hzraw,hzg] with y hy hgy
  exact sub_eq_zero.mp (hgy hy)
end Wiener.Necessity
