/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.CapMass
public import PParabolic.Regularity.Degenerate.ForcedFlux.ParabolicMoment
public import PParabolic.Regularity.Degenerate.ForcedFlux.CapTrace
public import PParabolic.Regularity.Degenerate.ForcedFlux.RawMass
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
namespace Wiener.Necessity
open Evolution
/-- The actual source PDE and trace data give the capped parabolic moment.
The mass bound and capped Sobolev test are constructed, not assumed. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_actual_forced_cap_moment_constant (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp2 : 2 < p.val) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (b T : ℝ) (hbt : b < T)
    (u v : PParabolic.FunctionSpaces.Evolution.HPath D b T) (zu zv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (du dv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
    PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u zu du →
    PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v zv dv →
    PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v u → v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) →
    ∀ (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ), MemLp f ⊤ (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →
    (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f y) →
    PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f zu du →
    PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) zv dv →
    ∀ (A V : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => A (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((zu t).val.fst : PParabolic.Space n → ℝ) ∧
      (fun x => Gu (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((zu t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) →
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((zv t).val.fst : PParabolic.Space n → ℝ) ∧
      (fun x => Gv (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((zv t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) →
    (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ A y-V y) →
    ∀ (k : ℝ), 0 ≤ k →
    (∫⁻ t, ∫⁻ x, ‖min (A (x,t)-V (x,t)) k‖ₑ^(p.val+p.val/(n:ℝ))
      ∂PParabolic.FunctionSpaces.spatialMeasure D ∂volume.restrict (Ioo b T)) ≤
    (C:ℝ≥0∞)*(ENNReal.ofReal (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))^(p.val/(n:ℝ))*
    (∫⁻ t, ∫⁻ x, ‖if A (x,t)-V (x,t) ≤ k then Gu (x,t)-Gv (x,t) else 0‖ₑ^p.val
      ∂PParabolic.FunctionSpaces.spatialMeasure D ∂volume.restrict (Ioo b T)) := by
  obtain ⟨C,hC,H⟩ := PParabolic.Regularity.Internal.Necessity.exists_forced_parabolic_moment_constant n hn p hp2
  refine ⟨C,hC,?_⟩
  intro D ho hb hp b T hbt u v zu zv du dv hu hv hl hinit f hf hf0 hequ heqv A V Gu Gv hsA hsV hnraw k hk
  have hAu : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => A (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) := by
    filter_upwards [hsA,hu.2.2.1] with t ht hP
    exact ht.1.trans hP
  have hVv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ) := by
    filter_upwards [hsV,hv.2.2.1] with t ht hP
    exact ht.1.trans hP
  have hm := PParabolic.Regularity.Internal.Necessity.forced_raw_difference_mass_bound hn p ho hb hp hbt hu hv hl hinit hp2 f hf hf0 hequ heqv A V hAu hVv
  have hns : ∀ᵐ t ∂volume.restrict (Ioo b T), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ A (x,t)-V (x,t) := by
    exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hnraw)
  apply H D ho hb (volume.restrict (Ioo b T)) k
    (fun t x => min (A (x,t)-V (x,t)) k)
    (fun t x => if A (x,t)-V (x,t) ≤ k then Gu (x,t)-Gv (x,t) else 0)
    (ENNReal.ofReal (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) ENNReal.ofReal_ne_top
  · exact PParabolic.Regularity.Internal.Necessity.raw_capped_difference_zero_trace hn p ho hb hp hbt hu hv hl k hk A V Gu Gv hsA hsV
  · filter_upwards [hns] with t ht
    filter_upwards [ht] with x hx
    exact ⟨le_min hx hk,min_le_right _ _⟩
  · filter_upwards [hm,hns] with t ht hnt
    exact (PParabolic.Regularity.Internal.Necessity.capped_slice_mass (PParabolic.FunctionSpaces.spatialMeasure D) (fun x => A (x,t)-V (x,t)) ht.1 hnt k hk _ ht.2).2
end Wiener.Necessity
