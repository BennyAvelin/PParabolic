/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.ActualTruncation
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Wiener.Necessity
open Evolution
/-- Original forced data bound the actual clipped primitive at EVERY closed
time by k times the TOTAL original source mass. The initial and final
primitive terms and restriction of the original forcing are handled inside. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_forced_difference_clipped_primitive_bound {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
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
    (heqv : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) zv dv) (k : ℝ) (hk : 0 ≤ k) :
    ∃ threshold : PParabolic.FunctionSpaces.ValueLp D,
      (threshold : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => k) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
        (1/2:ℝ)*‖(u-v) t‖^2-PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((u-v) t) threshold ≤
          k*(∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  obtain ⟨threshold,a,z,hc,_,_,_,_,_,hiz,_,hid,hpair⟩ :=
    PParabolic.Regularity.Internal.Necessity.exists_forced_difference_truncation_pairing hn p ho hb hp hbt hu hv hl hinit hp2 f hf hf0 hequ heqv k hk
  have hcn : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ threshold x := hc.mono fun _ h => by rw [h]; exact hk
  have hinitial : (u-v) (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0 := by
    change u (PParabolic.FunctionSpaces.Evolution.initialTime hbt)-v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0
    rw [hinit,sub_self]
  have he0 : (1/2:ℝ)*‖(u-v) (PParabolic.FunctionSpaces.Evolution.initialTime hbt)‖^2-PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((u-v) (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) threshold = 0 := by
    rw [hinitial]
    exact PParabolic.Regularity.Internal.Necessity.clipped_H_primitive_zero (PParabolic.FunctionSpaces.spatialMeasure D) threshold hcn
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  have hfi := hf.integrable (show 1 ≤ (⊤ : ℝ≥0∞) from le_top)
  have hfit := hfi.integral_prod_right
  have hfn := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hf0
  have hFnonneg : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, 0 ≤ ∫ x, f (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D :=
    hfn.mono fun _ h => integral_nonneg_of_ae h
  have hle : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (du τ-dv τ) (z τ) ≤ k*(∫ x, f (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [hpair] with τ hτ
    apply hτ.2.trans
    apply sub_le_self
    apply mul_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) _)
    apply integral_nonneg
    intro x
    change 0 ≤ (if (a τ).scalarLp x ≤ k then ‖(a τ).gradientLp x‖^p.val else 0)
    split_ifs
    · exact Real.rpow_nonneg (norm_nonneg _) _
    · exact le_rfl
  refine ⟨threshold,hc,?_⟩
  intro t
  have H := hid (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t t.property.1
  rw [he0,sub_zero] at H
  rw [H]
  calc
    _ ≤ ∫ τ, k*(∫ x, f (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t :=
      integral_mono_ae (hiz.mono_measure Measure.restrict_le_self)
        ((hfit.const_mul k).mono_measure Measure.restrict_le_self)
        (hle.filter_mono (ae_mono Measure.restrict_le_self))
    _ = k*(∫ τ, (∫ x, f (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) := integral_const_mul _ _
    _ ≤ k*(∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, f (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
      mul_le_mul_of_nonneg_left (integral_mono_measure Measure.restrict_le_self hFnonneg hfit) hk
    _ = _ := by rw [← integral_prod_symm _ hfi]; rfl
end Wiener.Necessity
