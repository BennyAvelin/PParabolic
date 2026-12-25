/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.TruncatedTime
public import PParabolic.Regularity.Degenerate.ForcedFlux.ClippedPrimitive
public import PParabolic.Regularity.Degenerate.ForcedFlux.SpatialTruncation
public import PParabolic.Equation.Weak.Basic.Profiles
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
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
/-- Original forced and homogeneous full-energy witnesses construct the actual
clipped test, its closed-time primitive and its forced sharp level pairing. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_forced_difference_truncation_pairing {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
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
    ∃ threshold : PParabolic.FunctionSpaces.ValueLp D, ∃ a z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (threshold : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => k) ∧
      MemLp a p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧ MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (a t)) hp) = u.interior t-v.interior t) ∧
      (∀ t, (z t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => min ((a t).scalarLp x) k) ∧
      (∀ t, (z t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        (a t).gradientLp x-PParabolic.FunctionSpaces.SobolevTruncation.levelGradient k ((a t).scalarLp : PParabolic.Space n → ℝ) ((a t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) x) ∧
      Integrable (fun t => (du t-dv t) (z t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      0 ≤ (∫ t, (du t-dv t) (z t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        ((1/2:ℝ)*‖(u-v) t‖^2-PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((u-v) t) threshold)-
        ((1/2:ℝ)*‖(u-v) s‖^2-PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((u-v) s) threshold) =
          ∫ τ, (du τ-dv τ) (z τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t ) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        Integrable (fun x => if (a t).scalarLp x ≤ k then ‖(a t).gradientLp x‖^p.val else 0) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
        (du t-dv t) (z t) ≤ k*(∫ x, f (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D)-(2:ℝ)^(2-p.val)*
          (∫ x, if (a t).scalarLp x ≤ k then ‖(a t).gradientLp x‖^p.val else 0 ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
  obtain ⟨threshold,a,z,hc,ha,hz,hJ,hzv,hzg,hiz,hid⟩ :=
    PParabolic.Regularity.Internal.Necessity.exists_difference_truncated_time_identity hn p ho hb hp hbt hu hv hl k hk
  have hcn : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ threshold x := hc.mono fun _ h => by rw [h]; exact hk
  have hfull : PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    have hs : PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = univ := by
      ext t
      exact iff_true_intro ⟨t.property.1,t.property.2.le⟩
    change (PParabolic.FunctionSpaces.Evolution.timeMeasure b T).restrict _ = _
    rw [hs,Measure.restrict_univ]
  have hinitial : (u-v) (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0 := by
    change u (PParabolic.FunctionSpaces.Evolution.initialTime hbt)-v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0
    rw [hinit,sub_self]
  have he0 : (1/2:ℝ)*‖(u-v) (PParabolic.FunctionSpaces.Evolution.initialTime hbt)‖^2-PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((u-v) (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) threshold = 0 := by
    rw [hinitial]
    exact PParabolic.Regularity.Internal.Necessity.clipped_H_primitive_zero (PParabolic.FunctionSpaces.spatialMeasure D) threshold hcn
  have hnnpair : 0 ≤ (∫ t, (du t-dv t) (z t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    have he := hid (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) hbt.le
    rw [hfull,he0,sub_zero] at he
    rw [← he]
    exact PParabolic.Regularity.Internal.Necessity.clipped_H_primitive_nonneg (PParabolic.FunctionSpaces.spatialMeasure D) threshold hcn _
  refine ⟨threshold,a,z,hc,ha,hz,hJ,hzv,hzg,hiz,hnnpair,hid,?_⟩
  have hgrad := hu.ae_sobolev_difference hp hv hJ
  have hfm := hf.aestronglyMeasurable.prodMk_right
  have hfb := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections (ae_le_lpNorm_exponent_top hf)
  have hfn := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hf0
  have hmix := PParabolic.Regularity.Internal.Necessity.ae_forced_mixed_equation hn p ho hb hp zu zv du dv f hequ heqv
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  filter_upwards [hgrad,hfm,hfb,hfn,hmix] with t ht hft hfbt hfnt hm
  have hga : (a t).gradientLp = (zu t).val.snd-(zv t).val.snd := congrArg (fun z : PParabolic.Sobolev p ho => z.val.snd) ht
  have hag : ((a t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => (zu t).val.snd x-(zv t).val.snd x := by
    rw [hga]
    exact Lp.coeFn_sub _ _
  exact PParabolic.Regularity.Internal.Necessity.spatial_forced_truncation_pairing hn p hp2 ho hb hp (zu t) (zv t) (a t) (z t)
    (du t-dv t) (fun x => f (x,t)) (MemLp.of_bound hft _ hfbt) hfnt k hag (hzv t) (hzg t) (hm (z t))
end Wiener.Necessity
