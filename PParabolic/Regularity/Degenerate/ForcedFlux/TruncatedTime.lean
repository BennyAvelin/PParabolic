/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.Replacement.FullDifference
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletTruncation
public import PParabolic.FunctionSpaces.TimeDependent.PositivePartTimeIdentity
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
public import PParabolic.Equation.Evolution.MonotonicityPairings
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

/-- Construct the actual globally zero-trace clipped difference test and its
all-closed-time primitive identity from the ORIGINAL two full-energy paths.
No nonlinear admissibility or time identity is supplied as a premise. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_difference_truncated_time_identity {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ} (hbt : b < T)
    {u v : PParabolic.FunctionSpaces.Evolution.HPath D b T} {zu zv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {du dv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hu : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u zu du)
    (hv : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v zv dv)
    (hl : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v u) (k : ℝ) (hk : 0 ≤ k) :
    ∃ threshold : PParabolic.FunctionSpaces.ValueLp D, ∃ a z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (threshold : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => k) ∧
      MemLp a p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧ MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (a t)) hp) = u.interior t-v.interior t) ∧
      (∀ t, (z t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => min ((a t).scalarLp x) k) ∧
      (∀ t, (z t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        (a t).gradientLp x-PParabolic.FunctionSpaces.SobolevTruncation.levelGradient k ((a t).scalarLp : PParabolic.Space n → ℝ) ((a t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) x) ∧
      Integrable (fun t => (du t-dv t) (z t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        ((1/2:ℝ)*‖(u-v) t‖^2-PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((u-v) t) threshold)-
        ((1/2:ℝ)*‖(u-v) s‖^2-PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((u-v) s) threshold) =
          ∫ τ, (du τ-dv τ) (z τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  obtain ⟨a,ha,hJ⟩ := hl.symm hp
  obtain ⟨threshold,r,hc,hr,hfull⟩ := PParabolic.FunctionSpaces.DirichletSpace.exists_positivePart_memLp a ha hk
  let z := fun t => a t-r t
  have hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (r t)) hp) = Lp.posPart ((u-v).interior t-threshold) := by
    filter_upwards [hJ] with t ht
    rw [(hfull t).2.2.2 hp |>.1,ht]
    rfl
  have hdiff := hu.2.2.2.sub hp hv.2.2.2 hu.2.1 hv.2.1
  have hpos := PParabolic.FunctionSpaces.Internal.Evolution.positivePartEnergy_time_identity hp hbt (u-v) threshold
    (hu.2.1.sub hv.2.1) hr hdiff hshared
  have hquad := hu.difference_energy_identity hp hbt hv ha hJ
  have hiz : Integrable (fun t => (du t-dv t) (z t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    have he : (fun t => (du t-dv t) (z t)) = fun t => (du t-dv t) (a t)-(du t-dv t) (r t) := by
      funext t
      exact map_sub (du t-dv t) _ _
    rw [he]
    exact hquad.1.sub hpos.1
  refine ⟨threshold,a,z,hc,ha,ha.sub hr,hJ,?_,?_,hiz,?_⟩
  · intro t
    filter_upwards [Lp.coeFn_sub (a t).scalarLp (r t).scalarLp,(hfull t).1] with x hx hrx
    change ((a t).scalarLp-(r t).scalarLp) x = _
    rw [hx,Pi.sub_apply,hrx]
    by_cases h : (a t).scalarLp x ≤ k
    · rw [max_eq_right (sub_nonpos.mpr h),sub_zero,min_eq_left h]
    · rw [max_eq_left (by linarith : 0 ≤ (a t).scalarLp x-k),min_eq_right (by linarith : k ≤ (a t).scalarLp x)]
      ring
  · intro t
    filter_upwards [Lp.coeFn_sub (a t).gradientLp (r t).gradientLp,(hfull t).2.1] with x hx hrx
    change ((a t).gradientLp-(r t).gradientLp) x = _
    rw [hx,Pi.sub_apply,hrx]
  · intro s t hst
    have Hq := hquad.2 s t hst
    have Hp := hpos.2 s t hst
    change PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((u-v) t) threshold-PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((u-v) s) threshold = ∫ τ, (du τ-dv τ) (r τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t at Hp
    have he : (fun τ => (du τ-dv τ) (z τ)) = fun τ => (du τ-dv τ) (a τ)-(du τ-dv τ) (r τ) := by
      funext τ
      exact map_sub (du τ-dv τ) _ _
    have hia : Integrable (fun τ => (du τ-dv τ) (a τ)) (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := hquad.1.mono_measure Measure.restrict_le_self
    have hir : Integrable (fun τ => (du τ-dv τ) (r τ)) (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := hpos.1.mono_measure Measure.restrict_le_self
    have hsub := integral_sub hia hir
    change (∫ τ, (du τ-dv τ) (a τ)-(du τ-dv τ) (r τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) = _ at hsub
    rw [he,hsub]
    linarith only [Hq,Hp]
end Wiener.Necessity
