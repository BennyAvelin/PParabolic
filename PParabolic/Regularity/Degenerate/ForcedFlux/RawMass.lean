/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.MassBound
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Necessity
open Evolution
/-- The actual original raw difference has genuine spatial L1 slices and
the literal original source-mass bound at almost every PHYSICAL time. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.forced_raw_difference_mass_bound {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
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
    (A V : PParabolic.Space n × ℝ → ℝ)
    (hA : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => A (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ))
    (hV : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) :
    ∀ᵐ t ∂volume.restrict (Ioo b T),
      Integrable (fun x => A (x,t)-V (x,t)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      (∫ x, A (x,t)-V (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  have H := PParabolic.Regularity.Internal.Necessity.forced_difference_mass_bound hn p ho hb hp hbt hu hv hl hinit hp2 f hf hf0 hequ heqv
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
  filter_upwards [hA,hV] with t hAt hVt
  have he : (fun x => A (x,t.val)-V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((u-v).interior t : PParabolic.Space n → ℝ) := by
    filter_upwards [hAt,hVt,Lp.coeFn_sub (u.interior t) (v.interior t)] with x hx hvx hsub
    change A (x,t.val)-V (x,t.val) = (u.interior t-v.interior t) x
    rw [hsub,Pi.sub_apply,hx,hvx]
  have hi : Integrable (fun x => (u-v).interior t x) (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (Lp.memLp ((u-v).interior t)).integrable (by norm_num)
  refine ⟨hi.congr (he.mono fun _ h => h.symm),?_⟩
  rw [integral_congr_ae he]
  exact H (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
end Wiener.Necessity
