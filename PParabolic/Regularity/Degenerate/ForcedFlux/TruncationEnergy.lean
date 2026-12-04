/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.ActualTruncation
public import PParabolic.Regularity.Degenerate.ForcedFlux.BandIntegrability
public import PParabolic.Regularity.Degenerate.ForcedFlux.DifferenceSections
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
/-- The actual ORIGINAL mixed forced difference obeys the full-domain
truncation energy inequality. Time integration and the final nonnegative
primitive are derived, with no supplied energy/test/limit premise. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.forced_difference_truncation_energy {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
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
    (heqv : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) zv dv) (k : ℝ) (hk : 0 ≤ k)
    (A V : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hrawA : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T A Gu)
    (hrawV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V Gv)
    (hsA : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => A (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((zu t).val.fst : PParabolic.Space n → ℝ) ∧
      (fun x => Gu (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((zu t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
    (hsV : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((zv t).val.fst : PParabolic.Space n → ℝ) ∧
      (fun x => Gv (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((zv t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) :
    Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => if A (y.1,y.2.val)-V (y.1,y.2.val) ≤ k then
      ‖Gu (y.1,y.2.val)-Gv (y.1,y.2.val)‖^p.val else 0) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
    (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, if A (y.1,y.2.val)-V (y.1,y.2.val) ≤ k then
      ‖Gu (y.1,y.2.val)-Gv (y.1,y.2.val)‖^p.val else 0 ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
      (2:ℝ)^(p.val-2)*k*(∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  obtain ⟨threshold,a,z,_,_,_,hJ,_,_,hiz,hnnpair,_,hpair⟩ :=
    PParabolic.Regularity.Internal.Necessity.exists_forced_difference_truncation_pairing hn p ho hb hp hbt hu hv hl hinit hp2 f hf hf0 hequ heqv k hk
  have hsections := PParabolic.Regularity.Internal.Necessity.ae_raw_difference_class_sections hn p ho hb hp hu hv a hJ A V Gu Gv hsA hsV
  have hib := (PParabolic.Regularity.Internal.Necessity.raw_difference_band_integrable p A V Gu Gv hrawA hrawV k).2
  have heB : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, if (a t).scalarLp x ≤ k then ‖(a t).gradientLp x‖^p.val else 0 ∂PParabolic.FunctionSpaces.spatialMeasure D) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      (fun t => ∫ x, if A (x,t.val)-V (x,t.val) ≤ k then ‖Gu (x,t.val)-Gv (x,t.val)‖^p.val else 0 ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [hsections] with t ht
    apply integral_congr_ae
    filter_upwards [ht.1,ht.2] with x hx hg
    rw [hx,hg]
  have hiB : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, if (a t).scalarLp x ≤ k then ‖(a t).gradientLp x‖^p.val else 0 ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    hib.integral_prod_right.congr (heB.mono fun _ h => h.symm)
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  have hfi := hf.integrable (show 1 ≤ (⊤ : ℝ≥0∞) from le_top)
  have hIF := hfi.integral_prod_right
  have hupp := integral_mono_ae hiz ((hIF.const_mul k).sub (hiB.const_mul ((2:ℝ)^(2-p.val)))) (hpair.mono fun _ h => h.2)
  simp only [Pi.sub_apply] at hupp
  rw [integral_sub (hIF.const_mul k) (hiB.const_mul _),integral_const_mul,integral_const_mul] at hupp
  have hBE : (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, if (a t).scalarLp x ≤ k then ‖(a t).gradientLp x‖^p.val else 0 ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, if A (y.1,y.2.val)-V (y.1,y.2.val) ≤ k then ‖Gu (y.1,y.2.val)-Gv (y.1,y.2.val)‖^p.val else 0 ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
    rw [integral_congr_ae heB]
    exact (integral_prod_symm _ hib).symm
  rw [hBE,← integral_prod_symm _ hfi] at hupp
  have hmain : (2:ℝ)^(2-p.val)*(∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, if A (y.1,y.2.val)-V (y.1,y.2.val) ≤ k then ‖Gu (y.1,y.2.val)-Gv (y.1,y.2.val)‖^p.val else 0 ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
      k*(∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    change _ ≤ k*(∫ y, f y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    linarith only [hupp,hnnpair]
  have he : (2:ℝ)^(p.val-2)*(2:ℝ)^(2-p.val) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),show p.val-2+(2-p.val)=0 by ring,Real.rpow_zero]
  refine ⟨hib,?_⟩
  have H := mul_le_mul_of_nonneg_left hmain (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) (p.val-2))
  simpa only [← mul_assoc,he,one_mul] using H
end Wiener.Necessity
