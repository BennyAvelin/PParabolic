/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.Basic.Profiles
public import PParabolic.Equation.Weak.Basic.DownwardJump
public import PParabolic.Equation.Weak.Affine.AddConstant
public import PParabolic.FunctionSpaces.Sobolev.SobolevLinear
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Necessity

/-- Constant regularization retains actual GLOBAL raw energy, not merely
local membership. The physical gradient remains exactly the original field. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.raw_energy_add_const {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) {b T : ℝ}
    (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G) (k : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T (fun y => V y+k) G := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    unfold PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
    infer_instance
  obtain ⟨z,hz,hs⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := hraw) ho hb)
  refine ⟨hraw.value_memLp.add (memLp_const k),hraw.gradient_memLp,?_⟩
  filter_upwards [hs,hraw.weakGradient] with t ht hw
  have hv : PParabolic.FunctionSpaces.Internal.MemLpOn D p.q (fun x => V (x,t)) := (memLp_congr_ae ht.1).mp (Lp.memLp (z t).val.fst)
  have hg : PParabolic.FunctionSpaces.Internal.GradMemLpOn D p.q (fun x i => G (x,t) i) := by
    intro i
    exact (memLp_congr_ae (ht.2.fun_comp fun v => v i)).mp ((Lp.memLp (z t).val.snd).eval_piLp i)
  have H := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp ho p hv (memLp_const k) hg
    (fun _ => memLp_const (0:ℝ)) hw (PParabolic.Equation.Internal.LocalEnergy.Weak.weakGradient_const D k)
  simpa only [add_zero] using H

/-- The actual original mass changes by exactly k times the spatial volume
under constant regularization; integrable original spatial slices are derived. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.shifted_raw_mass_bound {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hb : Bornology.IsBounded D) {b T S : ℝ}
    (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G)
    (hmass : ∀ᵐ t ∂volume.restrict (Ioo b T), ∫ x in D, V (x,t) ≤ S) (k : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∫ x in D, (V (x,t)+k) ≤ S+k*(volume D).toReal := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    unfold PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
    infer_instance
  have hi : Integrable V ((volume.restrict D).prod (volume.restrict (Ioo b T))) :=
    hraw.value_memLp.integrable (show 1 ≤ p.q from Fact.out)
  filter_upwards [hi.prod_left_ae,hmass] with t ht hm
  rw [integral_add ht (integrable_const k),integral_const,smul_eq_mul]
  have he : (volume.restrict D).real univ*k = k*(volume D).toReal := by
    rw [Measure.real,Measure.restrict_apply_univ]
    ring
  rw [he]
  exact add_le_add hm le_rfl
end Wiener.Necessity
