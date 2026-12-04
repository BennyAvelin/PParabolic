/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.Calculus.Deriv.Abs
import PParabolic.Regularity.Continuity.LocalSourceBounds
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Restriction
import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.ZeroTraceIdeal
public import PParabolic.Elliptic.LocalEnergy.Degenerate.BoundaryControl
public import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.ShiftedDualProfileSource
public import PParabolic.Regularity.Degenerate.PlateauBoundaryLayer
public import PParabolic.Supersolutions.Majorants
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

@[expose] public section
noncomputable section
namespace Wiener.Comparison
open Set MeasureTheory Filter Wiener
open scoped Topology ContDiff
theorem _root_.PParabolic.Elliptic.Internal.Comparison.source_lateral_barrier_energy {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q) (M A L t0 a d : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a d
      (fun z => M + A*b.toFun z.1 + L*|z.2-t0|)
      (fun z => A • PParabolic.HilbertVec.ofVec (b.grad z.1)) := by
  let w : PParabolic.Space n → ℝ := fun x => -A*b.toFun x
  let Gw : PParabolic.Space n → PParabolic.Space n := fun x i => -A*b.grad x i
  have hw : MemLp w p.q (volume.restrict D) := by
    simpa [w, mul_comm] using (b.memLp.neg).const_mul A
  have hGw : MemLp (fun x => PParabolic.HilbertVec.ofVec (Gw x)) p.q (volume.restrict D) := by
    apply MemLp.of_eval_piLp
    intro i
    simpa [Gw, mul_comm] using (b.gradMemLp i).neg.const_mul A
  have hgradw : PParabolic.FunctionSpaces.HasWeakGradientOn D w Gw := by
    simpa only [w, Gw, Pi.smul_apply, smul_eq_mul, neg_one_mul, mul_neg, neg_mul] using
      PParabolic.FunctionSpaces.Internal.weakGradient_smul (-A) b.hasWeakGradient
  have hbase := PParabolic.Elliptic.Internal.Comparison.affine_stationary_energy_interval p D ho hb w
    (fun x => PParabolic.HilbertVec.ofVec (Gw x)) hw hGw hgradw 0 0 a d
  let k : ℝ → ℝ := fun t => M + L*(|t-t0|)
  let ν : Measure ℝ := volume.restrict (Ioo a d)
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hkcont : Continuous k := by
    change Continuous (fun t => M + L*abs (t-t0))
    fun_prop
  let C := abs M + abs L * (abs a + abs d + abs t0)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hk : MemLp k p.q ν := by
    apply MemLp.of_bound hkcont.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs]
    have htab : abs t ≤ abs a + abs d := by
      by_cases ht0 : 0 ≤ t
      · calc
          abs t = t := abs_of_nonneg ht0
          _ ≤ d := ht.2.le
          _ = abs d := (abs_of_nonneg (ht0.trans ht.2.le)).symm
          _ ≤ abs a + abs d := le_add_of_nonneg_left (abs_nonneg a)
      · have ha0 : a ≤ 0 := ht.1.le.trans (le_of_not_ge ht0)
        calc
          abs t = -t := abs_of_nonpos (le_of_not_ge ht0)
          _ ≤ -a := neg_le_neg ht.1.le
          _ = abs a := (abs_of_nonpos ha0).symm
          _ ≤ abs a + abs d := le_add_of_nonneg_right (abs_nonneg d)
    have htbound : abs (t-t0) ≤ abs a + abs d + abs t0 := by
      have hsum : abs t + abs t0 ≤ abs a + abs d + abs t0 := by
        simpa [add_assoc] using add_le_add_left htab (abs t0)
      calc
        abs (t-t0) ≤ abs t + abs t0 := by simpa [abs_zero, abs_neg] using abs_sub_le t 0 t0
        _ ≤ abs a + abs d + abs t0 := hsum
    calc
      abs (M + L*(abs (t-t0))) ≤ abs M + abs (L*(abs (t-t0))) := abs_add_le _ _
      _ = abs M + abs L*abs (t-t0) := by rw [abs_mul, abs_abs]
      _ ≤ C := by
        change abs M + abs L*abs (t-t0) ≤ abs M + abs L*(abs a + abs d + abs t0)
        exact add_le_add_right (mul_le_mul_of_nonneg_left htbound (abs_nonneg L)) (abs M)
  have hkProd : MemLp (fun z : PParabolic.Space n × ℝ => k z.2) p.q
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d) := by
    change MemLp (fun z : PParabolic.Space n × ℝ => k z.2) p.q
      ((volume.restrict D).prod ν)
    exact hk.comp_snd (volume.restrict D)
  have hbase' : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a d
      (fun z => A*b.toFun z.1) (fun z => A • PParabolic.HilbertVec.ofVec (b.grad z.1)) := by
    have hv : (fun z : PParabolic.Space n × ℝ => 0-w z.1+0*z.2) =
        (fun z => A*b.toFun z.1) := by
      funext z
      simp [w]
    have hg : (fun z : PParabolic.Space n × ℝ => -PParabolic.HilbertVec.ofVec (Gw z.1)) =
        (fun z => A • PParabolic.HilbertVec.ofVec (b.grad z.1)) := by
      funext z
      apply PiLp.ext
      intro i
      simp [Gw, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨hbase.value_memLp.ae_eq (Eventually.of_forall (fun z => congrFun hv z)),
      hbase.gradient_memLp.ae_eq (Eventually.of_forall (fun z => congrFun hg z)),?_⟩
    filter_upwards [hbase.weakGradient] with t ht
    have hv' : ∀ x, 0-w x+0*t = A*b.toFun x := by
      intro x
      simp [w]
    have hg' : ∀ i : Fin n,
        ∀ x, (-PParabolic.HilbertVec.ofVec (Gw x)) i = (A • PParabolic.HilbertVec.ofVec (b.grad x)) i := by
      intro i x
      exact congrArg (fun v : PParabolic.HilbertVec n => v i) (congrFun hg (x,0))
    exact ((PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := ht) (Eventually.of_forall hv')
      (fun i => Eventually.of_forall (hg' i))))
  have hvalue := hbase'.value_memLp.add hkProd
  have hvalueEq : (fun z : PParabolic.Space n × ℝ => A*b.toFun z.1 + k z.2) =
      (fun z => M + A*b.toFun z.1 + L*(abs (z.2-t0))) := by
    funext z
    simp [k]
    ring
  refine ⟨hvalue.ae_eq (Eventually.of_forall (fun z => congrFun hvalueEq z)),
    hbase'.gradient_memLp,?_⟩
  filter_upwards [hbase'.weakGradient] with t ht
  have hsum := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp ho p
    (b.memLp.const_mul A) (memLp_const (k t))
    (fun i => (b.gradMemLp i).const_mul A) (fun _ => MemLp.zero)
    (PParabolic.FunctionSpaces.Internal.weakGradient_smul A b.hasWeakGradient) (PParabolic.Equation.Internal.LocalEnergy.Weak.weakGradient_const D (k t))
  have hfun : (fun x : PParabolic.Space n => A*b.toFun x+k t) =
      (fun x => M+A*b.toFun x+L*|t-t0|) := by
    funext x
    simp [k]
    ring
  rw [hfun] at hsum
  simpa [Pi.smul_apply, smul_eq_mul] using hsum

end Wiener.Comparison
end
