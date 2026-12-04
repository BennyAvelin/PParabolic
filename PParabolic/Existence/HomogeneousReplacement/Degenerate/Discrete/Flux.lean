/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Discrete.Estimates
public import PParabolic.Existence.Rothe.Variational.EulerProductProfiles
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement


/-! The actual unaveraged rough-shift flux, its original-cylinder bound, and
the scalar cell averages used in the source finite-test equation. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Wiener.Replacement

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
  (hbt : b < T) {K : ℕ} (hK : 0 < K)

/-- The nonlinear expression is formed before any time average. -/
def _root_.PParabolic.Existence.Internal.Replacement.shiftedStepProductFlux (a : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (xt : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) : PParabolic.HilbertVec n :=
  PParabolic.Equation.Internal.Replacement.shiftedFlux p (a xt) (PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt hK w xt)

theorem _root_.PParabolic.Existence.Internal.Replacement.memLp_shiftedStepProductFlux {a : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n}
    (ha : MemLp a p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    MemLp (PParabolic.Existence.Internal.Replacement.shiftedStepProductFlux hbt hK a w) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
  PParabolic.Equation.Internal.Replacement.memLp_shiftedFlux p ha (PParabolic.Existence.Internal.Evolution.memLp_dirichletGradientStepProductProfile hbt hK w)

/-- Literal unaveraged flux energy from original a and the produced V budget. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.integral_shiftedStepProductFlux_le
    (E : ℝ)
    (hP : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      ((x + y) ^ (p.val - 1) + x ^ (p.val - 1) + z) ^ p.conjugate ≤
        E * (x ^ p.val + y ^ p.val + z ^ p.conjugate))
    {a : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n}
    (ha : MemLp a p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    (∫ xt, ‖PParabolic.Existence.Internal.Replacement.shiftedStepProductFlux hbt hK a w xt‖ ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
      E * ((∫ xt, ‖a xt‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) +
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * ∑ k : Fin K, ‖w k‖ ^ p.val) := by
  have hG := PParabolic.Existence.Internal.Evolution.memLp_dirichletGradientStepProductProfile hbt hK w
  have hFi : Integrable
      (fun xt => ‖PParabolic.Existence.Internal.Replacement.shiftedStepProductFlux hbt hK a w xt‖ ^ p.conjugate)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    simpa only [PParabolic.Exponent.q_toReal, PParabolic.Exponent.dual_val] using
      (PParabolic.Existence.Internal.Replacement.memLp_shiftedStepProductFlux hbt hK ha w).integrable_norm_rpow
        (ENNReal.ofReal_ne_zero_iff.mpr p.dual.pos) ENNReal.ofReal_ne_top
  have hiA := PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p ha
  have hiG := PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p hG
  have hpoint (xt : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) :
      ‖PParabolic.Existence.Internal.Replacement.shiftedStepProductFlux hbt hK a w xt‖ ^ p.conjugate ≤
        E * (‖a xt‖ ^ p.val +
          ‖PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt hK w xt‖ ^ p.val) := by
    let ξ := PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile hbt hK w xt
    have hn : ‖PParabolic.Existence.Internal.Replacement.shiftedStepProductFlux hbt hK a w xt‖ ≤
        (‖a xt‖ + ‖ξ‖) ^ (p.val - 1) + ‖a xt‖ ^ (p.val - 1) + 0 := by
      calc
        _ ≤ ‖PParabolic.Equation.pFlux p (a xt + ξ)‖ + ‖PParabolic.Equation.pFlux p (a xt)‖ := norm_sub_le _ _
        _ = ‖a xt + ξ‖ ^ (p.val - 1) + ‖a xt‖ ^ (p.val - 1) := by rw [PParabolic.Equation.Internal.norm_pFlux, PParabolic.Equation.Internal.norm_pFlux]
        _ ≤ _ := by
          rw [add_zero]
          exact add_le_add (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _)
            (sub_nonneg.mpr p.one_lt.le)) le_rfl
    have he := (Real.rpow_le_rpow (norm_nonneg _) hn p.dual.pos.le).trans
      (hP _ _ 0 (norm_nonneg _) (norm_nonneg _) le_rfl)
    have hc : p.conjugate ≠ 0 := p.dual.pos.ne'
    simpa only [PParabolic.Exponent.dual_val, Real.zero_rpow hc, add_zero] using he
  have hh := integral_mono
    (show Integrable (fun xt => ‖PParabolic.Existence.Internal.Replacement.shiftedStepProductFlux hbt hK a w xt‖ ^ p.conjugate)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) from hFi)
    ((hiA.add hiG).const_mul E) hpoint
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul, integral_add hiA hiG,
    PParabolic.Existence.Internal.Evolution.integral_gradientStepProductProfile_eq_sum hbt hK w] at hh
  exact hh

/-- The literal cell flux equals the time average of the already formed
unaveraged product flux, against each fixed V test. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.givenCell_flux_time_average
    {a : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n}
    (ha : MemLp a p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (k : Fin K)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    (∫ xt, inner ℝ (PParabolic.Equation.Internal.Replacement.shiftedFlux p (a xt) ((w k).gradientLp xt.1)) (v.gradientLp xt.1)
      ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt hK k))) =
    PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hK
      (fun τ => ∫ x, inner ℝ (PParabolic.Existence.Internal.Replacement.shiftedStepProductFlux hbt hK a w (x, τ)) (v.gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) k := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let s := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc
  let t := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
    dsimp [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]; infer_instance
  have hi : Integrable
      (fun xt : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        inner ℝ (PParabolic.Equation.Internal.Replacement.shiftedFlux p (a xt) ((w k).gradientLp xt.1)) (v.gradientLp xt.1))
      ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)) :=
    (PParabolic.Equation.Internal.Replacement.integrable_shiftedFlux_inner p ha
      ((Lp.memLp (w k).gradientLp).comp_fst (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
      ((Lp.memLp v.gradientLp).comp_fst (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))).mono_measure
        (Measure.prod_mono le_rfl Measure.restrict_le_self)
  rw [PParabolic.Existence.Internal.Replacement.normalizedCellMeasure, Measure.prod_smul_right, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal
      (sub_pos.mpr (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt hK k)).le,
    PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub, PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage]
  congr 1
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice s t)] with τ hτ
  congr 1
  funext x
  dsimp only [PParabolic.Existence.Internal.Replacement.shiftedStepProductFlux, PParabolic.Existence.Internal.Evolution.dirichletGradientStepProductProfile]
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProductProfile_eq_on_cell hbt hK _ k x τ hτ]

end Wiener.Replacement
end
