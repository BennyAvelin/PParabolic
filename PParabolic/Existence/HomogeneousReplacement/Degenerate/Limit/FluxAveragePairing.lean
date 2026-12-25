/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Limit.FluxAverageLp
public import PParabolic.Equation.Operator.FluxLpContinuity
import Mathlib.MeasureTheory.Function.L2Space
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement
namespace Wiener.Replacement.FluxAverage
end Wiener.Replacement.FluxAverage


/-! Self-adjointness of actual uniform time-cell means, with Holder
integrability on the original spatial-first product. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Replacement.FluxAverage
open Evolution Evolution.StrongTimeAveraging
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  {b T : ℝ} {n : ℕ}

theorem _root_.PParabolic.Existence.Internal.Replacement.FluxAverage.ae_memLp_time_sections (p : PParabolic.Exponent) {E : Type*} [NormedAddCommGroup E]
    {f : α × PParabolic.FunctionSpaces.Evolution.Time b T → E} (hf : MemLp f p.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    ∀ᵐ x ∂μ, MemLp (fun t => f (x, t)) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  have he : Integrable (fun z => ‖f z‖ ^ p.val) (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by
    simpa only [p.q_toReal] using hf.integrable_norm_rpow
      (ENNReal.ofReal_ne_zero_iff.mpr p.pos) ENNReal.ofReal_ne_top
  filter_upwards [hf.aestronglyMeasurable.prodMk_left, he.prod_right_ae] with x hx he
  exact (integrable_norm_rpow_iff hx (ENNReal.ofReal_ne_zero_iff.mpr p.pos)
    ENNReal.ofReal_ne_top).mp (by simpa only [ENNReal.toReal_ofReal p.pos.le] using he)

/-- The exact identity on the actual uniform time partition. -/
private theorem integral_inner_average_time (p : PParabolic.Exponent) (hbt : b < T)
    {N : ℕ} (hN : 0 < N) {f g : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n}
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hg : MemLp g p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    (∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN f t) (g t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ t, inner ℝ (f t) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN g t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  have hAf : MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN f) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt hN (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hN f) p.dual.q
  have hAg : MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN g) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt hN (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hN g) p.q
  rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_eq_sum_timeSlice hbt hN _ (PParabolic.Analysis.Internal.integrable_dual_inner p hAf hg),
    PParabolic.FunctionSpaces.Internal.Evolution.integral_eq_sum_timeSlice hbt hN _ (PParabolic.Analysis.Internal.integrable_dual_inner p hf hAg)]
  apply Finset.sum_congr rfl
  intro k _
  have hfi := (hf.integrable (show 1 ≤ p.dual.q from Fact.out)).integrableOn
    (s := PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ))
  have hgi := (hg.integrable (show 1 ≤ p.q from Fact.out)).integrableOn
    (s := PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ))
  have hleft : (∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN f t) (g t)
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ)) =
      inner ℝ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hN f k) (∫ t, g t
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ)) := by
    calc
      _ = ∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hN f k) (g t) ∂_ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _)] with t ht
        rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell hbt hN _ k t ht]
      _ = _ := integral_inner hgi _
  have hright : (∫ t, inner ℝ (f t) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN g t)
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ)) =
      inner ℝ (∫ t, f t
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ))
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hN g k) := by
    calc
      _ = ∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hN g k) (f t) ∂_ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _)] with t ht
        rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell hbt hN _ k t ht,
          real_inner_comm]
      _ = _ := (integral_inner hfi _).trans (real_inner_comm _ _)
  rw [hleft, hright, PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage, PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage,
    real_inner_smul_left, inner_smul_right]

/-- Self-adjointness against arbitrary original Lp directions. Both sides are
genuine integrals by Holder; no time regularity of either field is required. -/
private theorem integral_inner_average (p : PParabolic.Exponent) (hbt : b < T)
    {N : ℕ} (hN : 0 < N) {f g : α × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n}
    (hf : MemLp f p.dual.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hg : MemLp g p.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    (∫ z, inner ℝ (PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt hN f z) (g z)
      ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) =
      ∫ z, inner ℝ (f z) (PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt hN g z)
        ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  rw [integral_prod _ (PParabolic.Analysis.Internal.integrable_dual_inner p (PParabolic.Existence.Internal.Replacement.FluxAverage.memLp_average p.dual hbt hN hf) hg),
    integral_prod _ (PParabolic.Analysis.Internal.integrable_dual_inner p hf (PParabolic.Existence.Internal.Replacement.FluxAverage.memLp_average p hbt hN hg))]
  apply integral_congr_ae
  filter_upwards [PParabolic.Existence.Internal.Replacement.FluxAverage.ae_memLp_time_sections p.dual hf, PParabolic.Existence.Internal.Replacement.FluxAverage.ae_memLp_time_sections p hg] with x hx hy
  exact integral_inner_average_time p hbt hN hx hy

theorem _root_.PParabolic.Existence.Internal.Replacement.FluxAverage.pairing_averageLp (p : PParabolic.Exponent) (hbt : b < T) {N : ℕ} (hN : 0 < N)
    (f : Lp (PParabolic.HilbertVec n) p.dual.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (g : Lp (PParabolic.HilbertVec n) p.q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    PParabolic.Analysis.Internal.fluxLpPairing p (PParabolic.Existence.Internal.Replacement.FluxAverage.averageLp p.dual hbt hN f) g =
      PParabolic.Analysis.Internal.fluxLpPairing p f (PParabolic.Existence.Internal.Replacement.FluxAverage.averageLp p hbt hN g) := by
  rw [PParabolic.Analysis.Internal.fluxLpPairing_apply, PParabolic.Analysis.Internal.fluxLpPairing_apply]
  calc
    _ = ∫ z, inner ℝ (PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt hN f z) (g z)
        ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
      apply integral_congr_ae
      filter_upwards [PParabolic.Existence.Internal.Replacement.FluxAverage.coeFn_averageLp p.dual hbt hN f] with z hz
      rw [hz]
    _ = _ := (Wiener.Replacement.FluxAverage.integral_inner_average p hbt hN (Lp.memLp f) (Lp.memLp g)).trans <| by
      apply integral_congr_ae
      filter_upwards [PParabolic.Existence.Internal.Replacement.FluxAverage.coeFn_averageLp p hbt hN g] with z hz
      rw [hz]

end Wiener.Replacement.FluxAverage
