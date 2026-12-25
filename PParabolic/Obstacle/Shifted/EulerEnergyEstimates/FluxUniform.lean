/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Exponent
public import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
public import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
import PParabolic.Equation.Operator.FluxLpContinuity
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFlux_bound_of_gradient_uniform {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ grad : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        ‖grad‖ ≤ M →
        ∃ flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
          ((flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
            fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (grad y)) ∧
          ‖flux‖ ≤ C := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := inferInstance
  have hA := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_aExtension_memLp d
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n → PParabolic.HilbertVec n := fun y z =>
    PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z
  have hm : ∀ z, AEStronglyMeasurable (fun y => G y z) μ := by
    intro z
    change AEStronglyMeasurable
      (fun y => PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y + z) -
        PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y)) μ
    exact (PParabolic.Existence.Internal.continuous_regularizedFlux p d.delta).comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.add aestronglyMeasurable_const) |>.sub
        ((PParabolic.Existence.Internal.continuous_regularizedFlux p d.delta).comp_aestronglyMeasurable hA.aestronglyMeasurable)
  have hc : ∀ᵐ y ∂μ, Continuous (G y) := by
    filter_upwards with y
    change Continuous (fun z =>
      PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y + z) -
        PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y))
    exact (PParabolic.Existence.Internal.continuous_regularizedFlux p d.delta).comp
      (continuous_const.add continuous_id) |>.sub continuous_const
  let r : ℝ := p.val - 1
  have hr : 0 < r := sub_pos.mpr p.one_lt
  let g : PParabolic.Space n × ℝ → ℝ := fun y =>
    (‖d.aExtension y‖ + (d.delta : ℝ)) ^ r
  have hbase : MemLp (fun y => ‖d.aExtension y‖ + (d.delta : ℝ)) p.q μ :=
    hA.norm.add (memLp_const (d.delta : ℝ))
  have hg : MemLp g p.dual.q μ := by
    have hp := hbase.norm_rpow_div (q := ENNReal.ofReal r) (Or.inl p.q_ne_zero) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hr.le] at hp
    have he : p.q / ENNReal.ofReal r = p.dual.q :=
      (ENNReal.ofReal_div_of_pos hr).symm
    rw [he] at hp
    convert hp using 1
    funext y
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  obtain ⟨K, hK, hbound⟩ := PParabolic.Existence.Internal.shiftedFlux_growth p
  have hsing : p.val ≤ 2 → 0 < d.delta := by
    intro hp
    have hd := d.delta_range
    rw [if_pos hp] at hd
    exact hd.1
  have hdeg : 2 < p.val → d.delta = 0 := by
    intro hp
    have hd := d.delta_range
    rw [if_neg (not_le_of_gt hp)] at hd
    exact hd
  let K' : ℝ := K * (2 : ℝ) ^ r
  have hG : ∀ᵐ y ∂μ, ∀ z, ‖G y z‖ ≤ K' * (g y + ‖z‖ ^ r) := by
    filter_upwards with y
    intro z
    have h0 := hbound d.dimension_pos d.delta hsing hdeg (d.aExtension y) z
    have heq : ‖d.aExtension y‖ + ‖z‖ + (d.delta : ℝ) =
        (‖d.aExtension y‖ + (d.delta : ℝ)) + ‖z‖ := by ring
    rw [heq] at h0
    have h1 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rpow_sum_estimate r (‖d.aExtension y‖ + (d.delta : ℝ))
      ‖z‖ hr (by positivity) (norm_nonneg z)
    change ‖PParabolic.Existence.Internal.shiftedFlux p d.delta (fun _ : Unit => d.aExtension y) () z‖ ≤ _
    calc
      _ ≤ K * ((‖d.aExtension y‖ + (d.delta : ℝ)) + ‖z‖) ^ r := h0
      _ ≤ K * ((2 : ℝ) ^ r * (g y + ‖z‖ ^ r)) :=
        mul_le_mul_of_nonneg_left h1 hK.le
      _ = K' * (g y + ‖z‖ ^ r) := by dsimp [K']; ring
  let C : ℝ := |K'| * (‖hg.toLp g‖ + M ^ r)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (abs_nonneg K')
      (add_nonneg (norm_nonneg (hg.toLp g)) (Real.rpow_nonneg hM _))
  refine ⟨C, hC, ?_⟩
  intro grad hgrad
  let N := PParabolic.Analysis.Internal.vectorNemytskii p G hm hc g hg K' hG
  let hfluxMem := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp d grad
  let flux := hfluxMem.toLp
    (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (grad y))
  have hfluxAE : (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[μ]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (grad y) :=
    hfluxMem.coeFn_toLp
  have hfluxN : flux = N grad := by
    apply Lp.ext
    filter_upwards [hfluxAE,
      PParabolic.Analysis.Internal.coeFn_vectorNemytskii p G hm hc g hg K' hG grad] with y h1 h2
    exact h1.trans h2.symm
  have hNbound := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.vectorNemytskii_norm_bound p G hm hc g hg K' hG grad
  have hgradBound : ‖grad‖ ^ r ≤ M ^ r :=
    Real.rpow_le_rpow (norm_nonneg grad) hgrad hr.le
  have hnorm : ‖flux‖ ≤ C := by
    rw [hfluxN]
    dsimp [N]
    calc
      _ ≤ |K'| * (‖hg.toLp g‖ + ‖grad‖ ^ r) := hNbound
      _ ≤ C := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg K')
        linarith
  exact ⟨flux, hfluxAE, hnorm⟩

end Wiener.Resolutivity.Obstacle
end
