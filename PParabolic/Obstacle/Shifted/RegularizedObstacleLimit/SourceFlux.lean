/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Exponent
import PParabolic.Analysis.Euclidean
import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
public import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.LiminfLimsup
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PParabolic.Equation.Operator.VectorMinty
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.FluxCore
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

private theorem c14RN168_rpow_sum_estimate (r a b : ℝ) (hr : 0 < r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ r ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
  have h : a + b ≤ 2 * max a b := by
    have h1 := le_max_left a b
    have h2 := le_max_right a b
    linarith
  have hm : (max a b) ^ r ≤ a ^ r + b ^ r := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg ha r)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hb r)
  calc
    (a + b) ^ r ≤ (2 * max a b) ^ r := Real.rpow_le_rpow (by positivity) h hr.le
    _ = (2 : ℝ) ^ r * (max a b) ^ r := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
    _ ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) :=
      mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg (by norm_num) _)

private theorem c14RN168_shiftedFlux_ae_bounded {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    ∃ g : PParabolic.Space n × ℝ → ℝ, MemLp g p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      ∃ C : ℝ, 0 < C ∧
        (∀ z, AEStronglyMeasurable
          (fun y : PParabolic.Space n × ℝ => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) ∧
        (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
          Continuous (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y)) ∧
        (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ∀ z,
          ‖PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z‖ ≤
            C * (g y + ‖z‖ ^ (p.val - 1))) ∧
        (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ∀ z w,
          0 ≤ inner ℝ
            (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z -
              PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y w) (z - w)) := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let r : ℝ := p.val - 1
  have hr : 0 < r := sub_pos.mpr p.one_lt
  have hcont : ContinuousOn d.aExtension (closure d.Q) :=
    d.aExtension_smooth.continuousOn.mono d.aNeighborhood_contains_closedCylinder
  obtain ⟨A, hA0, hA⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.continuous_norm_bound_of_cData_closure d
    (fun y => ‖d.aExtension y‖) hcont.norm
  have hcontQ : ContinuousOn d.aExtension d.Q :=
    d.aExtension_smooth.continuousOn.mono
      (Set.Subset.trans subset_closure d.aNeighborhood_contains_closedCylinder)
  have hameas0 : AEStronglyMeasurable d.aExtension (volume.restrict d.Q) :=
    hcontQ.aestronglyMeasurable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d).measurableSet
  have hameas : AEStronglyMeasurable d.aExtension μ := by
    simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure, PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d] using hameas0
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := by
    dsimp [μ, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure]
    infer_instance
  have hAbound : ∀ᵐ y ∂μ, ‖d.aExtension y‖ ≤ A := by
    have hself : ∀ᵐ y ∂μ, y ∈ d.Q := by
      change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), y ∈ d.Q
      rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
      exact self_mem_ae_restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d).measurableSet
    filter_upwards [hself] with y hy
    simpa using hA y (subset_closure hy)
  have hA_mem : MemLp (fun y : PParabolic.Space n × ℝ => d.aExtension y)
      p.q μ := by
    apply MemLp.of_bound hameas A
    filter_upwards [hAbound] with y hy
    exact hy
  have hbase : MemLp (fun y : PParabolic.Space n × ℝ => ‖d.aExtension y‖ + (d.delta : ℝ))
      p.q μ := hA_mem.norm.add (memLp_const _)
  let g : PParabolic.Space n × ℝ → ℝ := fun y =>
    (‖d.aExtension y‖ + (d.delta : ℝ)) ^ r
  have hg : MemLp g p.dual.q μ := by
    have hp := hbase.norm_rpow_div (q := ENNReal.ofReal r) (Or.inl p.q_ne_zero) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hr.le] at hp
    have he : p.q / ENNReal.ofReal r = p.dual.q :=
      (ENNReal.ofReal_div_of_pos hr).symm
    rw [he] at hp
    convert hp using 1
    funext y
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ ‖d.aExtension y‖ + (d.delta : ℝ))]
  obtain ⟨C, hC0, hgrowth⟩ := PParabolic.Existence.Internal.shiftedFlux_growth p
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
  let C' : ℝ := C * (2 : ℝ) ^ r
  have hregular : ∀ z, AEStronglyMeasurable
      (fun y : PParabolic.Space n × ℝ => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z) μ := by
    intro z
    change AEStronglyMeasurable
      (fun y => PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y + z) -
        PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y)) μ
    exact ((PParabolic.Existence.Internal.continuous_regularizedFlux p d.delta).comp_aestronglyMeasurable
      (hameas.add aestronglyMeasurable_const)).sub
      ((PParabolic.Existence.Internal.continuous_regularizedFlux p d.delta).comp_aestronglyMeasurable hameas)
  have hcontinuous : ∀ᵐ y ∂μ,
      Continuous (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y) :=
    Filter.Eventually.of_forall fun y =>
      (PParabolic.Existence.Internal.shiftedFlux_continuity p d.delta
        (fun _ : Unit => d.aExtension y) continuous_const).2.1 ()
  have hgrowth' : ∀ᵐ y ∂μ, ∀ z,
      ‖PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z‖ ≤ C' * (g y + ‖z‖ ^ r) := by
    refine Filter.Eventually.of_forall ?_
    intro y z
    have h0 := hgrowth d.dimension_pos d.delta hsing hdeg (d.aExtension y) z
    have hsum : ‖d.aExtension y‖ + ‖z‖ + (d.delta : ℝ) =
        (‖d.aExtension y‖ + (d.delta : ℝ)) + ‖z‖ := by ring
    rw [hsum] at h0
    have h1 := c14RN168_rpow_sum_estimate r
      (‖d.aExtension y‖ + (d.delta : ℝ)) ‖z‖ hr (by positivity) (norm_nonneg z)
    change ‖PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z‖ ≤ _
    calc
      _ ≤ C * ((‖d.aExtension y‖ + (d.delta : ℝ)) + ‖z‖) ^ r := h0
      _ ≤ C * ((2 : ℝ) ^ r * (g y + ‖z‖ ^ r)) :=
        mul_le_mul_of_nonneg_left h1 hC0.le
      _ = C' * (g y + ‖z‖ ^ r) := by dsimp [C']; ring
  have hmono : ∀ᵐ y ∂μ, ∀ z w,
      0 ≤ inner ℝ
        (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z -
          PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y w) (z - w) := by
    refine Filter.Eventually.of_forall ?_
    intro y z w
    by_cases hzw : z = w
    · simp [hzw]
    · have hs := PParabolic.Existence.Internal.shiftedFlux_strict_mono d.dimension_pos p d.delta hsing hdeg
        (d.aExtension y) z w hzw
      simpa only [PParabolic.Existence.Internal.shiftedFlux] using hs.le
  exact ⟨g, hg, C', mul_pos hC0 (Real.rpow_pos_of_pos (by norm_num) _),
    hregular, hcontinuous, hgrowth', hmono⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_selected_flux {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (subseq : ℕ → ℕ)
    (gradSource : ℕ → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (xiSource : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (gradSeq : ℕ → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (grad : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (xiSeq : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (xi : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hSourceFlux : ∀ j, xiSource j =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (gradSource j y))
    (hSelectedGrad : ∀ k, gradSeq k = gradSource (subseq k))
    (hSelectedXi : ∀ k, xiSeq k =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] xiSource (subseq k))
    (hWeakGrad : ∀ L : StrongDual ℝ
        (Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      Tendsto (fun k => L (gradSeq k)) atTop (𝓝 (L grad)))
    (hXiWeak : ∀ L : StrongDual ℝ
        (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      Tendsto (fun k => L (xiSeq k)) atTop (𝓝 (L xi)))
    (hEnergyLimsup : Filter.limsup
      (fun k => ((∫ y, inner ℝ (xiSeq k y)
        (gradSeq k y - grad y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d : ℝ) : EReal)) atTop ≤ 0) :
    xi =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (grad y) := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := by
    dsimp [μ, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure]
    infer_instance
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n → PParabolic.HilbertVec n := fun y z =>
    PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z
  obtain ⟨g, hg, C, hC, hm, hc, hG, hmono⟩ :=
    Wiener.Resolutivity.Obstacle.c14RN168_shiftedFlux_ae_bounded d
  let N := PParabolic.Analysis.Internal.vectorNemytskii p G hm hc g hg C hG
  have hSourceN (j : ℕ) : xiSource j = N (gradSource j) := by
    apply Lp.ext
    filter_upwards [hSourceFlux j,
      PParabolic.Analysis.Internal.coeFn_vectorNemytskii p G hm hc g hg C hG (gradSource j)] with
      y hξ hN
    exact hξ.trans hN.symm
  have hXiN (k : ℕ) : xiSeq k = N (gradSeq k) := by
    calc
      xiSeq k = xiSource (subseq k) := by
        apply Lp.ext
        exact hSelectedXi k
      _ = N (gradSource (subseq k)) := hSourceN (subseq k)
      _ = N (gradSeq k) := congrArg N (hSelectedGrad k).symm
  have hWeakFlux : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q μ),
      Tendsto (fun k => L (N (gradSeq k))) atTop (𝓝 (L xi)) := by
    intro L
    exact (hXiWeak L).congr'
      (Filter.Eventually.of_forall fun k => congrArg L (hXiN k))
  have hflux := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_flux_identification G gradSeq grad xiSeq xi
    hm hc g hg C hG hXiN hmono hWeakGrad hWeakFlux hEnergyLimsup
  simpa only [G] using hflux

end Wiener.Resolutivity.Obstacle
end
