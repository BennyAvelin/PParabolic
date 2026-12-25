/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.Output
import PParabolic.FunctionSpaces.TimeDependent.StepProductProfiles
import PParabolic.Existence.Rothe.Legacy.EulerCellContinuity
import PParabolic.Analysis.LpSections
import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace Wiener.Resolutivity.Obstacle
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerFieldsGraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerFieldsGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
private theorem eulerAExtensionProduct_memLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    MemLp d.aExtension p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  let hQ : IsOpen d.Q := PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d
  let hcont : ContinuousOn d.aExtension (closure d.Q) :=
    d.aExtension_smooth.continuousOn.mono d.aNeighborhood_contains_closedCylinder
  have hsmQ : AEStronglyMeasurable d.aExtension (volume.restrict d.Q) :=
    (hcont.mono subset_closure).aestronglyMeasurable hQ.measurableSet
  have hsm : AEStronglyMeasurable d.aExtension (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure, PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d] using hsmQ
  obtain ⟨C, hC, hbound⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.continuous_norm_bound_of_cData_closure d
    (fun y => ‖d.aExtension y‖) hcont.norm
  refine MemLp.of_bound hsm C ?_
  have hself : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, y ∈ d.Q := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), y ∈ d.Q
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact self_mem_ae_restrict hQ.measurableSet
  filter_upwards [hself] with y hy
  have hle := hbound y (subset_closure hy)
  simpa only [Real.norm_eq_abs, abs_norm] using hle


private def eulerGradientProduct {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (y : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  ∑ k : Fin N, (Set.univ ×ˢ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k).indicator
    (fun z => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ) z.1) y

private theorem eulerGradientProduct_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    MemLp (eulerGradientProduct d N hN u) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  change MemLp _ p.q ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
  unfold eulerGradientProduct
  apply memLp_finsetSum
  intro k _
  apply ((Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ))).comp_fst
    (PParabolic.FunctionSpaces.timeMeasure d.T)).indicator
  have hm : MeasurableSet (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k) := measurableSet_Ioc
  exact (MeasurableSet.univ.prod hm).nullMeasurableSet

private theorem eulerGradientCell_other_not_mem {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (htau : 0 < PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)
    (k j : Fin N) (hkj : k ≠ j) (t : ℝ)
    (htk : (k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN < t ∧
      t ≤ ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) :
    t ∉ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN j := by
  intro htj
  have hji : k.val ≠ j.val := by
    intro h
    exact hkj (Fin.ext h)
  have horder : k.val < j.val ∨ j.val < k.val := by omega
  rcases horder with hkj' | hjk'
  · have hstep : k.val + 1 ≤ j.val := by omega
    have hstepR : ((k.val + 1 : ℕ) : ℝ) ≤ (j.val : ℝ) := by
      exact_mod_cast hstep
    have hgap : ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN ≤
        (j.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN :=
      mul_le_mul_of_nonneg_right hstepR htau.le
    have hjlo : (j.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN < t := by
      simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell] using htj.1
    have hkup : t ≤ ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN := htk.2
    linarith
  · have hstep : j.val + 1 ≤ k.val := by omega
    have hstepR : ((j.val + 1 : ℕ) : ℝ) ≤ (k.val : ℝ) := by
      exact_mod_cast hstep
    have hgap : ((j.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN ≤
        (k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN :=
      mul_le_mul_of_nonneg_right hstepR htau.le
    have hjup : t ≤ ((j.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN := by
      simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell] using htj.2
    have hklo : (k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN < t := htk.1
    linarith


private theorem eulerGradientProduct_cell {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (k : Fin N)
    (x : PParabolic.Space n) (t : ℝ) (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k) :
    eulerGradientProduct d N hN u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ) x := by
  classical
  unfold eulerGradientProduct
  rw [Finset.sum_eq_single k]
  · simp [ht]
  · intro j _ hj
    have htau : 0 < PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN := div_pos d.T_pos (by exact_mod_cast hN)
    have hnot := eulerGradientCell_other_not_mem d N hN htau k j (Ne.symm hj) t
      (by simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell] using ht)
    simp [hnot]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem eulerFluxProduct_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    MemLp (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (eulerGradientProduct d N hN u y))
      p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  apply (PParabolic.Existence.Internal.shiftedFlux_integrability d.dimension_pos p d.delta ?_ d.aExtension
    (eulerGradientProduct d N hN u) (eulerAExtensionProduct_memLp d)
    (eulerGradientProduct_memLp d N hN u) 0 1).1
  intro hp
  have hrange := d.delta_range
  rw [if_neg (not_le_of_gt hp)] at hrange
  exact hrange

private theorem eulerGradientProduct_source {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    eulerGradientProduct d N hN u =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2) y.1) := by
  have hself : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, y ∈ d.Q := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), y ∈ d.Q
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact self_mem_ae_restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d).measurableSet
  filter_upwards [hself] with y hy
  have ht : y.2 ∈ Set.Ioo (0 : ℝ) d.T := hy.2
  obtain ⟨k, hk⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell_cover d N hN ⟨y.2, ht⟩
  have hb : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2 = u k.succ :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarSource_cell d N hN u k ⟨y.2, ⟨ht.1, ht.2.le⟩⟩ hk
  rw [hb]
  exact eulerGradientProduct_cell d N hN u k y.1 y.2 hk

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceFluxProduct_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    MemLp (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2) y.1))
      p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  apply (memLp_congr_ae ?_).mp (Wiener.Resolutivity.Obstacle.eulerFluxProduct_memLp d N hN u)
  filter_upwards [Wiener.Resolutivity.Obstacle.eulerGradientProduct_source d N hN u] with y hy
  rw [hy]

private def eulerValueProduct {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (y : PParabolic.Space n × ℝ) : ℝ :=
  ∑ k : Fin N, (Set.univ ×ˢ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k).indicator
    (fun z => PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ) z.1) y

private theorem eulerValueProduct_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    MemLp (eulerValueProduct d N hN u) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  change MemLp _ p.q ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
  unfold eulerValueProduct
  apply memLp_finsetSum
  intro k _
  apply ((Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ))).comp_fst
    (PParabolic.FunctionSpaces.timeMeasure d.T)).indicator
  have hm : MeasurableSet (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k) := measurableSet_Ioc
  exact (MeasurableSet.univ.prod hm).nullMeasurableSet

private theorem eulerValueProduct_cell {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (k : Fin N)
    (x : PParabolic.Space n) (t : ℝ) (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k) :
    eulerValueProduct d N hN u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ) x := by
  classical
  unfold eulerValueProduct
  rw [Finset.sum_eq_single k]
  · simp [ht]
  · intro j _ hj
    have htau : 0 < PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN := div_pos d.T_pos (by exact_mod_cast hN)
    have hnot := eulerGradientCell_other_not_mem d N hN htau k j (Ne.symm hj) t
      (by simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell] using ht)
    simp [hnot]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem eulerValueProduct_source {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    eulerValueProduct d N hN u =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2) y.1) := by
  have hself : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, y ∈ d.Q := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), y ∈ d.Q
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact self_mem_ae_restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d).measurableSet
  filter_upwards [hself] with y hy
  have ht : y.2 ∈ Set.Ioo (0 : ℝ) d.T := hy.2
  obtain ⟨k, hk⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell_cover d N hN ⟨y.2, ht⟩
  have hb : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2 = u k.succ :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarSource_cell d N hN u k ⟨y.2, ⟨ht.1, ht.2.le⟩⟩ hk
  rw [hb]
  exact eulerValueProduct_cell d N hN u k y.1 y.2 hk

private theorem eulerPsiProduct_aestronglyMeasurable {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    AEStronglyMeasurable d.psiExtension (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  exact d.psiExtension_smooth.continuous.measurable.aestronglyMeasurable

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourcePenaltyProduct_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) :
    MemLp (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2) y.1 - d.psiExtension y)) ∞
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let hu := Wiener.Resolutivity.Obstacle.eulerValueProduct_memLp d N hN u
  have hp := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw_memLp_top p epsilon he (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)
    d.psiExtension (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d) (Wiener.Resolutivity.Obstacle.eulerPsiProduct_aestronglyMeasurable d)
    (hu.toLp (Wiener.Resolutivity.Obstacle.eulerValueProduct d N hN u))
  apply (memLp_congr_ae ?_).mp hp
  filter_upwards [hu.coeFn_toLp, Wiener.Resolutivity.Obstacle.eulerValueProduct_source d N hN u] with y hy hz
  change PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d) y
    ((hu.toLp (Wiener.Resolutivity.Obstacle.eulerValueProduct d N hN u)) y - d.psiExtension y) = _
  rw [hy, hz, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta_eq_source]
  rfl

private theorem eulerBeta_bounds {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (y : PParabolic.Space n × ℝ) (s : ℝ) :
    -PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y s ∧
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y s ≤ 0 := by
  have hc : 0 ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y := le_max_right _ _
  have ht : 0 ≤ min (max (-s) 0 / epsilon) 1 :=
    le_min (div_nonneg (le_max_right _ _) he.le) (by norm_num)
  have ht1 : min (max (-s) 0 / epsilon) 1 ≤ 1 := min_le_right _ _
  constructor
  · change -PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y ≤
      -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) * min (max (-s) 0 / epsilon) 1
    have hmul := mul_le_mul_of_nonneg_left ht1 hc
    nlinarith
  · change -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) * min (max (-s) 0 / epsilon) 1 ≤ 0
    rw [neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hc ht)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourcePenaltyProduct_uniform {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) :
    eLpNorm (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2) y.1 - d.psiExtension y)) ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
    eLpNorm (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d) ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  apply eLpNorm_mono_ae (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourcePenaltyProduct_memLp
    d epsilon he N hN u).aestronglyMeasurable
  filter_upwards [] with y
  let r := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2) y.1 - d.psiExtension y
  have hh : 0 ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y := le_max_right _ _
  have hb := Wiener.Resolutivity.Obstacle.eulerBeta_bounds d epsilon he y r
  have ha : |PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y r| ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y :=
    abs_le.mpr ⟨hb.1, hb.2.trans hh⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg hh] using ha

private theorem eulerSeparateFieldGrowth {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ K H : ℝ, 0 ≤ K ∧ 0 ≤ H ∧ ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d, ∀ (epsilon : ℝ) (he : 0 < epsilon) (v : d.V),
        ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht v‖ ≤ K * (1 + ‖v‖ ^ (p.val - 1)) ∧
        ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime d epsilon he t ht v‖ ≤ H := by
  obtain ⟨A, H, hA, hH, hs⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficients_uniform_ae d
  obtain ⟨K, hK, hk⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime_uniform_growth d A hA
  refine ⟨K, H * (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ ^ (1 / p.dual.val), hK,
    mul_nonneg hH (Real.rpow_nonneg (measureReal_nonneg) _), ?_⟩
  filter_upwards [hs] with t hslice
  intro ht epsilon he v
  have ha : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, ‖d.aExtension (x,t)‖ ≤ A := hslice.mono fun _ h => h.1
  have hh : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)‖ ≤ H := hslice.mono fun _ h => h.2
  exact ⟨hk t ht ha v, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime_uniform_bound d epsilon he t ht H hH hh v⟩

private theorem eulerRpowSum (r a b : ℝ) (hr : 0 < r)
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
    _ = (2 : ℝ) ^ r * (max a b) ^ r := by rw [Real.mul_rpow (by norm_num) (by positivity)]
    _ ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) :=
      mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg (by norm_num) _)

private theorem eulerGrowthConjugateBound (p : PParabolic.Exponent) (M x : ℝ)
    (hM : 0 ≤ M) (hx : 0 ≤ x) :
    (M * (1 + x ^ (p.val - 1))) ^ p.conjugate ≤
      (M ^ p.conjugate * (2 : ℝ) ^ p.conjugate) * (1 + x ^ p.val) := by
  have hs : 0 ≤ x ^ (p.val - 1) := Real.rpow_nonneg hx _
  have hc : 0 < p.conjugate := lt_trans zero_lt_one p.one_lt_conjugate
  have hsum := eulerRpowSum p.conjugate 1 (x ^ (p.val - 1)) hc (by norm_num) hs
  have hpower : (x ^ (p.val - 1)) ^ p.conjugate = x ^ p.val := by
    rw [← Real.rpow_mul hx]
    congr 1
    change (p.val - 1) * (p.val / (p.val - 1)) = p.val
    exact mul_div_cancel₀ _ (sub_pos.mpr p.one_lt).ne'
  rw [Real.one_rpow, hpower] at hsum
  rw [Real.mul_rpow hM (by positivity)]
  exact (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hM _)).trans_eq (by ring)



private theorem eulerSeparateFieldPowerGrowth {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ K H : ℝ, 0 ≤ K ∧ 0 ≤ H ∧ ∀ (epsilon : ℝ) (he : 0 < epsilon)
      (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V),
      ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d,
        ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t)‖ ^ p.conjugate ≤
          K * (1 + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t‖ ^ p.val) ∧
        ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime d epsilon he t ht
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t)‖ ^ p.conjugate ≤ H := by
  obtain ⟨K, H, hK, hH, hgood⟩ := eulerSeparateFieldGrowth d
  have hp : 0 < p.conjugate := lt_trans zero_lt_one p.one_lt_conjugate
  refine ⟨K ^ p.conjugate * (2 : ℝ) ^ p.conjugate, H ^ p.conjugate,
    mul_nonneg (Real.rpow_nonneg hK _) (Real.rpow_nonneg (by norm_num) _),
    Real.rpow_nonneg hH _, ?_⟩
  intro epsilon he N hN u
  filter_upwards [hgood] with t ht ht'
  obtain ⟨hflux, hpen⟩ := ht ht' epsilon he (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t)
  constructor
  · exact (Real.rpow_le_rpow (norm_nonneg _) hflux hp.le).trans
      (eulerGrowthConjugateBound p K _ hK (norm_nonneg _))
  · exact Real.rpow_le_rpow (norm_nonneg _) hpen hp.le
private theorem eulerFiniteStep_memLp {E : Type*} [NormedAddCommGroup E]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (q : ℝ≥0∞) {N : ℕ}
    (cells : Fin N → Set ℝ) (hc : ∀ k, MeasurableSet (cells k)) (v : Fin N → E) :
    MemLp (fun t => ∑ k : Fin N, (cells k).indicator (fun _ => v k) t) q μ := by
  apply memLp_finsetSum
  intro k _
  exact (memLp_const (v k)).indicator (hc k).nullMeasurableSet

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceBarTime_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u) p.q (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  exact Wiener.Resolutivity.Obstacle.eulerFiniteStep_memLp (PParabolic.FunctionSpaces.timeMeasure d.T) p.q
    (fun k => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k) (fun _ => measurableSet_Ioc) (fun k => u k.succ)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceFluxProduct_uniform {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V),
      (∫ y, ‖PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2) y.1)‖ ^ p.conjugate
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
      K * ∫ t, (1 + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t‖ ^ p.val) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  obtain ⟨K, H, hK, _hH, hgrowth⟩ := Wiener.Resolutivity.Obstacle.eulerSeparateFieldPowerGrowth d
  refine ⟨K, hK, ?_⟩
  intro N hN u
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  let F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2) y.1)
  have hF : MemLp F p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceFluxProduct_memLp d N hN u
  have hFi : Integrable (fun y => ‖F y‖ ^ p.conjugate) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    simpa only [PParabolic.Exponent.q_toReal, PParabolic.Exponent.dual_val] using
      hF.integrable_norm_rpow (PParabolic.Exponent.q_ne_zero p.dual) p.dual.q_lt_top.ne
  have houter : Integrable (fun t => ∫ x, ‖F (x,t)‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.spatialMeasure d.D)
      (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    change Integrable _ ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)) at hFi
    refine hFi.integral_norm_prod_right.congr ?_
    filter_upwards [] with t
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hbar : Integrable (fun t => ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t‖ ^ p.val)
      (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    simpa only [PParabolic.Exponent.q_toReal] using (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceBarTime_memLp d N hN u).integrable_norm_rpow
      (PParabolic.Exponent.q_ne_zero p) p.q_lt_top.ne
  have hrhs : Integrable (fun t => K * (1 + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t‖ ^ p.val))
      (PParabolic.FunctionSpaces.timeMeasure d.T) := ((integrable_const 1).add hbar).const_mul K
  have hpoint : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (∫ x, ‖F (x,t)‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ≤
        K * (1 + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t‖ ^ p.val) := by
    filter_upwards [hgrowth 1 (by norm_num) N hN u, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime_ae d] with t ht htgood
    have hp := (ht htgood).1
    have hsection := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime_ae d t htgood
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t)
    have heq : (∫ x, ‖F (x,t)‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.spatialMeasure d.D) =
        ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t htgood (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t)‖ ^ p.conjugate := by
      have hn := PParabolic.Analysis.Internal.lp_norm_rpow_integral p.dual
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t htgood (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t))
      rw [PParabolic.Exponent.dual_val] at hn
      rw [hn]
      apply integral_congr_ae
      filter_upwards [hsection] with x hx
      change ‖F (x,t)‖ ^ p.conjugate = ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t htgood
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t) x‖ ^ p.conjugate
      rw [hx]
    rw [heq]
    exact hp
  have hm := integral_mono_ae houter hrhs hpoint
  rw [integral_const_mul] at hm
  change (∫ y, ‖F y‖ ^ p.conjugate ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))) ≤ _
  rw [integral_prod_symm _ hFi]
  exact hm


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBetaAbsBound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (y : PParabolic.Space n × ℝ) (s : ℝ) :
    |PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y s| ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y := by
  have hh : 0 ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y := le_max_right _ _
  have hb := Wiener.Resolutivity.Obstacle.eulerBeta_bounds d epsilon he y s
  exact abs_le.mpr ⟨hb.1, hb.2.trans hh⟩

end Wiener.Resolutivity.Obstacle
end
