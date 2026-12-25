/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerProductFields
public import PParabolic.Existence.Rothe.EulerEnergyBounds
public import PParabolic.Existence.Rothe.EulerDualBudgetAverages
import Mathlib.MeasureTheory.Function.LpSpace.Basic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Value and penalty fields for the abstract Euler family. -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerProductFieldsT16GraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerProductFieldsT16GraphNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

/-- The piecewise Euler value belongs to the product-space value class. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerValueProduct_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerValueProduct d N hN u) p.q (PParabolic.Existence.Rothe.productMeasure d) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  change MemLp _ p.q ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
  unfold PParabolic.Existence.Internal.Existence.Rothe.eulerValueProduct
  apply memLp_finsetSum
  intro k _
  apply ((Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ))).comp_fst
    (PParabolic.FunctionSpaces.timeMeasure d.T)).indicator
  have hm : MeasurableSet (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) := measurableSet_Ioc
  exact (MeasurableSet.univ.prod hm).nullMeasurableSet

/-- On its indexed cell, the piecewise Euler value is the value of that cell. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerValueProduct_cell {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (k : Fin N)
    (x : PParabolic.Space n) (t : ℝ) (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerValueProduct d N hN u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ) x := by
  classical
  unfold PParabolic.Existence.Internal.Existence.Rothe.eulerValueProduct
  rw [Finset.sum_eq_single k]
  · simp [ht]
  · intro j _ hj
    have htau : 0 < PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN := div_pos d.T_pos (by exact_mod_cast hN)
    have hnot := PParabolic.Existence.Internal.Existence.Rothe.eulerGradientCell_other_not_mem d N hN htau k j (Ne.symm hj) t
      (by simpa [PParabolic.Existence.Internal.Existence.Rothe.eulerCell] using ht)
    simp [hnot]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- The piecewise Euler value agrees a.e. with the value of the right-continuous
Euler bar path. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerValueProduct_source {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerValueProduct d N hN u =ᵐ[PParabolic.Existence.Rothe.productMeasure d]
      (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1) := by
  have hself : ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d, y ∈ d.Q := by
    rw [← PParabolic.Existence.Rothe.cylinder_measure_eq d]
    exact self_mem_ae_restrict (PParabolic.Existence.Internal.Existence.Rothe.cylinder_open d).measurableSet
  filter_upwards [hself] with y hy
  have ht : y.2 ∈ Set.Ioo (0 : ℝ) d.T := hy.2
  obtain ⟨k, hk⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerCell_cover d N hN ⟨y.2, ht⟩
  have hb : PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2 = u k.succ := by
    change PParabolic.Existence.Internal.Existence.Rothe.eulerBarSource d N hN u ⟨y.2, ⟨ht.1, ht.2.le⟩⟩ = u k.succ
    exact PParabolic.Existence.Internal.Existence.Rothe.eulerBarSource_cell d N hN u k ⟨y.2, ⟨ht.1, ht.2.le⟩⟩ hk
  rw [hb]
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerValueProduct_cell d N hN u k y.1 y.2 hk

/-- The obstacle is strongly measurable on the product evolution cylinder. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerPsiProduct_aestronglyMeasurable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : AEStronglyMeasurable d.psiExtension (PParabolic.Existence.Rothe.productMeasure d) := by
  rw [← PParabolic.Existence.Rothe.cylinder_measure_eq d]
  exact d.psi_measurable

set_option maxHeartbeats 600000
/-- The capped penalty evaluated on the Euler value is essentially bounded. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourcePenaltyProduct_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) :
    MemLp (fun y => PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1 - d.psiExtension y)) ∞
      (PParabolic.Existence.Rothe.productMeasure d) := by
  rw [← PParabolic.Existence.Rothe.cylinder_measure_eq d]
  have hu : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerValueProduct d N hN u) p.q (volume.restrict d.Q) := by
    rw [PParabolic.Existence.Rothe.cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Existence.Rothe.eulerValueProduct_memLp d N hN u
  have hc : MemLp d.coefficient ∞ (volume.restrict d.Q) := by
    exact d.coefficient_memLp
  have hp := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw_memLp_top p epsilon he d.coefficient d.psiExtension
    hc d.psi_measurable
    (hu.toLp (PParabolic.Existence.Internal.Existence.Rothe.eulerValueProduct d N hN u))
  apply (memLp_congr_ae ?_).mp hp
  have hsource : PParabolic.Existence.Internal.Existence.Rothe.eulerValueProduct d N hN u =ᵐ[volume.restrict d.Q]
      (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1) := by
    rw [PParabolic.Existence.Rothe.cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Existence.Rothe.eulerValueProduct_source d N hN u
  filter_upwards [hu.coeFn_toLp, hsource] with y hy hz
  change PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon d.coefficient y
    ((hu.toLp (PParabolic.Existence.Internal.Existence.Rothe.eulerValueProduct d N hN u)) y - d.psiExtension y) = _
  rw [hy, hz]
  change PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon d.coefficient y
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1 - d.psiExtension y) =
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon d.coefficient y
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1 - d.psiExtension y)
  rfl

set_option maxHeartbeats 200000

/-- The capped penalty product is bounded in essential supremum by its coefficient. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourcePenaltyProduct_uniform {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    eLpNorm (fun y => PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1 - d.psiExtension y)) ∞ (PParabolic.Existence.Rothe.productMeasure d) ≤
      eLpNorm d.coefficient ∞ (PParabolic.Existence.Rothe.productMeasure d) := by
  apply eLpNorm_mono_ae (PParabolic.Existence.Internal.Existence.Rothe.eulerSourcePenaltyProduct_memLp
    d epsilon he N hN u).aestronglyMeasurable
  filter_upwards [] with y
  let r := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1 -
      d.psiExtension y
  have hc : 0 ≤ d.coefficient y := d.coefficient_nonneg y
  have hb := PParabolic.Existence.Internal.Existence.Rothe.eulerBeta_bounds d epsilon he y r
  have ha : |PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y r| ≤ d.coefficient y :=
    abs_le.mpr ⟨hb.1, hb.2.trans hc⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg hc] using ha

/-- A finite sum of constant cell values belongs to every `Lᵖ` space on a finite measure. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerFiniteStep_memLp {E : Type*} [NormedAddCommGroup E]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (q : ℝ≥0∞) {N : ℕ}
    (cells : Fin N → Set ℝ) (hc : ∀ k, MeasurableSet (cells k)) (v : Fin N → E) :
    MemLp (fun t => ∑ k : Fin N, (cells k).indicator (fun _ => v k) t) q μ := by
  apply memLp_finsetSum
  intro k _
  exact (memLp_const (v k)).indicator (hc k).nullMeasurableSet

/-- The right-continuous Euler bar path belongs to its source time space. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourceBarTime_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u) p.q (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerFiniteStep_memLp (PParabolic.FunctionSpaces.timeMeasure d.T) p.q
    (fun k => PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) (fun _ => measurableSet_Ioc) (fun k => u k.succ)

/-- The absolute value of the capped penalty is bounded by its coefficient. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerBetaAbsBound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (y : PParabolic.Space n × ℝ) (s : ℝ) :
    |PParabolic.Existence.Internal.Existence.Rothe.eulerBeta d epsilon y s| ≤ d.coefficient y := by
  have hc : 0 ≤ d.coefficient y := d.coefficient_nonneg y
  have hb := PParabolic.Existence.Internal.Existence.Rothe.eulerBeta_bounds d epsilon he y s
  exact abs_le.mpr ⟨hb.1, hb.2.trans hc⟩

end Wiener.Existence.Rothe
end
