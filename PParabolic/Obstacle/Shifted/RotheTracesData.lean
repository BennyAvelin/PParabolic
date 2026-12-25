/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Rothe.Legacy.RotheTracesBase
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
open Wiener.Evolution
namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.traceGraphNorm {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.traceGraphSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.traceDualNorm {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.traceDualSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d

/-- The Euler step interpolation in the source graph Bochner space. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBarStepLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
  @PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp d.V
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    p.q ⟨p.q_one_lt.le⟩ d.T d.T_pos N (by omega) (fun k => u k.succ)

/-- The averaged Euler operator as its source step Bochner class. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    ↥(@Lp (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp (StrongDual ℝ d.V) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
    p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T d.T_pos N (by omega)
      (fun k => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k)


/-- A step Bochner class represents any function with the same cell values. -/
private theorem rotheStepProfileLp_ae_of_cells {E : Type*} [NormedAddCommGroup E]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (a : Fin N → E) (f : PParabolic.FunctionSpaces.Evolution.Time 0 T → E)
    (hf : ∀ (k : Fin N) (t : PParabolic.FunctionSpaces.Evolution.Time 0 T),
      t ∈ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ) →
        f t = a k) :
    (fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp (q := q) hT hN a t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] f := by
  have hstep := (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hT hN a q).coeFn_toLp
  filter_upwards [hstep] with t ht
  let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hT hN t
  have hk := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hT hN t
  have hp := PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell hT hN a k t hk
  change PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp hT hN a t = f t
  have ht' : PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp (q := q) hT hN a t = PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hT hN a t := by
    simpa only [PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheStepProfileLp] using ht
  rw [ht', hp]
  exact (hf k t hk).symm

/-- The source step class is represented by the source step path. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBarStepLp_ae {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    ∀ (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V),
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBarStepLp d N hN u t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
        (fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val) := by
  intro N hN u
  apply Wiener.Resolutivity.Obstacle.rotheStepProfileLp_ae_of_cells d.T_pos (show 0 < N by omega) (fun k => u k.succ)
  intro k t ht
  have hk : t.val ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k := by
    simpa [PParabolic.FunctionSpaces.Internal.Evolution.timeSlice, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau, PParabolic.FunctionSpaces.Internal.Evolution.uniformTime, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep] using ht
  exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarSource_cell d N hN u k ⟨t.val, t.property.1, t.property.2.le⟩ hk

/-- Cellwise, averaging the operator along the step path uses its fixed knot. -/
private theorem sourceEulerBCellAverage_eq_barAverage {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (k : Fin N) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) k := by
  let : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  let : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
  unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage
  congr 1
  refine @integral_congr_ae ℝ (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) _ _ _ _ ?_
  filter_upwards [ae_restrict_mem (μ := PParabolic.FunctionSpaces.timeMeasure d.T) (measurableSet_Ioc)] with t ht
  exact (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath_cell d epsilon he N hN u k t ht).symm

/-- The dual step class represents the source's averaged operator path. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp_ae {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) :
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp d epsilon he N hN u t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      (fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) t.val) := by
  apply Wiener.Resolutivity.Obstacle.rotheStepProfileLp_ae_of_cells d.T_pos (show 0 < N by omega)
    (fun k => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k)
  intro k t ht
  have hk : t.val ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k := by
    simpa [PParabolic.FunctionSpaces.Internal.Evolution.timeSlice, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau, PParabolic.FunctionSpaces.Internal.Evolution.uniformTime, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep] using ht
  rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath_cell d N hN _ k t.val hk]
  exact (Wiener.Resolutivity.Obstacle.sourceEulerBCellAverage_eq_barAverage d epsilon he N hN u k).symm

/-- The source shifted flux evaluated at the Euler step gradient. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerFluxPath {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
  fun z => ∑ k : Fin N,
    ((Prod.snd ⁻¹' PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k).indicator
      (fun w => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxProduct d (u k.succ) w)) z

/-- The source flux step profile is integrable in its conjugate exponent. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerFluxPath_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    MemLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerFluxPath d N hN u) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  classical
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerFluxPath
  exact memLp_finsetSum _ fun k _ =>
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxProduct_memLp d (u k.succ)).indicator
      (measurableSet_Ioc.preimage measurable_snd).nullMeasurableSet

/-- The source flux step profile as its space-time Bochner class. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerFluxLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
  (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerFluxPath_memLp d N hN u).toLp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerFluxPath d N hN u)

private theorem traceEulerCell_other_not_mem {n : ℕ} {p : PParabolic.Exponent}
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

/-- The fixed-knot product flux agrees with the source flux on that cell. -/
private theorem sourceEulerFluxPath_ae_cell {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (k : Fin N) :
    ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z.2 ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k →
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerFluxPath d N hN u z =
        PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension z (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ) z.1) := by
  classical
  filter_upwards [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxProduct_ae d (u k.succ)] with z hz hzk
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerFluxPath
  rw [Finset.sum_eq_single k]
  · rw [Set.indicator_of_mem (show z ∈ Prod.snd ⁻¹' PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k from hzk)]
    exact hz
  · intro j _ hne
    have htau : 0 < PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN := div_pos d.T_pos (by exact_mod_cast hN)
    have hnot := traceEulerCell_other_not_mem d N hN htau k j (Ne.symm hne) z.2
      (by simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell] using hzk)
    exact Set.indicator_of_notMem (show z ∉ Prod.snd ⁻¹' PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN j from hnot) _
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- The sum of squared Hilbert-norm jumps of the source Euler knots. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerJumpEnergy {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (_hN : 1 ≤ N) (u : Fin (N + 1) → d.V) : ℝ :=
  ∑ k : Fin N, ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    (u k.succ - u k.castSucc)‖ ^ 2

/-- The maximal squared Hilbert norm of the source Euler knots. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerKnotMaximum {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (_hN : 1 ≤ N) (u : Fin (N + 1) → d.V) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin (N + 1) =>
    ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k)‖ ^ 2

/-- The squared Hilbert-space distance of the affine and step source paths. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerGapEnergy {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) : ℝ :=
  ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
    ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val -
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val)‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T

/-- A bound on the source maximum gives a common bound for every source knot. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerKnot_bound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (C : ℝ)
    (hC : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerKnotMaximum d N hN u ≤ C) :
    ∀ k, ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k)‖ ≤
      Real.sqrt C := by
  intro k
  have hk : ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k)‖ ^ 2 ≤
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerKnotMaximum d N hN u := by
    exact Finset.le_sup' (fun i : Fin (N + 1) =>
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u i)‖ ^ 2)
      (Finset.mem_univ k)
  have hC0 : 0 ≤ C := le_trans (sq_nonneg _) (le_trans hk hC)
  have hs := Real.sq_sqrt hC0
  have hn := norm_nonneg (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k))
  have hr := Real.sqrt_nonneg C
  nlinarith [le_trans hk hC]

end Wiener.Resolutivity.Obstacle
end
