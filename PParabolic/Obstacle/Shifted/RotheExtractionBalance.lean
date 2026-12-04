/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RotheUniqueEuler
public import PParabolic.Obstacle.Shifted.RotheTracesQ
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
import PParabolic.Obstacle.Shifted.EulerDualBudget
import PParabolic.FunctionSpaces.TimeDependent.StrongTimeAveraging
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import PParabolic.Equation.Weak.Basic.Adapters
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators
open Wiener.Evolution
namespace Wiener.Resolutivity.Obstacle
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceXNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceXSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d).toModule
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceVNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceVSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceDualNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceDualSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceXStarNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceDualNormed d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceXStarSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceDualNormed d) ℝ inferInstance (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceDualSpace d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceXStarModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.XStar := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceXStarSpace d).toModule

private theorem rotheBalanceDStepLp_ae_cells {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceEulerDStepLp d N hN u t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      (fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u t.val) := by
  have hclass := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceEulerDStepLp_ae d N hN u
  have hderReal : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) d.T),
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u t = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDPath d N hN u t := by
    simpa only [PParabolic.FunctionSpaces.timeMeasure, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDPath] using
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath_eq_deriv_ae d N hN u
  have hstep : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u t.val = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDPath d N hN u t.val :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hderReal
  have hpath : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u t.val) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDPath d N hN u t.val) := by
    exact hstep
  exact hclass.trans hpath.symm

private theorem rotheBalance_averageProfile_restrict {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} (hT : 0 < T)
    {N : ℕ} (hN : 0 < N) (f : ℝ → E) (t : PParabolic.FunctionSpaces.Evolution.Time 0 T) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceUniformTimeAverageProfile hT hN f t.val =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hT hN (fun x : PParabolic.FunctionSpaces.Evolution.Time 0 T => f x.val) t := by
  classical
  let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hT hN t
  have hc := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hT hN t
  have hs := PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell hT hN
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hT hN (fun x : PParabolic.FunctionSpaces.Evolution.Time 0 T => f x.val)) k t hc
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile, hs]
  unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceUniformTimeAverageProfile
  rw [Finset.sum_eq_single k]
  · have hcreal : t.val ∈ Ioc (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc).val
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ).val := hc
    rw [indicator_of_mem hcreal]
    unfold PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage
    congr 1
    symm
    change (∫ x, f x.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ)) = _
    change (∫ x in PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ), f x.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) = _
    rw [← integral_indicator (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _)]
    have hi : (fun x : PParabolic.FunctionSpaces.Evolution.Time 0 T => (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ)).indicator (fun x => f x.val) x) =
        fun x => (Ioc (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc).val
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ).val).indicator f x.val := by
      funext x
      exact Set.indicator_comp_right
        (s := Ioc (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc).val
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ).val) (g := f) (x := x)
        (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
    rw [hi, PParabolic.FunctionSpaces.Evolution.timeMeasure, integral_subtype_comap measurableSet_Ioo,
      setIntegral_indicator measurableSet_Ioc]
    rw [PParabolic.FunctionSpaces.timeMeasure, Measure.restrict_restrict measurableSet_Ioc]
    rw [inter_comm]
  · intro l _ hne
    have hnot : t.val ∉ Ioc (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN l.castSucc).val
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN l.succ).val := by
      intro hl
      have hidx := (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_eq_iff hT hN t l).mpr hl
      have hkl : k = l := by
        calc
          k = PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hT hN t := rfl.symm
          _ = l := hidx
      exact hne hkl.symm
    rw [indicator_of_notMem hnot]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem rotheBalance_averageProfile_memLp {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℝ≥0∞}
    {T : ℝ} (hT : 0 < T) (N : ℕ) (hN : 0 < N)
    (f : ℝ → E) :
    MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceUniformTimeAverageProfile hT hN f) q (PParabolic.FunctionSpaces.timeMeasure T) := by
  apply PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mp
  have hm : MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hT hN (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val))
      q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hT hN
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hT hN (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val)) q
  have he : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
      PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceUniformTimeAverageProfile hT hN f t.val) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hT hN (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val) := by
    funext t
    exact rotheBalance_averageProfile_restrict hT hN f t
  rw [he]
  exact hm

private theorem rotheBalance_sourceAverageLp_ae {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {T : ℝ} (hT : 0 < T) (N : ℕ) (hN : 0 < N)
    (f : Lp E q (PParabolic.FunctionSpaces.timeMeasure T)) :
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceUniformTimeAverageLp hT hN f : ℝ → E) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
      PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceUniformTimeAverageProfile hT hN (fun x => f x) := by
  have hmem : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceUniformTimeAverageProfile hT hN (fun x => f x))
      q (PParabolic.FunctionSpaces.timeMeasure T) :=
    @rotheBalance_averageProfile_memLp E inferInstance inferInstance q T hT N hN
      (fun x => f x)
  have hclass : PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceUniformTimeAverageLp hT hN f =
      hmem.toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceUniformTimeAverageProfile hT hN (fun x => f x)) := by
    unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceUniformTimeAverageLp
    rfl
  exact hclass ▸ hmem.coeFn_toLp

private theorem rotheBalance_restriction_coe_ae {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {T : ℝ} (f : Lp E q (PParabolic.FunctionSpaces.timeMeasure T)) :
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp q T f : PParabolic.FunctionSpaces.Evolution.Time 0 T → E) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
      fun t => f t.val := by
  change (Lp.compMeasurePreserving (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving T) f : PParabolic.FunctionSpaces.Evolution.Time 0 T → E) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
      fun t => f t.val
  exact Lp.coeFn_compMeasurePreserving f (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving T)

private theorem rotheBalance_restrict_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {T : ℝ} (g : Lp E q (PParabolic.FunctionSpaces.timeMeasure T))
    (f : Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hgf : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => g t.val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] fun t => f t) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp q T g = f := by
  apply Lp.ext
  filter_upwards [rotheBalance_restriction_coe_ae g, hgf] with t hg hf
  exact hg.trans hf

private theorem rotheBalance_restrict_eq_XStar {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (g : d.XStar)
    (f : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
    (hgf : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => g t.val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      fun t => f t) :
    (@PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (StrongDual ℝ d.V) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceDualNormed d)
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceDualSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T g) = f := by
  apply Lp.ext
  have hrestr := @rotheBalance_restriction_coe_ae (StrongDual ℝ d.V)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceDualNormed d) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceDualSpace d) p.dual.q
    ⟨p.dual.q_one_lt.le⟩ d.T g
  filter_upwards [hrestr, hgf] with t hg hf
  exact hg.trans hf

private theorem rotheBalance_sourceAE_to_time {E : Type*} {T : ℝ}
    {f g : ℝ → E} (hfg : f =ᵐ[PParabolic.FunctionSpaces.timeMeasure T] g) :
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
      fun t => g t.val := by
  apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff (P := fun t => f t = g t)).mpr
  have hraw : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T, f t = g t := by
    filter_upwards [hfg] with t ht
    exact ht
  simpa only [PParabolic.FunctionSpaces.timeMeasure] using hraw

private theorem rotheBalance_cell_exists {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N) (t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T) :
    ∃ k : Fin N, t.val ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k := by
  let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex d.T_pos (show 0 < N by omega) t
  have htime := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem d.T_pos (show 0 < N by omega) t
  have hk : t.val ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k := by
    dsimp only [k]
    simpa [PParabolic.FunctionSpaces.Internal.Evolution.timeSlice, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau, PParabolic.FunctionSpaces.Internal.Evolution.uniformTime, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep,
      PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_val] using htime
  exact ⟨k, hk⟩

private noncomputable def rotheBalanceQPath {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N) : ℝ → StrongDual ℝ d.V :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6QDualElement d)

private def RotheBalanceQAveragePathEq {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N) : Prop :=
    letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQAverage d N hN t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      (fun t => rotheBalanceQPath d N hN t.val)

private theorem rotheBalanceQAverage_ae {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) : RotheBalanceQAveragePathEq d N hN := by
  unfold RotheBalanceQAveragePathEq
  let qsrc := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6QDualElement d
  let qavg := @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceUniformTimeAverageLp (StrongDual ℝ d.V)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceDualNormed d) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceDualSpace d) p.dual.q
    ⟨p.dual.q_one_lt.le⟩ d.T d.T_pos N (show 0 < N by omega) qsrc
  have havg := @rotheBalance_sourceAverageLp_ae (StrongDual ℝ d.V)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceDualNormed d) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceDualSpace d) p.dual.q
    ⟨p.dual.q_one_lt.le⟩ d.T d.T_pos N (show 0 < N by omega) qsrc
  have hsub := (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving d.T).quasiMeasurePreserving.ae havg
  have hcomp : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQAverage d N hN t) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] fun t => qavg t.val := by
    change (Lp.compMeasurePreserving (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving d.T) qavg : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → StrongDual ℝ d.V) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] fun t => qavg t.val
    exact Lp.coeFn_compMeasurePreserving qavg (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving d.T)
  have hpath : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => qavg t.val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN qsrc t.val := by
    filter_upwards [hsub] with t ht
    calc
      qavg t.val = @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceUniformTimeAverageProfile (StrongDual ℝ d.V)
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceDualNormed d) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceDualSpace d) d.T d.T_pos N
          (Nat.lt_of_lt_of_le (by decide : 0 < 1) hN) (fun x => qsrc x) t.val := ht
      _ = rotheBalanceQPath d N hN t.val := by
        change _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN qsrc t.val
        exact congrFun (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceUniformTimeAverageProfile_eq_euler d N hN qsrc) t.val
  exact hcomp.trans hpath

private theorem rotheBalance_sourceCellEquation {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (hrel : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6EulerRelation d epsilon he N hN u) :
    (fun t : ℝ => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u t +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) t) =ᵐ[
        PParabolic.FunctionSpaces.timeMeasure d.T]
      @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceUniformTimeAverageProfile (StrongDual ℝ d.V) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceDualNormed d)
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceDualSpace d) d.T d.T_pos N
        (Nat.lt_of_lt_of_le (by decide : 0 < 1) hN)
        (fun x => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6QDualElement d x) := by
  have hinside : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, t ∈ Set.Ioo (0 : ℝ) d.T := by
    exact ae_restrict_mem (μ := volume) measurableSet_Ioo
  filter_upwards [hinside] with t ht
  let tt : Set.Ioc (0 : ℝ) d.T := ⟨t, ht.1, ht.2.le⟩
  have heuler := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDerivativeIdentity d epsilon he N hN u hrel.cell_eq tt
  change PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u t =
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6QDualElement d) t -
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) t at heuler
  have havg := congrFun (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceUniformTimeAverageProfile_eq_euler d N hN
    (fun x => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6QDualElement d x)) t
  calc
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u t +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) t =
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6QDualElement d) t -
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) t) +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) t :=
      congrArg (fun z : StrongDual ℝ d.V => z +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) t) heuler
    _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6QDualElement d) t := sub_add_cancel _ _
    _ = @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceUniformTimeAverageProfile (StrongDual ℝ d.V) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceDualNormed d)
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceDualSpace d) d.T d.T_pos N
        (Nat.lt_of_lt_of_le (by decide : 0 < 1) hN)
        (fun x => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6QDualElement d x) t := havg.symm

private theorem rotheBalance_add_congr {E : Type*} [Add E]
    {a b c d : E} (hab : a = b) (hcd : c = d) : a + c = b + d := by
  calc
    a + c = b + c := congrArg (fun x : E => x + c) hab
    _ = b + d := congrArg (fun y : E => b + y) hcd


private theorem rotheBalance_timeRows {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V)
    (hcanonical : ∀ j, u j = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (j + 1) (by omega))
    (σ : ℕ → ℕ) :
    letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
    ∀ j, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceEulerDStepLp d (σ j + 1) (by omega) (u (σ j)) +
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp d epsilon he (σ j + 1) (by omega) (u (σ j)) =
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQAverage d (σ j + 1) (by omega) := by
  intro j
  let N := σ j + 1
  have hN : 1 ≤ N := by dsimp [N]; omega
  let w := u (σ j)
  have hrel : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6EulerRelation d epsilon he N hN w := by
    have huniq := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots_relation hn d epsilon he (σ j + 1) (by omega)
    rw [← hcanonical (σ j)] at huniq
    exact huniq
  have hd := rotheBalanceDStepLp_ae_cells d N hN w
  have hb := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp_ae d epsilon he N hN w
  have hq : RotheBalanceQAveragePathEq d N hN := rotheBalanceQAverage_ae d N hN
  apply Lp.ext
  filter_upwards [hd, hb, hq,
    Lp.coeFn_add (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceEulerDStepLp d N hN w) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp d epsilon he N hN w)]
      with t hdt hbt hqt hadd
  calc
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceEulerDStepLp d N hN w + PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp d epsilon he N hN w) t =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceEulerDStepLp d N hN w t + PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp d epsilon he N hN w t := hadd
    _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN w t.val +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN w) t.val :=
      rotheBalance_add_congr hdt hbt
    _ = rotheBalanceQPath d N hN t.val := by
      let tt : Set.Ioc (0 : ℝ) d.T := ⟨t.val, ⟨t.property.1, t.property.2.le⟩⟩
      have heuler := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDerivativeIdentity d epsilon he N hN w hrel.cell_eq tt
      change PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN w t.val =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6QDualElement d) t.val -
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN w) t.val at heuler
      calc
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN w t.val +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN w) t.val =
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6QDualElement d) t.val -
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN w) t.val) +
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN w) t.val :=
          congrArg (fun z : StrongDual ℝ d.V => z +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN w) t.val) heuler
        _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6QDualElement d) t.val := sub_add_cancel _ _
    _ = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQAverage d N hN t := hqt.symm

private theorem rotheBalance_sourceRows {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V)
    (hcanonical : ∀ j, u j = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (j + 1) (by omega))
    (b der : ℕ → d.XStar)
    (hbID : ∀ j, (b j : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d (j + 1) (by omega)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he (j + 1) (by omega) (u j)))
    (hderID : ∀ j, (der j : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d (j + 1) (by omega) (u j)) (σ : ℕ → ℕ) :
    letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
    ∀ j, der (σ j) + b (σ j) =
      @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceUniformTimeAverageLp (StrongDual ℝ d.V)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩
        d.T d.T_pos (σ j + 1) (by omega) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6QDualElement d) := by
  intro j
  let N := σ j + 1
  have hN : 1 ≤ N := by dsimp [N]; omega
  let w := u (σ j)
  have hrel : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6EulerRelation d epsilon he N hN w := by
    have huniq := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots_relation hn d epsilon he
      (σ j + 1) (by omega)
    rw [← hcanonical (σ j)] at huniq
    exact huniq
  have hpath := rotheBalance_sourceCellEquation d epsilon he N hN w hrel
  have hder := hderID (σ j)
  have hbpath := hbID (σ j)
  have havg := @rotheBalance_sourceAverageLp_ae (StrongDual ℝ d.V)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceDualNormed d) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceDualSpace d) p.dual.q
    ⟨p.dual.q_one_lt.le⟩ d.T d.T_pos N (by omega) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6QDualElement d)
  apply Lp.ext
  have hadd : (der (σ j) + b (σ j) : d.XStar) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      fun t => der (σ j) t + b (σ j) t := Lp.coeFn_add (der (σ j)) (b (σ j))
  filter_upwards [hadd, hder, hbpath, hpath, havg] with t hadd hd hb hp ha
  calc
    (der (σ j) + b (σ j)) t = der (σ j) t + b (σ j) t := hadd
    _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN w t +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN w) t :=
      rotheBalance_add_congr hd hb
    _ = @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceUniformTimeAverageProfile (StrongDual ℝ d.V)
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceDualNormed d) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceDualSpace d) d.T d.T_pos N
        (Nat.lt_of_lt_of_le (by decide : 0 < 1) hN)
        (fun x => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6QDualElement d x) t := hp
    _ = @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceUniformTimeAverageLp (StrongDual ℝ d.V)
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceDualNormed d) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceDualSpace d) p.dual.q
        ⟨p.dual.q_one_lt.le⟩ d.T d.T_pos N
        (Nat.lt_of_lt_of_le (by decide : 0 < 1) hN)
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6QDualElement d) t := ha.symm

private theorem rotheBalance_sourceScalarLimit {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (σ : ℕ → ℕ) (D B qsrc : d.XStar) (der b : ℕ → d.XStar)
    (hσ : StrictMono σ)
    (hderWeak : ∀ L : StrongDual ℝ d.XStar,
      Tendsto (fun j => L (der (σ j))) atTop (𝓝 (L D)))
    (hbWeak : ∀ L : StrongDual ℝ d.XStar,
      Tendsto (fun j => L (b (σ j))) atTop (𝓝 (L B)))
    (hsourceRows : letI : NormedAddCommGroup (StrongDual ℝ d.V) :=
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
      letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
      ∀ j, der (σ j) + b (σ j) =
        @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceUniformTimeAverageLp (StrongDual ℝ d.V)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩
          d.T d.T_pos (σ j + 1) (by omega) qsrc) :
    ∀ L : StrongDual ℝ d.XStar, L (D + B) = L qsrc := by
  have hmesh : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 d.T (σ j + 1)) atTop (𝓝 0) :=
    (PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.tendsto_uniformStep_succ 0 d.T).comp hσ.tendsto_atTop
  have havgLimit := (@PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_sourceUniformTimeAverageLp_tendsto
    (StrongDual ℝ d.V) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceDualNormed d) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheBalanceDualSpace d)
    inferInstance p.dual.q ⟨p.dual.q_one_lt.le⟩ p.dual.q_lt_top.ne
    d.T d.T_pos (fun j => σ j + 1) (fun _ => by omega) hmesh qsrc).2
  have hscalar : ∀ L : StrongDual ℝ d.XStar, L (D + B) = L qsrc := by
    intro L
    have hseq : Tendsto (fun j => L (der (σ j) + b (σ j))) atTop
        (𝓝 (L (D + B))) := by
      have hD := hderWeak L
      have hB := hbWeak L
      simpa only [ContinuousLinearMap.map_add] using hD.add hB
    have hseqAvg : Tendsto (fun j => L (der (σ j) + b (σ j))) atTop
        (𝓝 (L qsrc)) := by
      have hmap := (L.continuous.tendsto qsrc).comp havgLimit
      exact hmap.congr (fun j => (congrArg L (hsourceRows j)).symm)
    exact tendsto_nhds_unique hseq hseqAvg
  exact hscalar

private theorem rotheBalance_sourceLimit {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (D B qsrc : d.XStar)
    (hscalar : ∀ L : StrongDual ℝ d.XStar, L (D + B) = L qsrc) : D + B = qsrc := by
  by_contra hne
  have hnonzero : D + B - qsrc ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨L, _hLnorm, hL⟩ := exists_dual_vector ℝ
    (D + B - qsrc) (norm_ne_zero_iff.mpr hnonzero)
  have hscalarL := hscalar L
  have hpair : L (D + B) - L qsrc = ‖D + B - qsrc‖ := by
    calc
      L (D + B) - L qsrc = L (D + B - qsrc) := (L.map_sub (D + B) qsrc).symm
      _ = ‖D + B - qsrc‖ := hL
  have hpos : 0 < ‖D + B - qsrc‖ := norm_pos_iff.mpr hnonzero
  linarith

/-- The source family satisfies its cell balance and the common weak limits
identify the source dual equation. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_c6_common_balance {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (C : ℝ) (_hC : 0 ≤ C)
    (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V)
    (bar hat : ℕ → d.X) (b der : ℕ → d.XStar)
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hcanonical : ∀ j, u j = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceUniqueEulerKnots hn d epsilon he (j + 1) (by omega))
    (_hbarID : ∀ j, (bar j : ℝ → d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d (j + 1) (by omega) (u j))
    (_hhatID : ∀ j, (fun t => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d ((hat j : ℝ → d.V) t)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d (j + 1) (by omega) (u j))
    (hbID : ∀ j, (b j : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d (j + 1) (by omega)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he (j + 1) (by omega) (u j)))
    (hderID : ∀ j, (der j : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d (j + 1) (by omega) (u j))
    (_herrID : ∀ j, (err j : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d (j + 1) (by omega) (u j) t -
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d (j + 1) (by omega) (u j) t)))
    (_hbarBound : ∀ j, ‖bar j‖ ≤ max C (Real.rpow C (1 / p.val)))
    (_hhatBound : ∀ j, ‖hat j‖ ≤ max C (Real.rpow C (1 / p.val)))
    (_hderBound : ∀ j, ‖der j‖ ≤ max C (Real.rpow C (1 / p.val)))
    (_hbBound : ∀ j, ‖b j‖ ≤ max C (Real.rpow C (1 / p.val)))
    (_hgap : Tendsto (fun j => ‖PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (hat j - bar j)‖) atTop (𝓝 0))
    (_herrLim : Tendsto (fun j => ‖err j‖) atTop (𝓝 0))
    (σ : ℕ → ℕ) (U : d.X) (D B : d.XStar)
    (hcommon : StrictMono σ ∧
      (∀ L : StrongDual ℝ d.X, Tendsto (fun j => L (bar (σ j))) atTop (𝓝 (L U))) ∧
      (∀ L : StrongDual ℝ d.X, Tendsto (fun j => L (hat (σ j))) atTop (𝓝 (L U))) ∧
      (∀ L : StrongDual ℝ d.XStar, Tendsto (fun j => L (der (σ j))) atTop (𝓝 (L D))) ∧
      (∀ L : StrongDual ℝ d.XStar, Tendsto (fun j => L (b (σ j))) atTop (𝓝 (L B)))) :
    D + B = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d) ∧
    (letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
     letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
     ∀ j, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceEulerDStepLp d (σ j + 1) (by omega) (u (σ j)) +
       PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerBStepLp d epsilon he (σ j + 1) (by omega) (u (σ j)) =
         PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceEulerQAverage d (σ j + 1) (by omega)) := by
  have hrows := Wiener.Resolutivity.Obstacle.rotheBalance_timeRows hn d epsilon he u hcanonical σ
  have hσ : StrictMono σ := hcommon.1
  have hderWeak := hcommon.2.2.2.1
  have hbWeak := hcommon.2.2.2.2
  let qsrc : d.XStar := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6QDualElement d
  have hsourceRows := Wiener.Resolutivity.Obstacle.rotheBalance_sourceRows hn d epsilon he u hcanonical b der hbID hderID σ
  have hscalar := Wiener.Resolutivity.Obstacle.rotheBalance_sourceScalarLimit d σ D B qsrc der b hσ hderWeak hbWeak hsourceRows
  have htarget0 := Wiener.Resolutivity.Obstacle.rotheBalance_sourceLimit d D B qsrc hscalar
  have htarget : D + B = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d) := by
    simpa only [qsrc, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6QDualElement] using htarget0
  exact ⟨htarget, hrows⟩

end Wiener.Resolutivity.Obstacle
end
