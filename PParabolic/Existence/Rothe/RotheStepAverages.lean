/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheSourceTimeConstruction
public import PParabolic.Existence.Rothe.RotheSourceStepOperator
public import PParabolic.Existence.Rothe.RotheSourceTimeTransport
public import PParabolic.Existence.Rothe.RotheTracesData
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Source-time averages of the fixed generic Euler operator. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Wiener.Existence.Rothe
open Wiener.Evolution
open Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

private theorem rotheSetIntegralRestrict_t67 {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure ℝ) (s : Set ℝ) (f : ℝ → E) :
    (∫ t in s, f t ∂μ) =
      @MeasureTheory.integral ℝ E inferInstance inferInstance inferInstance
        (μ.restrict s) f := rfl

private theorem rotheTimeAverageSourceCellRestrict_t67 {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} (hT : 0 < T)
    {N : ℕ} (hN : 0 < N) (k : Fin N) (f : PParabolic.FunctionSpaces.Evolution.Time 0 T → E)
    (g : ℝ → E)
    (hfg : f =ᵐ[PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ)] fun t => g t.val) :
    PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hT hN f k =
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T N)⁻¹ •
        @MeasureTheory.integral ℝ E inferInstance inferInstance inferInstance
          ((PParabolic.FunctionSpaces.timeMeasure T).restrict
            (Ioc (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc).val
              (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ).val)) g := by
  have hi := @PParabolic.Existence.Internal.Existence.Rothe.rothe_timeAverage_source_cell E _ _ T hT N hN k f g hfg
  calc
    PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hT hN f k =
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T N)⁻¹ •
          ∫ t in Ioc (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc).val
            (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ).val, g t ∂PParabolic.FunctionSpaces.timeMeasure T := hi
    _ = (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T N)⁻¹ •
        @MeasureTheory.integral ℝ E inferInstance inferInstance inferInstance
          ((PParabolic.FunctionSpaces.timeMeasure T).restrict
            (Ioc (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc).val
              (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ).val)) g :=
      congrArg (fun z : E => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 T N)⁻¹ • z)
        (rotheSetIntegralRestrict_t67 (PParabolic.FunctionSpaces.timeMeasure T)
          (Ioc (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.castSucc).val
            (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hT hN k.succ).val) g)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheStepAverageGraphAdd_t67 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheStepAverageGraphSpace_t67 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheStepAverageDualAdd_t67 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheStepAverageDualSpace_t67 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheStepAverageXAdd_t67 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheStepAverageGraphAdd_t67 d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheStepAverageXSpace_t67 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheStepAverageGraphAdd_t67 d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rotheStepAverageGraphSpace_t67 d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheStepAverageXStarAdd_t67 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.rotheStepAverageDualAdd_t67 d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheStepAverageXStarSpace_t67 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.rotheStepAverageDualAdd_t67 d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rotheStepAverageDualSpace_t67 d) ⟨p.dual.q_one_lt.le⟩

/-- The canonical source-time operator selected by the existence and uniqueness
theorem. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceTimeOperator {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) : d.X → d.XStar :=
  Classical.choose (PParabolic.Existence.Internal.Existence.Rothe.exists_rothe_source_time_operator d epsilon he)

/-- The selected source-time operator has the common-time formula. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceTimeOperator_commonTime {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) :
    ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d,
        (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceTimeOperator d epsilon he u).1 t =
          PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht (u.1 t) :=
  (Classical.choose_spec (PParabolic.Existence.Internal.Existence.Rothe.exists_rothe_source_time_operator d epsilon he)).1

/-- Averaging the canonical fixed source-time operator on a step profile gives
the literal Euler cell averages. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_source_step_average {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (x : Fin N → d.V) :
    let Rd := @PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T
    @PParabolic.Existence.Internal.Existence.Rothe.rot144UniformTimeAverageLp (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) inferInstance p.dual.q
      ⟨p.dual.q_one_lt.le⟩ (show p.dual.q ≠ ∞ from ENNReal.ofReal_ne_top)
      0 d.T d.T_pos N (by omega)
      (Rd (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceTimeOperator d epsilon he
        ((@PParabolic.Existence.Internal.Existence.Rothe.rotheSourceTimeLiftLp d.V
          (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
          (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) p.q
          ⟨p.q_one_lt.le⟩ d.T)
          (@PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp d.V
            (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
            p.q ⟨p.q_one_lt.le⟩ d.T d.T_pos N (by omega) x)))) =
    @PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d) p.dual.q
      ⟨p.dual.q_one_lt.le⟩ d.T d.T_pos N (by omega)
      (fun k => PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
        (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (x k)) k) := by
  intro Rd
  letI : NormedAddCommGroup (StrongDual ℝ d.V) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (StrongDual ℝ d.V) := by
    exact PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
  let F := PParabolic.Existence.Internal.Existence.Rothe.rotheSourceTimeOperator d epsilon he
  let u : d.X :=
    (@PParabolic.Existence.Internal.Existence.Rothe.rotheSourceTimeLiftLp d.V
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) p.q
      ⟨p.q_one_lt.le⟩ d.T)
      (@PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp d.V
        (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
        p.q ⟨p.q_one_lt.le⟩ d.T d.T_pos N (by omega) x)
  have hu : @PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp d.V
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) p.q ⟨p.q_one_lt.le⟩ d.T u =
      @PParabolic.Existence.Internal.Existence.Rothe.rotheStepProfileLp d.V
        (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
        p.q ⟨p.q_one_lt.le⟩ d.T d.T_pos N (by omega) x :=
    @PParabolic.Existence.Internal.Existence.Rothe.rotheSourceTimeLiftLp_restrict d.V
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      p.q ⟨p.q_one_lt.le⟩ d.T _
  have hrep := PParabolic.Existence.Internal.Existence.Rothe.rothe_source_operator_on_step d epsilon he F
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceTimeOperator_commonTime d epsilon he) N (by omega) x u hu
  have hcell (k : Fin N) :
      @PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ d.V)
        (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
        (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) 0 d.T d.T_pos N (by omega)
        (fun t => (Rd (F u)).1 t) k =
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (x k)) k := by
    have hlocal : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => (Rd (F u)).1 t) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos (by omega) k.castSucc)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos (by omega) k.succ)]
        (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (x k) t.val) := by
      filter_upwards [ae_restrict_of_ae hrep,
        ae_restrict_mem (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _)] with t ht htk
      exact ht.trans (congrArg (fun z : d.V =>
        PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he z t.val)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell d.T_pos (by omega) x k t htk))
    have hi := @Wiener.Existence.Rothe.rotheTimeAverageSourceCellRestrict_t67 (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) d.T d.T_pos N (by omega) k
      (fun t => (Rd (F u)).1 t) (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (x k)) hlocal
    have hstep :
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 d.T N)⁻¹ •
            @MeasureTheory.integral ℝ (StrongDual ℝ d.V)
              (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
              (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) inferInstance
              ((PParabolic.FunctionSpaces.timeMeasure d.T).restrict
                (Ioc (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos (by omega) k.castSucc).val
                  (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos (by omega) k.succ).val))
              (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (x k)) =
          (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ •
            @MeasureTheory.integral ℝ (StrongDual ℝ d.V)
              (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
              (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) inferInstance
              ((PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k))
              (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (x k)) := by
      simp only [PParabolic.Existence.Internal.Existence.Rothe.eulerTau, PParabolic.Existence.Internal.Existence.Rothe.eulerCell, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep, PParabolic.FunctionSpaces.Internal.Evolution.uniformTime,
        zero_add, sub_zero, Fin.val_castSucc, Fin.val_succ,
        Nat.cast_add, Nat.cast_one]
    calc
      @PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ d.V)
          (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
          (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) 0 d.T d.T_pos N (by omega)
          (fun t => (Rd (F u)).1 t) k =
        (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ •
          @MeasureTheory.integral ℝ (StrongDual ℝ d.V)
            (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
            (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) inferInstance
            ((PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k))
            (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (x k)) := hi.trans hstep
      _ = PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (x k)) k := by
        rfl
  apply Lp.ext
  have hleft := @PParabolic.Existence.Internal.Existence.Rothe.rot144UniformTimeAverageLp_ae (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) inferInstance p.dual.q
    ⟨p.dual.q_one_lt.le⟩ (show p.dual.q ≠ ∞ from ENNReal.ofReal_ne_top)
    0 d.T d.T_pos N (by omega) (Rd (F u))
  have hright := (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile d.T_pos (by omega)
    (fun k => PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he (x k)) k)
    p.dual.q).coeFn_toLp
  filter_upwards [hleft, hright] with t hl hr
  exact hl.trans ((hcell (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex d.T_pos (by omega) t)).trans hr.symm)

end Wiener.Existence.Rothe
end
