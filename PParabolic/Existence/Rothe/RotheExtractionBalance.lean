/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheTracesQ
public import PParabolic.Existence.Rothe.RotheTracesData
public import PParabolic.Existence.Rothe.RotheUniqueEuler
public import PParabolic.Existence.Rothe.RotheSourceWeakCommon
public import PParabolic.Existence.Rothe.EulerBarDualMoments
import PParabolic.FunctionSpaces.TimeDependent.StrongTimeAveraging
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Basic step and averaging facts used in the Rothe balance argument. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators
open Wiener.Evolution Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceGraphAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceGraphSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceXAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceGraphAdd d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceXSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceGraphAdd d) ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceGraphSpace d)
    ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceXModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.X :=
  (PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceXSpace d).toModule
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceXStarAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualAdd d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceXStarSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualAdd d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualSpace d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceXStarModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.XStar :=
  (PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceXStarSpace d).toModule

/-- The source Euler derivative class agrees with the derivative step path. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheBalanceDStepLp_ae_cells {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) :
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d N hN u t) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u t.val) := by
  have hclass := PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp_ae d N hN u
  have hderReal : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) d.T),
      PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u t = PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d N hN u t := by
    have hder := PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath_eq_deriv_ae d N hN u
    filter_upwards [hder] with t ht
    change PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u t =
      PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (deriv (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u) t) at ht
    exact ht
  have hstep : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T,
      PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u t.val = PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d N hN u t.val :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hderReal
  have hpath : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u t.val) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d N hN u t.val) := hstep
  exact hclass.trans hpath.symm

/-- The ambient uniform average profile restricts to the time subtype profile. -/
private theorem rotheBalance_averageProfile_restrict {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} (hT : 0 < T)
    {N : ℕ} (hN : 0 < N) (f : ℝ → E) (t : PParabolic.FunctionSpaces.Evolution.Time 0 T) :
    PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageProfile hT hN f t.val =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hT hN (fun x : PParabolic.FunctionSpaces.Evolution.Time 0 T => f x.val) t :=
  PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageProfile_restrict hT hN f t

/-- A uniform average profile belongs to every Bochner `Lp` class. -/
private theorem rotheBalance_averageProfile_memLp {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℝ≥0∞}
    {T : ℝ} (hT : 0 < T) (N : ℕ) (hN : 0 < N) (f : ℝ → E) :
    MemLp (PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageProfile hT hN f) q (PParabolic.FunctionSpaces.timeMeasure T) :=
  PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageProfile_memLp hT (N := N) hN f

/-- The source average `Lp` representative is the uniform average profile a.e. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheBalance_sourceAverageLp_ae {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {T : ℝ} (hT : 0 < T) (N : ℕ) (hN : 0 < N)
    (f : Lp E q (PParabolic.FunctionSpaces.timeMeasure T)) :
    (PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageLp hT hN f : ℝ → E) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
      PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageProfile hT hN (fun x => f x) := by
  have hmem : MemLp (PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageProfile hT hN (fun x => f x))
      q (PParabolic.FunctionSpaces.timeMeasure T) :=
    @Wiener.Existence.Rothe.rotheBalance_averageProfile_memLp E inferInstance inferInstance q T hT N hN
      (fun x => f x)
  have hclass : PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageLp hT hN f =
      hmem.toLp (PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageProfile hT hN (fun x => f x)) := by
    unfold PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageLp
    rfl
  exact hclass ▸ hmem.coeFn_toLp

/-- The generic source time profile is the Euler piecewise-constant path. -/
private theorem rotheBalance_averageProfile_eq_eulerPath_t55 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (f : ℝ → StrongDual ℝ d.V) :
    @PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageProfile (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualAdd d) (PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualSpace d)
      d.T d.T_pos N (by omega) f = PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN f := by
  funext t
  simp only [PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageProfile, PParabolic.Existence.Internal.Existence.Rothe.eulerPPath, PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage,
    PParabolic.Existence.Internal.Existence.Rothe.eulerCell, PParabolic.FunctionSpaces.Internal.Evolution.uniformTime, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep, PParabolic.Existence.Internal.Existence.Rothe.eulerTau, zero_add, Nat.cast_add,
    Nat.cast_one, Fin.val_castSucc, Fin.val_succ, sub_zero]
  apply Finset.sum_congr rfl
  intro k hk
  congr 1

/-- The piecewise-constant path of source Euler averages. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheBalanceQPath {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N) :
    ℝ → StrongDual ℝ d.V :=
  PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerC6QDualElement d)

/-- The time-subtype source average agrees almost everywhere with its path. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.RotheBalanceQAveragePathEq {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N) : Prop :=
  letI : NormedAddCommGroup (StrongDual ℝ d.V) :=
    PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualAdd d
  letI : NormedSpace ℝ (StrongDual ℝ d.V) :=
    PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualSpace d
  (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQAverage d N hN t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
    (fun t => PParabolic.Existence.Internal.Existence.Rothe.rotheBalanceQPath d N hN t.val)

/-- The source Euler class and its path representative agree almost everywhere. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheBalanceQAverage_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N) :
    PParabolic.Existence.Internal.Existence.Rothe.RotheBalanceQAveragePathEq d N hN := by
  unfold PParabolic.Existence.Internal.Existence.Rothe.RotheBalanceQAveragePathEq
  let qsrc := PParabolic.Existence.Internal.Existence.Rothe.eulerC6QDualElement d
  let qavg := @PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageLp (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualAdd d) (PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualSpace d) p.dual.q
    ⟨p.dual.q_one_lt.le⟩ d.T d.T_pos N (show 0 < N by omega) qsrc
  have havg := @PParabolic.Existence.Internal.Existence.Rothe.rotheBalance_sourceAverageLp_ae (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualAdd d) (PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualSpace d) p.dual.q
    ⟨p.dual.q_one_lt.le⟩ d.T d.T_pos N (show 0 < N by omega) qsrc
  have hsub := (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving d.T).quasiMeasurePreserving.ae havg
  have hcomp : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQAverage d N hN t) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] fun t => qavg t.val := by
    change (Lp.compMeasurePreserving (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ)
      (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving d.T) qavg :
      PParabolic.FunctionSpaces.Evolution.Time 0 d.T → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] fun t => qavg t.val
    exact Lp.coeFn_compMeasurePreserving qavg (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving d.T)
  have hpath : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => qavg t.val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      fun t => PParabolic.Existence.Internal.Existence.Rothe.rotheBalanceQPath d N hN t.val := by
    filter_upwards [hsub] with t ht
    calc
      qavg t.val = @PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageProfile (StrongDual ℝ d.V)
          (PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualAdd d) (PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualSpace d)
          d.T d.T_pos N (Nat.lt_of_lt_of_le (by decide : 0 < 1) hN)
          (fun x => qsrc x) t.val := ht
      _ = PParabolic.Existence.Internal.Existence.Rothe.rotheBalanceQPath d N hN t.val := by
        change _ = PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN qsrc t.val
        exact congrFun (Wiener.Existence.Rothe.rotheBalance_averageProfile_eq_eulerPath_t55 d N hN qsrc)
          t.val
  exact hcomp.trans hpath

/-- The derivative and obstacle-operator paths sum to the averaged source. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheBalance_sourceCellEquation {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (hrel : PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6EulerRelation d epsilon he N hN u) :
    (fun t : ℝ => PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u t +
      PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u) t) =ᵐ[
        PParabolic.FunctionSpaces.timeMeasure d.T]
      @PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageProfile (StrongDual ℝ d.V)
        (PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualAdd d) (PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualSpace d)
        d.T d.T_pos N (Nat.lt_of_lt_of_le (by decide : 0 < 1) hN)
        (fun x => PParabolic.Existence.Internal.Existence.Rothe.eulerC6QDualElement d x) := by
  have hinside : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, t ∈ Set.Ioo (0 : ℝ) d.T := by
    exact ae_restrict_mem (μ := volume) measurableSet_Ioo
  filter_upwards [hinside] with t ht
  let tt : Set.Ioc (0 : ℝ) d.T := ⟨t, ht.1, ht.2.le⟩
  have heuler := PParabolic.Existence.Internal.Existence.Rothe.eulerDerivativeIdentity d epsilon he N hN u hrel.cell_eq tt
  change PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u t =
    PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerC6QDualElement d) t -
      PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u) t at heuler
  have havg := congrFun
    (Wiener.Existence.Rothe.rotheBalance_averageProfile_eq_eulerPath_t55 d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerC6QDualElement d)) t
  calc
    PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u t +
        PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u) t =
        (PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerC6QDualElement d) t -
          PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u) t) +
          PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u) t :=
      congrArg (fun z : StrongDual ℝ d.V => z +
        PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u) t) heuler
    _ = PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerC6QDualElement d) t := sub_add_cancel _ _
    _ = @PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageProfile (StrongDual ℝ d.V)
        (PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualAdd d) (PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualSpace d)
        d.T d.T_pos N (Nat.lt_of_lt_of_le (by decide : 0 < 1) hN)
        (fun x => PParabolic.Existence.Internal.Existence.Rothe.eulerC6QDualElement d x) t := havg.symm

/-- Addition preserves equality of representatives. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheBalance_add_congr {E : Type*} [Add E]
    {a b c d : E} (hab : a = b) (hcd : c = d) : a + c = b + d := by
  calc
    a + c = b + c := congrArg (fun x : E => x + c) hab
    _ = b + d := congrArg (fun y : E => b + y) hcd

/-- Each Euler row balances in the time-dual Bochner space. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheBalance_timeRows {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V)
    (hcanonical : ∀ j, u j = PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (j + 1)
      (Nat.le_add_left 1 j)) (σ : ℕ → ℕ) :
    letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualAdd d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualSpace d
    ∀ j, PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d (σ j + 1) (by omega) (u (σ j)) +
      PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he (σ j + 1) (by omega) (u (σ j)) =
        PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQAverage d (σ j + 1) (by omega) := by
  intro j
  let N := σ j + 1
  have hN : 1 ≤ N := by dsimp [N]; omega
  let w := u (σ j)
  have hrel : PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6EulerRelation d epsilon he N hN w := by
    have huniq := PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots_relation hn d epsilon he (σ j + 1) (by omega)
    rw [← hcanonical (σ j)] at huniq
    exact huniq
  have hd := PParabolic.Existence.Internal.Existence.Rothe.rotheBalanceDStepLp_ae_cells d N hN w
  have hb := PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp_ae d epsilon he N hN w
  have hq : PParabolic.Existence.Internal.Existence.Rothe.RotheBalanceQAveragePathEq d N hN := PParabolic.Existence.Internal.Existence.Rothe.rotheBalanceQAverage_ae d N hN
  apply Lp.ext
  filter_upwards [hd, hb, hq,
    Lp.coeFn_add (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d N hN w) (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he N hN w)]
      with t hdt hbt hqt hadd
  calc
    (PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d N hN w + PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he N hN w) t =
        PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d N hN w t + PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he N hN w t := hadd
    _ = PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN w t.val +
        PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN w) t.val :=
      PParabolic.Existence.Internal.Existence.Rothe.rotheBalance_add_congr hdt hbt
    _ = PParabolic.Existence.Internal.Existence.Rothe.rotheBalanceQPath d N hN t.val := by
      let tt : Set.Ioc (0 : ℝ) d.T :=
        ⟨t.val, ⟨t.property.1, t.property.2.le⟩⟩
      have heuler := PParabolic.Existence.Internal.Existence.Rothe.eulerDerivativeIdentity d epsilon he N hN w hrel.cell_eq tt
      change PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN w t.val =
        PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerC6QDualElement d) t.val -
          PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN w) t.val at heuler
      calc
        PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN w t.val +
            PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN w) t.val =
            (PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerC6QDualElement d) t.val -
              PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN w) t.val) +
              PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN w) t.val :=
          congrArg (fun z : StrongDual ℝ d.V => z +
            PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN w) t.val) heuler
        _ = PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerC6QDualElement d) t.val := sub_add_cancel _ _
    _ = PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQAverage d N hN t := hqt.symm

/-- The source-row balance passes to the common weak limits. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheBalance_sourceRows {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V)
    (hcanonical : ∀ j, u j = PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (j + 1)
      (Nat.le_add_left 1 j))
    (b der : ℕ → d.XStar)
    (hbID : ∀ j, (b j : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d (j + 1) (Nat.le_add_left 1 j)
        (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he (j + 1) (Nat.le_add_left 1 j) (u j)))
    (hderID : ∀ j, (der j : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d (j + 1) (Nat.le_add_left 1 j) (u j)) (σ : ℕ → ℕ) :
    letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualAdd d
    letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualSpace d
    ∀ j, der (σ j) + b (σ j) =
      @PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageLp (StrongDual ℝ d.V)
        (PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualAdd d) (PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualSpace d)
        p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T d.T_pos (σ j + 1) (by omega)
        (PParabolic.Existence.Internal.Existence.Rothe.eulerC6QDualElement d) := by
  intro j
  let N := σ j + 1
  have hN : 1 ≤ N := by dsimp [N]; omega
  let w := u (σ j)
  have hrel : PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6EulerRelation d epsilon he N hN w := by
    have huniq := PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots_relation hn d epsilon he (σ j + 1) (by omega)
    rw [← hcanonical (σ j)] at huniq
    exact huniq
  have hpath := PParabolic.Existence.Internal.Existence.Rothe.rotheBalance_sourceCellEquation d epsilon he N hN w hrel
  have hder := hderID (σ j)
  have hbpath := hbID (σ j)
  have havg := @PParabolic.Existence.Internal.Existence.Rothe.rotheBalance_sourceAverageLp_ae (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualAdd d) (PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualSpace d) p.dual.q
    ⟨p.dual.q_one_lt.le⟩ d.T d.T_pos N (by omega) (PParabolic.Existence.Internal.Existence.Rothe.eulerC6QDualElement d)
  apply Lp.ext
  have hadd : (der (σ j) + b (σ j) : d.XStar) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      fun t => der (σ j) t + b (σ j) t := Lp.coeFn_add (der (σ j)) (b (σ j))
  filter_upwards [hadd, hder, hbpath, hpath, havg] with t hadd hd hb hp ha
  calc
    (der (σ j) + b (σ j)) t = der (σ j) t + b (σ j) t := hadd
    _ = PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN w t +
        PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN w) t :=
      PParabolic.Existence.Internal.Existence.Rothe.rotheBalance_add_congr hd hb
    _ = @PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageProfile (StrongDual ℝ d.V)
        (PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualAdd d) (PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualSpace d)
        d.T d.T_pos N (Nat.lt_of_lt_of_le (by decide : 0 < 1) hN)
        (fun x => PParabolic.Existence.Internal.Existence.Rothe.eulerC6QDualElement d x) t := hp
    _ = @PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageLp (StrongDual ℝ d.V)
        (PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualAdd d) (PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualSpace d)
        p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T d.T_pos N
        (Nat.lt_of_lt_of_le (by decide : 0 < 1) hN)
        (PParabolic.Existence.Internal.Existence.Rothe.eulerC6QDualElement d) t := ha.symm

/-- Scalar testing identifies the source sum at the weak limit. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheBalance_sourceScalarLimit {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (σ : ℕ → ℕ) (D B qsrc : d.XStar)
    (der b : ℕ → d.XStar) (hσ : StrictMono σ)
    (hderWeak : ∀ L : StrongDual ℝ d.XStar,
      Tendsto (fun j => L (der (σ j))) atTop (𝓝 (L D)))
    (hbWeak : ∀ L : StrongDual ℝ d.XStar,
      Tendsto (fun j => L (b (σ j))) atTop (𝓝 (L B)))
    (hsourceRows :
      letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualAdd d
      letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualSpace d
      ∀ j, der (σ j) + b (σ j) =
        @PParabolic.Existence.Internal.Existence.Rothe.sourceUniformTimeAverageLp (StrongDual ℝ d.V)
          (PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualAdd d) (PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualSpace d)
          p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T d.T_pos (σ j + 1) (by omega) qsrc) :
    ∀ L : StrongDual ℝ d.XStar, L (D + B) = L qsrc := by
  have hmesh : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStep 0 d.T (σ j + 1)) atTop (𝓝 0) :=
    (PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.tendsto_uniformStep_succ 0 d.T).comp hσ.tendsto_atTop
  have havgLimit := (@PParabolic.Existence.Internal.Existence.Rothe.rothe_sourceUniformTimeAverageLp_tendsto
    (StrongDual ℝ d.V) (PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualAdd d) (PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualSpace d)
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

/-- Continuous linear functionals separate distinct source-time dual elements. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheBalance_sourceLimit {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (D B qsrc : d.XStar)
    (hscalar : ∀ L : StrongDual ℝ d.XStar, L (D + B) = L qsrc) :
    D + B = qsrc := by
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

/-- The generic Euler family satisfies its cell balance and weak-limit source equation. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_c6_common_balance {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (C : ℝ) (_hC : 0 ≤ C)
    (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V)
    (bar hat : ℕ → d.X) (b der : ℕ → d.XStar)
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hcanonical : ∀ j, u j = PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (j + 1)
      (by omega))
    (_hbarID : ∀ j, (bar j : ℝ → d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d (j + 1) (by omega) (u j))
    (_hhatID : ∀ j, (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d ((hat j : ℝ → d.V) t)) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure d.T] PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (j + 1) (by omega) (u j))
    (hbID : ∀ j, (b j : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d (j + 1) (by omega)
        (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he (j + 1) (by omega) (u j)))
    (hderID : ∀ j, (der j : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d (j + 1) (by omega) (u j))
    (_herrID : ∀ j, (err j : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (j + 1) (by omega) (u j) t -
        PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d (j + 1) (by omega) (u j) t)))
    (_hbarBound : ∀ j, ‖bar j‖ ≤ max C (Real.rpow C (1 / p.val)))
    (_hhatBound : ∀ j, ‖hat j‖ ≤ max C (Real.rpow C (1 / p.val)))
    (_hderBound : ∀ j, ‖der j‖ ≤ max C (Real.rpow C (1 / p.val)))
    (_hbBound : ∀ j, ‖b j‖ ≤ max C (Real.rpow C (1 / p.val)))
    (_hgap : Tendsto (fun j => ‖PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (hat j - bar j)‖) atTop (𝓝 0))
    (_herrLim : Tendsto (fun j => ‖err j‖) atTop (𝓝 0))
    (σ : ℕ → ℕ) (U : d.X) (D B : d.XStar)
    (hcommon : StrictMono σ ∧
      (∀ L : StrongDual ℝ d.X,
        Tendsto (fun j => L (bar (σ j))) atTop (𝓝 (L U))) ∧
      (∀ L : StrongDual ℝ d.X,
        Tendsto (fun j => L (hat (σ j))) atTop (𝓝 (L U))) ∧
      (∀ L : StrongDual ℝ d.XStar,
        Tendsto (fun j => L (der (σ j))) atTop (𝓝 (L D))) ∧
      (∀ L : StrongDual ℝ d.XStar,
        Tendsto (fun j => L (b (σ j))) atTop (𝓝 (L B)))) :
    D + B = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d) ∧
    (letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualAdd d
     letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.extractionBalanceDualSpace d
     ∀ j, PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d (σ j + 1) (by omega) (u (σ j)) +
       PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he (σ j + 1) (by omega) (u (σ j)) =
         PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQAverage d (σ j + 1) (by omega)) := by
  have hrows := PParabolic.Existence.Internal.Existence.Rothe.rotheBalance_timeRows hn d epsilon he u hcanonical σ
  have hσ : StrictMono σ := hcommon.1
  have hderWeak := hcommon.2.2.2.1
  have hbWeak := hcommon.2.2.2.2
  let qsrc : d.XStar := PParabolic.Existence.Internal.Existence.Rothe.eulerC6QDualElement d
  have hsourceRows := PParabolic.Existence.Internal.Existence.Rothe.rotheBalance_sourceRows hn d epsilon he u hcanonical b der
    hbID hderID σ
  have hscalar := PParabolic.Existence.Internal.Existence.Rothe.rotheBalance_sourceScalarLimit d σ D B qsrc der b
    hσ hderWeak hbWeak hsourceRows
  have htarget0 := PParabolic.Existence.Internal.Existence.Rothe.rotheBalance_sourceLimit d D B qsrc hscalar
  have htarget : D + B = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d) := by
    simpa only [qsrc, PParabolic.Existence.Internal.Existence.Rothe.eulerC6QDualElement] using htarget0
  exact ⟨htarget, hrows⟩

end Wiener.Existence.Rothe
end
