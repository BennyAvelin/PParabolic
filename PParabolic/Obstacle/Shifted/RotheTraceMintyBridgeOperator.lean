/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RotheSourceGoodNemytskii
import PParabolic.Existence.Rothe.Legacy.RotheLpNemytskiiContinuity
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped ENNReal Topology
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainVNormed PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainVSpace
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainDualNormed PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainDualSpace
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodGraphModule PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodGraphBounded
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodGraphDualModule PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodGraphDualBounded
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodPrimalLpAdd PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodPrimalLpSpace
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDualLpAdd PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDualLpSpace
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodSourceXAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainVNormed d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodSourceXSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainVNormed d) ℝ inferInstance (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainVSpace d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodSourceDualAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainDualNormed d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodSourceDualSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainDualNormed d) ℝ inferInstance
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainDualSpace d) ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodSourceXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodSourceXSpace d).toModule
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodSourceDualModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.XStar := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodSourceDualSpace d).toModule
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodPrimalLpModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ (Lp d.V p.q (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeMeasure d)) := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodPrimalLpSpace d).toModule
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDualLpModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeMeasure d)) :=
  (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDualLpSpace d).toModule

private theorem rotheSourceOperator_restriction {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (F : d.X → d.XStar)
    (hF : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d,
        (F u).1 t = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht (u.1 t))
    (u : d.X) :
    Lp.compMeasurePreserving Subtype.val (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTime_measurePreserving d) (F u) =
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeNemytskii d epsilon he
        (Lp.compMeasurePreserving Subtype.val (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTime_measurePreserving d) u) := by
  let Rv := Lp.compMeasurePreserving (E := d.V) (p := p.q)
    Subtype.val (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTime_measurePreserving d)
  have hFgood := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTime_measurePreserving d).quasiMeasurePreserving.ae (hF u)
  have hNu : (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeNemytskii d epsilon he (Rv u) :
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RotheSourceGoodTime d → StrongDual ℝ d.V) =ᵐ[PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeMeasure d]
      fun t => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeB d epsilon he t (Rv u t) :=
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeB_memLp d epsilon he (Rv u)).coeFn_toLp
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (F u)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTime_measurePreserving d),
    Lp.coeFn_compMeasurePreserving u (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTime_measurePreserving d),
    hFgood, hNu] with t hdf hrv hFt hNt
  have hf := hFt (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTime_valid d t)
  exact hdf.trans (hf.trans
    ((congrArg (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeB d epsilon he t) hrv).symm.trans hNt.symm))

/-- Every source-time operator with the source common-time formula is norm-continuous. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceOperator_continuous {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (F : d.X → d.XStar)
    (hF : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d,
        (F u).1 t = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht (u.1 t)) :
    Continuous F := by
  let Rv : d.X →ₗᵢ[ℝ] Lp d.V p.q (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeMeasure d) :=
    Lp.compMeasurePreservingₗᵢ (E := d.V) (p := p.q) ℝ Subtype.val
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTime_measurePreserving d)
  let Rd : d.XStar →ₗᵢ[ℝ]
      Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeMeasure d) :=
    Lp.compMeasurePreservingₗᵢ (E := StrongDual ℝ d.V) (p := p.dual.q) ℝ Subtype.val
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTime_measurePreserving d)
  have hEq : (fun u => Rd (F u)) = fun u =>
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeNemytskii d epsilon he (Rv u) := by
    funext u
    exact Wiener.Resolutivity.Obstacle.rotheSourceOperator_restriction d epsilon he F hF u
  apply Rd.isometry.isEmbedding.isInducing.continuous_iff.mpr
  change Continuous (fun u => Rd (F u))
  have hc : Continuous (fun u : d.X =>
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeNemytskii d epsilon he (Rv u)) :=
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeNemytskii_continuous d epsilon he).comp Rv.continuous
  exact (congrArg (fun g : d.X →
    Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeMeasure d) => Continuous g) hEq).mpr hc

/-- Pointwise monotonicity integrates on the original source-time spaces. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceOperator_monotone {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (F : d.X → d.XStar)
    (hF : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d,
        (F u).1 t = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht (u.1 t))
    (u v : d.X) :
    0 ≤ ∫ t, (F u - F v).1 t ((u-v).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  apply integral_nonneg_of_ae
  filter_upwards [hF u, hF v, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime_ae d,
    Lp.coeFn_sub (F u) (F v), Lp.coeFn_sub u v] with t hut hvt ht hdual hval
  have hOp : (F u).1 t - (F v).1 t =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht (u.1 t) -
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht (v.1 t) :=
    congrArg₂ (fun a b : StrongDual ℝ d.V => a-b) (hut ht) (hvt ht)
  have hleft : (F u - F v).1 t ((u-v).1 t) =
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht (u.1 t) -
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht (v.1 t)) (u.1 t-v.1 t) :=
    (congrArg₂ (fun (a : StrongDual ℝ d.V) (w : d.V) => a w) hdual hval).trans
      (congrArg (fun a : StrongDual ℝ d.V => a (u.1 t-v.1 t)) hOp)
  exact (congrArg (fun x : ℝ => 0 ≤ x) hleft).mpr
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheCommonSourceBAtValidTime_monotone d epsilon he t ht (u.1 t) (v.1 t))

end Wiener.Resolutivity.Obstacle
end
