/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheSourceGoodNemytskii
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Restriction, continuity, and monotonicity for source-time operators. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology Wiener.Existence.Rothe

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorVNormed {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V := inferInstance
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorVSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V := inferInstance
local instance (priority := 2000) _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorDualNormed {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
local instance (priority := 2000) _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorDualSeminormed {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : SeminormedAddCommGroup (StrongDual ℝ d.V) :=
  (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorDualNormed d).toSeminormedAddCommGroup
local instance (priority := 2000) _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorDualSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) := by
  letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorDualNormed d
  letI : SeminormedAddCommGroup (StrongDual ℝ d.V) :=
    PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorDualSeminormed d
  letI : NormedAddCommGroup d.V := PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorVNormed d
  letI : NormedSpace ℝ d.V := PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorVSpace d
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ d.V ℝ
    (inferInstance : SeminormedAddCommGroup d.V)
    inferInstance inferInstance inferInstance
    (inferInstance : NormedSpace ℝ d.V)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorVModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.V :=
  (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorVSpace d).toModule
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorVBounded {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : IsBoundedSMul ℝ d.V := by
  exact @NormedSpace.toIsBoundedSMul ℝ d.V inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorVNormed d).toSeminormedAddCommGroup
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorVSpace d)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorDualModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ (StrongDual ℝ d.V) :=
  (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorDualSpace d).toModule
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorDualBounded {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : IsBoundedSMul ℝ (StrongDual ℝ d.V) := by
  letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorDualNormed d
  letI : SeminormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorDualSeminormed d
  letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorDualSpace d
  exact IsBoundedSMul.of_norm_smul_le (fun r x => NormedSpace.norm_smul_le r x)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorXAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorVNormed d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorXSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorVNormed d) ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorVSpace d)
    ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorXStarAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorDualNormed d)
    ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorXStarSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorDualNormed d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorDualSpace d) ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorXModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.X :=
  (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorXSpace d).toModule
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorXStarModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.XStar :=
  (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorXStarSpace d).toModule
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorGoodPrimalLpAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    NormedAddCommGroup (Lp d.V p.q (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d)) :=
  @Lp.instNormedAddCommGroup (PParabolic.Existence.Internal.Existence.Rothe.RotheSourceGoodTime d) d.V inferInstance p.q
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d) (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorVNormed d)
    ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorGoodPrimalLpSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    NormedSpace ℝ (Lp d.V p.q (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d)) :=
  @Lp.instNormedSpace (PParabolic.Existence.Internal.Existence.Rothe.RotheSourceGoodTime d) d.V inferInstance p.q
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d) (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorVNormed d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorVSpace d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorGoodDualLpAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    NormedAddCommGroup
      (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d)) :=
  @Lp.instNormedAddCommGroup (PParabolic.Existence.Internal.Existence.Rothe.RotheSourceGoodTime d) (StrongDual ℝ d.V)
    inferInstance p.dual.q (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorDualNormed d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorGoodDualLpSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    NormedSpace ℝ
      (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d)) :=
  @Lp.instNormedSpace (PParabolic.Existence.Internal.Existence.Rothe.RotheSourceGoodTime d) (StrongDual ℝ d.V)
    inferInstance p.dual.q (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorDualNormed d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorDualSpace d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorPrimalGoodLpModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    Module ℝ (Lp d.V p.q (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d)) :=
  (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorGoodPrimalLpSpace d).toModule
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorDualGoodLpModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    Module ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d)) :=
  (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorGoodDualLpSpace d).toModule

/-- Restricting a source operator with the common-time formula gives the
source Nemytskii operator on the full-measure valid-time domain. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperator_restriction {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (F : d.X → d.XStar)
    (hF : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d,
        (F u).1 t = PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht (u.1 t))
    (u : d.X) :
    Lp.compMeasurePreserving Subtype.val (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTime_measurePreserving d)
        (F u) =
      PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeNemytskii d epsilon he
        (Lp.compMeasurePreserving Subtype.val
          (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTime_measurePreserving d) u) := by
  let Rv := Lp.compMeasurePreserving (E := d.V) (p := p.q)
    Subtype.val (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTime_measurePreserving d)
  have hFgood := (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTime_measurePreserving d).quasiMeasurePreserving.ae
    (hF u)
  have hNu : (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeNemytskii d epsilon he (Rv u) :
      PParabolic.Existence.Internal.Existence.Rothe.RotheSourceGoodTime d → StrongDual ℝ d.V) =ᵐ[PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d]
      fun t => PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeB d epsilon he t (Rv u t) :=
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeB_memLp d epsilon he (Rv u)).coeFn_toLp
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (F u)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTime_measurePreserving d),
    Lp.coeFn_compMeasurePreserving u (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTime_measurePreserving d),
    hFgood, hNu] with t hdf hrv hFt hNt
  have hf := hFt (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTime_valid d t)
  exact hdf.trans
    (hf.trans ((congrArg (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeB d epsilon he t) hrv).symm.trans hNt.symm))

/-- Every source-time operator with the common-time formula is
norm-continuous. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperator_continuous {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (F : d.X → d.XStar)
    (hF : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d,
        (F u).1 t = PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht (u.1 t)) :
    Continuous F := by
  letI : NormedAddCommGroup d.V := PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorVNormed d
  letI : NormedSpace ℝ d.V := PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorVSpace d
  letI : Module ℝ d.V := PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorVModule d
  letI : IsBoundedSMul ℝ d.V := PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorVBounded d
  letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorDualNormed d
  letI : SeminormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorDualSeminormed d
  letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorDualSpace d
  letI : Module ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorDualModule d
  letI : IsBoundedSMul ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperatorDualBounded d
  let Rv : d.X →ₗᵢ[ℝ]
      Lp d.V p.q (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d) :=
    Lp.compMeasurePreservingₗᵢ (E := d.V) (p := p.q) ℝ Subtype.val
      (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTime_measurePreserving d)
  let Rd : d.XStar →ₗᵢ[ℝ]
      Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d) :=
    Lp.compMeasurePreservingₗᵢ (E := StrongDual ℝ d.V) (p := p.dual.q) ℝ Subtype.val
      (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTime_measurePreserving d)
  have hEq : (fun u => Rd (F u)) = fun u =>
      PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeNemytskii d epsilon he (Rv u) := by
    funext u
    exact PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperator_restriction d epsilon he F hF u
  apply Rd.isometry.isEmbedding.isInducing.continuous_iff.mpr
  change Continuous (fun u => Rd (F u))
  have hc : Continuous (fun u : d.X =>
      PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeNemytskii d epsilon he (Rv u)) :=
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeNemytskii_continuous d epsilon he).comp Rv.continuous
  exact (congrArg (fun g : d.X →
    Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d) => Continuous g)
      hEq).mpr hc

/-- Pointwise monotonicity integrates on the original source-time spaces. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperator_monotone {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (F : d.X → d.XStar)
    (hF : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d,
        (F u).1 t = PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht (u.1 t))
    (u v : d.X) :
    0 ≤ ∫ t, (F u - F v).1 t ((u-v).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  apply integral_nonneg_of_ae
  filter_upwards [hF u, hF v, PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime_ae d,
    Lp.coeFn_sub (F u) (F v), Lp.coeFn_sub u v] with t hut hvt ht hdual hval
  have hOp : (F u).1 t - (F v).1 t =
      PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht (u.1 t) -
        PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht (v.1 t) :=
    congrArg₂ (fun a b : StrongDual ℝ d.V => a-b) (hut ht) (hvt ht)
  have hleft : (F u - F v).1 t ((u-v).1 t) =
      (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht (u.1 t) -
        PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht (v.1 t)) (u.1 t-v.1 t) :=
    (congrArg₂ (fun (a : StrongDual ℝ d.V) (w : d.V) => a w) hdual hval).trans
      (congrArg (fun a : StrongDual ℝ d.V => a (u.1 t-v.1 t)) hOp)
  exact (congrArg (fun x : ℝ => 0 ≤ x) hleft).mpr
    (PParabolic.Existence.Internal.Existence.Rothe.rotheCommonSourceBAtValidTime_monotone d epsilon he t ht
      (u.1 t) (v.1 t))

end Wiener.Existence.Rothe
end
