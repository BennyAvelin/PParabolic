/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheExtractionBalance
public import PParabolic.Existence.Rothe.RotheExtractionSum
public import PParabolic.Existence.Rothe.RotheExtractionSourceFamilyFolded
import PParabolic.FunctionSpaces.TimeDependent.StrongTimeAveraging
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Assemble the generic cell and weak-limit balances. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
open Wiener.Evolution
open Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx3BalanceVNormedGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx3BalanceVSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx3BalanceDualNormed {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx3BalanceDualSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx3BalanceXNormed {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rx3BalanceVNormedGroup d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx3BalanceXSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rx3BalanceVNormedGroup d) ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.rx3BalanceVSpace d)
    ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx3BalanceXModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.X :=
  (PParabolic.Existence.Internal.Existence.Rothe.rx3BalanceXSpace d).toModule
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx3BalanceStarNormed {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.rx3BalanceDualNormed d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx3BalanceStarSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.rx3BalanceDualNormed d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rx3BalanceDualSpace d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx3BalanceStarModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.XStar :=
  (PParabolic.Existence.Internal.Existence.Rothe.rx3BalanceStarSpace d).toModule
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx3BalanceVTimeLpGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    NormedAddCommGroup (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.rx3BalanceVNormedGroup d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx3BalanceVTimeLpSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.rx3BalanceVNormedGroup d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rx3BalanceVSpace d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx3BalanceDualTimeLpGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    NormedAddCommGroup (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
    p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.rx3BalanceDualNormed d)
    ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx3BalanceDualTimeLpSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    NormedSpace ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
    p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.rx3BalanceDualNormed d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rx3BalanceDualSpace d) ⟨p.dual.q_one_lt.le⟩

set_option maxHeartbeats 500000 in
/-- The generic family balance yields cell equations and the restricted source sum. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheExtraction_balance_outputs {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (C : ℝ) (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V)
    (bar hat : ℕ → d.X) (b der : ℕ → d.XStar)
    (flux : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (Gmap : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d))
    (hC : 0 ≤ C)
    (Pmap : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d))
    (hmaps : PParabolic.Existence.Internal.Existence.Rothe.c6C10JointMapData d Pmap Gmap)
    (hdata :
      (∀ j, PParabolic.Existence.Internal.Existence.Rothe.c6JointFamilyRow d epsilon he C j (u j) (bar j) (hat j)
        (b j) (der j) (flux j) (err j) Gmap) ∧
      (∀ j, u j = PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (j + 1)
        (Nat.le_add_left 1 j)))
    (sigma : ℕ → ℕ) (U : d.X) (D B : d.XStar)
    (hcommon : StrictMono sigma ∧
      (∀ L : StrongDual ℝ d.X,
        Tendsto (fun j => L (bar (sigma j))) atTop (𝓝 (L U))) ∧
      (∀ L : StrongDual ℝ d.X,
        Tendsto (fun j => L (hat (sigma j))) atTop (𝓝 (L U))) ∧
      (∀ L : StrongDual ℝ d.XStar,
        Tendsto (fun j => L (der (sigma j))) atTop (𝓝 (L D))) ∧
      (∀ L : StrongDual ℝ d.XStar,
        Tendsto (fun j => L (b (sigma j))) atTop (𝓝 (L B)))) :
    (∀ j, PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d (sigma j + 1) (Nat.le_add_left 1 (sigma j))
        (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1)
          (Nat.le_add_left 1 (sigma j))) +
      PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he (sigma j + 1)
        (Nat.le_add_left 1 (sigma j))
        (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1)
          (Nat.le_add_left 1 (sigma j))) =
      PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQAverage d (sigma j + 1) (Nat.le_add_left 1 (sigma j))) ∧
    PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionRestrictionDual d D + PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionRestrictionDual d B =
      PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQRestricted d := by
  have hp := PParabolic.Existence.Internal.Existence.Rothe.rothe_c6_source_family_properties hn d epsilon he C u bar hat b der
    flux err Gmap hC Pmap hmaps hdata.1
  have hb := PParabolic.Existence.Internal.Existence.Rothe.rothe_c6_common_balance hn d epsilon he C hC u bar hat b der err
    hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1
    hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.1
    hp.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.1
    hp.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2
    sigma U D B hcommon
  refine ⟨?_, PParabolic.Existence.Internal.Existence.Rothe.rotheExtraction_restricted_sum d D B hb.1⟩
  intro j
  have hj := hb.2 j
  have heq := congrArg
    (fun knots : Fin ((sigma j + 1) + 1) → d.V =>
      PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d (sigma j + 1) (Nat.le_add_left 1 (sigma j)) knots +
        PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he (sigma j + 1)
          (Nat.le_add_left 1 (sigma j)) knots)
    (hdata.2 (sigma j))
  exact heq.symm.trans hj

end Wiener.Existence.Rothe
end

