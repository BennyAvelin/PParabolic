/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.ActualFluxClass
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Literal uniform time averages of the source nonlinear operator. -/
@[expose] public section
open MeasureTheory Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralAvgGraph {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralAvgDualGroup {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralAvgDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

/-- The source fixed test averaged on each uniform time cell. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralTestAverage {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} (hab : a < b) (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (j : ℕ) :
    PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD := PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab (Nat.zero_lt_succ j) v

/-- The nonlinear source flux evaluated at the literal averaged test. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralTestFlux {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (j : ℕ) :
    PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
  fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralTestAverage p hD hab v j t)

/-- The literal source cell average of that nonlinear flux. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralFluxAverage {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (j : ℕ) :
    PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
  @PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD))
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralAvgDualGroup p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralAvgDualSpace p hD) a b hab (j + 1)
    (Nat.zero_lt_succ j) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralTestFlux hn p hD hDb hab F v j)

/-- Each literal averaged source test belongs to its time Bochner space. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralTestAverage_memLp {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) {a b : ℝ} (hab : a < b)
    (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (j : ℕ) :
    MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralTestAverage p hD hab v j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
  PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.zero_lt_succ j) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab (Nat.zero_lt_succ j) v) p.q

/-- Each literal averaged flux belongs to the conjugate time Bochner space. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralFluxAverage_memLp {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (j : ℕ) :
    MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralFluxAverage hn p hD hDb hab F v j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
  @PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile a b hab (j + 1) (Nat.zero_lt_succ j)
    (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralAvgDualGroup p hD)
    (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD))
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralAvgDualGroup p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralAvgDualSpace p hD)
      a b hab (j + 1) (Nat.zero_lt_succ j) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralTestFlux hn p hD hDb hab F v j)) p.dual.q
end Wiener.Resolutivity.Dirichlet
end
