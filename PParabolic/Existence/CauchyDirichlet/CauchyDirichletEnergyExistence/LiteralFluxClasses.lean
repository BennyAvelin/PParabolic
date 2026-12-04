/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.LiteralFluxAverage
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.TimeMovingAverage
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Source profile and source Bochner class identities. -/
@[expose] public section
open MeasureTheory Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralClassGraph {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralClassDualGroup {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralClassDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_literalTestAverage_class {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) {a b : ℝ} (hab : a < b)
    (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (j : ℕ) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12TimeCellAverage hab p.q (by simp [PParabolic.Exponent.q]) j (hv.toLp v) =
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralTestAverage_memLp p hD hab v j).toLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralTestAverage p hD hab v j) :=
  PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12TimeCellAverage_repr hab p.q (by simp [PParabolic.Exponent.q]) v hv j

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_literalTestFlux_class {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (j : ℕ) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxOperator hn p hD hDb F
      ((PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralTestAverage_memLp p hD hab v j).toLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralTestAverage p hD hab v j)) =
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_actual_shiftedFlux_memLp hn p hD hDb F (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralTestAverage p hD hab v j)
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralTestAverage_memLp p hD hab v j)).toLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralTestFlux hn p hD hDb hab F v j) :=
  PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_actualFlux_class_eq hn p hD hDb F (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralTestAverage p hD hab v j)
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralTestAverage_memLp p hD hab v j)

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_literalFluxAverage_class {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (j : ℕ) :
    let hβ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_actual_shiftedFlux_memLp hn p hD hDb F (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralTestAverage p hD hab v j)
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralTestAverage_memLp p hD hab v j)
    @PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12TimeCellAverage (StrongDual ℝ (PParabolic.MixedGraph p hD))
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralClassDualGroup p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralClassDualSpace p hD) inferInstance
      a b hab p.dual.q inferInstance (by simp [PParabolic.Exponent.dual_q, PParabolic.Exponent.conjugate]) j
      (hβ.toLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralTestFlux hn p hD hDb hab F v j)) =
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralFluxAverage_memLp hn p hD hDb hab F v j).toLp
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralFluxAverage hn p hD hDb hab F v j) := by
  exact @PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12TimeCellAverage_repr (StrongDual ℝ (PParabolic.MixedGraph p hD))
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralClassDualGroup p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralClassDualSpace p hD) inferInstance
    a b hab p.dual.q inferInstance (by simp [PParabolic.Exponent.dual_q, PParabolic.Exponent.conjugate])
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralTestFlux hn p hD hDb hab F v j)
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_actual_shiftedFlux_memLp hn p hD hDb F (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralTestAverage p hD hab v j)
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralTestAverage_memLp p hD hab v j)) j
end Wiener.Resolutivity.Dirichlet
end
