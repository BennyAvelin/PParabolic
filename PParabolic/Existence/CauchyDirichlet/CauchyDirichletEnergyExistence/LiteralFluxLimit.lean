/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.LiteralFluxClasses
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.ActualFluxAverageLimit
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Strong convergence of the literal source averaged nonlinear flux. -/
@[expose] public section
open MeasureTheory Filter Wiener.Evolution
open scoped Topology
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralLimitGraph {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralLimitDualGroup {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralLimitDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

private theorem dd12_literal_composed_class {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (j : ℕ) :
    @PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12TimeCellAverage (StrongDual ℝ (PParabolic.MixedGraph p hD))
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralLimitDualGroup p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralLimitDualSpace p hD) inferInstance
      a b hab p.dual.q inferInstance (by simp [PParabolic.Exponent.dual_q, PParabolic.Exponent.conjugate]) j
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxOperator hn p hD hDb F
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12TimeCellAverage hab p.q (by simp [PParabolic.Exponent.q]) j (hv.toLp v))) =
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralFluxAverage_memLp hn p hD hDb hab F v j).toLp
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralFluxAverage hn p hD hDb hab F v j) := by
  let P := @PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12TimeCellAverage (StrongDual ℝ (PParabolic.MixedGraph p hD))
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralLimitDualGroup p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralLimitDualSpace p hD) inferInstance
    a b hab p.dual.q inferInstance (by simp [PParabolic.Exponent.dual_q, PParabolic.Exponent.conjugate]) j
  let B := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxOperator hn p hD hDb F
  have h₁ := congrArg (fun x => P (B x)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_literalTestAverage_class p hD hab v hv j)
  have h₂ := congrArg P (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_literalTestFlux_class hn p hD hDb hab F v j)
  exact h₁.trans (h₂.trans (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_literalFluxAverage_class hn p hD hDb hab F v j))

/-- The literal P_N B(P_N v) converges strongly to B(v) on the source time carrier. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_literal_flux_average_tendsto {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    Tendsto (fun j => (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralFluxAverage_memLp hn p hD hDb hab F v j).toLp
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralFluxAverage hn p hD hDb hab F v j)) atTop
      (𝓝 ((PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_actual_shiftedFlux_memLp hn p hD hDb F v hv).toLp
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (v t)))) := by
  have h := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_actual_flux_composition_average_tendsto hn p hD hDb hab F (hv.toLp v)
  have he := Wiener.Resolutivity.Dirichlet.dd12_literal_composed_class hn p hD hDb hab F v hv
  have h' := Filter.Tendsto.congr he h
  have hlim := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_actualFlux_class_eq hn p hD hDb F v hv
  exact (congrArg (fun y : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =>
    Tendsto (fun j => (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralFluxAverage_memLp hn p hD hDb hab F v j).toLp
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiteralFluxAverage hn p hD hDb hab F v j)) atTop (𝓝 y)) hlim).mp h'

end Wiener.Resolutivity.Dirichlet
end
