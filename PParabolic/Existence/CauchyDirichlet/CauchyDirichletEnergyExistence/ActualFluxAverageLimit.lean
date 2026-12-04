/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.ActualFluxOperator
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.TimeMovingAverage
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! The source averaged nonlinear flux converges to the actual flux. -/
@[expose] public section
open MeasureTheory Filter Wiener.Evolution
open scoped Topology
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxAverageGraph {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxAverageDualGroup {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxAverageDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

/-- The source flux at the averaged source test, averaged again, converges
strongly to the source flux of the original test. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_actual_flux_composition_average_tendsto {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    Tendsto (fun j =>
      @PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12TimeCellAverage (StrongDual ℝ (PParabolic.MixedGraph p hD))
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxAverageDualGroup p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxAverageDualSpace p hD) inferInstance
        a b hab p.dual.q inferInstance (by simp [PParabolic.Exponent.dual_q, PParabolic.Exponent.conjugate]) j
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxOperator hn p hD hDb F
          (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12TimeCellAverage hab p.q (by simp [PParabolic.Exponent.q]) j u))) atTop
      (𝓝 (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxOperator hn p hD hDb F u)) := by
  have htest : Tendsto (fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12TimeCellAverage hab p.q (by simp [PParabolic.Exponent.q]) j u)
      atTop (𝓝 u) := by
    exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12TimeCellAverage_moving_tendsto hab p.q (by simp [PParabolic.Exponent.q])
      (fun _ => u) u tendsto_const_nhds
  have hflux := (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxOperator_continuous hn p hD hDb hab F).tendsto u |>.comp htest
  exact @PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12TimeCellAverage_moving_tendsto (StrongDual ℝ (PParabolic.MixedGraph p hD))
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxAverageDualGroup p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FluxAverageDualSpace p hD) inferInstance
    a b hab p.dual.q inferInstance (by simp [PParabolic.Exponent.dual_q, PParabolic.Exponent.conjugate])
    (fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxOperator hn p hD hDb F
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12TimeCellAverage hab p.q (by simp [PParabolic.Exponent.q]) j u))
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxOperator hn p hD hDb F u) hflux
end Wiener.Resolutivity.Dirichlet
end
