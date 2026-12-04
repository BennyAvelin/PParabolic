/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.ActualFluxMemLp
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! The actual source nonlinear flux as a Bochner-space map. -/
@[expose] public section
open MeasureTheory Set Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualOpGraph {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualOpDualGroup {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualOpDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

/-- The source shifted flux on its original time Bochner classes. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxOperator {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →
      Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
  fun u =>
    let hg := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_liftGradientLp_time_memLp hn p hD hDb F
    let g := (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeLpEquiv a b p.q (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))).symm
      (hg.toLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F))
    let v := (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeLpEquiv a b p.q (PParabolic.MixedGraph p hD)).symm u
    @PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeRestriction a b p.dual.q inferInstance (StrongDual ℝ (PParabolic.MixedGraph p hD))
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualOpDualGroup p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualOpDualSpace p hD)
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphFluxOperator hn p hD g v)

/-- The source Nemytskii map is norm-continuous. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxOperator_continuous {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    Continuous (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxOperator hn p hD hDb F) := by
  let hg := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_liftGradientLp_time_memLp hn p hD hDb F
  let g := (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeLpEquiv a b p.q (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))).symm
    (hg.toLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F))
  have hN := (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_nemytskii_cell_average_result.{0} hn p hD hab g).2.1
  exact (@PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeRestriction a b p.dual.q inferInstance (StrongDual ℝ (PParabolic.MixedGraph p hD))
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualOpDualGroup p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualOpDualSpace p hD)).continuous.comp
    (hN.comp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeLpEquiv a b p.q (PParabolic.MixedGraph p hD)).symm.continuous)
end Wiener.Resolutivity.Dirichlet
end
