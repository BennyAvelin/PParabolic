/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.ActualFluxOperator
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Identification of the Bochner nonlinear map with the source flux. -/
@[expose] public section
open MeasureTheory Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualCoeGraph {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualCoeDualGroup {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualCoeDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

/-- The Bochner class has the actual shifted source operator as representative. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxOperator_coe {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxOperator hn p hD hDb F (hu.toLp u) :
      PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b]
      fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u t) := by
  let hg := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_liftGradientLp_time_memLp hn p hD hDb F
  let g := (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeLpEquiv a b p.q (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))).symm
    (hg.toLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F))
  let v := (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeLpEquiv a b p.q (PParabolic.MixedGraph p hD)).symm (hu.toLp u)
  let f := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphFluxOperator hn p hD g v
  have h₁ := @PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeRestriction_coe a b p.dual.q inferInstance
    (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualCoeDualGroup p hD)
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualCoeDualSpace p hD) f
  have h₂ : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => f t.val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b]
      (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphShiftedFluxFn hn p hD g v t.val) :=
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_time_inclusion_measurePreserving a b).quasiMeasurePreserving.ae
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphShiftedFlux_memLp hn p hD g v).coeFn_toLp
  have h₃ : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GraphShiftedFluxFn hn p hD g v t.val) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u t)) :=
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_actual_shiftedFlux_transport hn p hD hDb F u hu
  exact h₁.trans (h₂.trans h₃)
end Wiener.Resolutivity.Dirichlet
end
