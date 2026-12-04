/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
import PParabolic.Existence.Resolutivity.Dirichlet.OrderedLiftComparison.EnergyObjects
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EnergyPathsHelpers
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.LiftData
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Wiener Wiener.Evolution MeasureTheory
namespace Wiener.Resolutivity.Dirichlet
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_shifted_operator_eq_source {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (t : PParabolic.FunctionSpaces.Evolution.Time a b)
    (g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (hg : (g : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (v z : PParabolic.MixedGraph p hD) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v z = PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD g v z := by
  rw [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator_apply, PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux_apply]
  apply integral_congr_ae
  filter_upwards [hg] with x hx
  simp only [PParabolic.Equation.Internal.Replacement.shiftedFlux, hx]
  rfl
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_forcing_eq_source {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (t : PParabolic.FunctionSpaces.Evolution.Time a b)
    (g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (e : StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hq : ∀ v : PParabolic.MixedGraph p hD, PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD g e v =
       -PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t v - ∫ x,
        inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
          (v.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t = PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD g e := by
  ext v
  rw [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing_apply_actual, hq]
  congr 1
  unfold PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing
  congr 1
  apply integral_congr_ae
  filter_upwards [v.property] with x hx
  change PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative F t x * v.val.fst.val.fst x =
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x
  rw [hx]
  rfl

section LiftForce
variable {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12BridgeLocalInstance1 : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12BridgeLocalInstance2 : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12BridgeDualNormedAdd : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12BridgeDualNormedSpace : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ)
    inferInstance ℝ inferInstance inferInstance inferInstance


theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_coercive_of_source_gradient (hn : 1 ≤ n) (hDb : Bornology.IsBounded D) {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (hgrad : ∀ t, (g t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x t) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v : PParabolic.MixedGraph p hD),
      c * ‖v.val.fst.val.snd‖ ^ p.val - C * ‖g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val ≤
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) v v := by
  obtain ⟨cOp, COp, hcOp, hCOp, hOp⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_operator_data.{0} hn p
  refine ⟨cOp,COp,hcOp,hCOp,?_⟩
  have hop := hOp D hD hDb a b F
  intro t v
  have hgEq : g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t := by
    apply Lp.ext
    exact (hgrad (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).trans
      ((PParabolic.Existence.Internal.Resolutivity.Dirichlet.memLp_dd12LiftGradient hn p hD hDb F t).coeFn_toLp.symm)
  have hh := hop.2.2.2.2.2.2.2.1 t v
  rw [← hgEq, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection_apply] at hh
  rw [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_shifted_operator_eq_source hn p hD hDb F t _ (hgrad (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) v v] at hh
  exact hh
end LiftForce

end Wiener.Resolutivity.Dirichlet
end
end
