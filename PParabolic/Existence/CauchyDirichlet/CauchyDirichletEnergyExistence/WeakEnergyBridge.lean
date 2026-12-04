/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.LiftData
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EnergyPathsHelpers
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorBridge
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakAverages
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

@[expose] public section
noncomputable section
open MeasureTheory Wiener Wiener.Evolution
open scoped ENNReal
namespace Wiener.Resolutivity.Dirichlet
section
variable {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakBridgeGraphAdd : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakBridgeGraphSpace : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakBridgeDualAdd : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD)) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakBridgeDualSpace : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD)) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ)
    inferInstance ℝ inferInstance inferInstance inferInstance

/-- The given source Euler chain agrees with the chain used in the energy estimates. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_given_euler_eq_energy_chain (hn : 1 ≤ n) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (N : ℕ)
    (u v : Fin (N + 2) → PParabolic.MixedGraph p hD)
    (g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hgrad : ∀ t, (g t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x t)
    (hq : ∀ t z, PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t) z =
      -PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t z - ∫ x,
        inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
          (z.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (hu0 : u 0 = 0) (hv0 : v 0 = 0)
    (hu : ∀ (k : Fin (N + 1)) (z : PParabolic.MixedGraph p hD),
      inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.succ - u k.castSucc)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) +
      (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u k.succ) z ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.succ)) =
      ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t z ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.succ))
    (hv : ∀ (k : Fin (N + 1)) (z : PParabolic.MixedGraph p hD),
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ * inner ℝ
        ((v k.succ).val.snd - (v k.castSucc).val.snd) z.val.snd +
      (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD))
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakBridgeDualAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakBridgeDualSpace p hD)
        a b hab (N + 1) (Nat.succ_pos N)
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (v k.succ)) k) z =
      (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD))
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakBridgeDualAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakBridgeDualSpace p hD)
        a b hab (N + 1) (Nat.succ_pos N)
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t)) k) z) : u = v := by
  apply PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_euler_family_unique_of_averages p hD hn hDb hab F N u v hu0 hv0 hu
  intro k z
  have hB : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (v k.succ)) =
      (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (v k.succ)) := by
    funext t
    ext x
    exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_shifted_operator_eq_source hn p hD hDb F t _ (hgrad (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) _ x
  have hQ : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t) =
      (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t)) := by
    funext t
    exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_forcing_eq_source hn p hD hDb F t _ _ (hq t)
  have hBavg := congrArg (fun f => (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD))
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakBridgeDualAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakBridgeDualSpace p hD) a b hab (N + 1)
      (Nat.succ_pos N) f k) z) hB
  have hQavg := congrArg (fun f => (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD))
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakBridgeDualAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakBridgeDualSpace p hD) a b hab (N + 1)
      (Nat.succ_pos N) f k) z) hQ
  have heq := hv k z
  have hs : inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v k.succ - v k.castSucc))
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) =
      inner ℝ ((v k.succ).val.snd - (v k.castSucc).val.snd) z.val.snd := by
    rfl
  calc
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ *
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v k.succ - v k.castSucc)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) +
      (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD))
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakBridgeDualAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakBridgeDualSpace p hD)
        a b hab (N + 1) (Nat.succ_pos N)
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (v k.succ)) k) z =
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ *
        inner ℝ ((v k.succ).val.snd - (v k.castSucc).val.snd) z.val.snd +
      (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD))
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakBridgeDualAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakBridgeDualSpace p hD)
        a b hab (N + 1) (Nat.succ_pos N)
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (v k.succ)) k) z := by
          exact congrArg₂ (fun x y : ℝ => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ * x + y) hs hBavg
    _ = (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD))
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakBridgeDualAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakBridgeDualSpace p hD)
        a b hab (N + 1) (Nat.succ_pos N)
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t)) k) z := heq
    _ = (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD))
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakBridgeDualAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakBridgeDualSpace p hD)
        a b hab (N + 1) (Nat.succ_pos N)
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t) k) z := hQavg.symm
end
end Wiener.Resolutivity.Dirichlet
end
