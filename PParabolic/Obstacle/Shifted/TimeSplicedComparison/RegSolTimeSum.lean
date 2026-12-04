/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolTimeData
public import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.CutoffValueAndGradientProducts
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolUniqueTimePair
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Wiener
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21TimeSumXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_splice_time_sum {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
    (B : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hB : ContDiffOn ℝ (⊤ : ℕ∞) B N)
    (hC : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ N)
    (sigma : NNReal) (hsigma : if p.val ≤ 2 then 0 < sigma ∧ sigma ≤ 1 else sigma = 0)
    (s₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) (s₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (({ neighborhood := N, isOpen_neighborhood := hN, field := B, smooth := hB, covers := hC, memLp := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_smooth_background_memLp d N hN B hB hC } : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d).data ⟨sigma, hsigma⟩))
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    let u₂ : d.X := s₂.lim.u
    let f₂ : d.XStar := s₂.lim.du
    let U₂ : ℝ → d.H := s₂.ULimit
    (∫ r, s₁.lim.du r ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u₂-s₁.lim.u)
      (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t).1 r) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
    (∫ r, f₂ r ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (s₁.lim.u-u₂)
      (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t).1 r) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      -((1 / 2 : ℝ) * ‖s₁.ULimit t.val-U₂ t.val‖ ^ 2) := by
  let u : Fin 2 → d.X := ![s₁.lim.u, s₂.lim.u]
  let f : Fin 2 → d.XStar := ![s₁.lim.du, s₂.lim.du]
  let U : Fin 2 → ℝ → d.H := ![s₁.ULimit, s₂.ULimit]
  have hdata := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_common_time_data d N hN B hB hC sigma hsigma s₁ s₂
  have h := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_splice_time_pair_sum d u f U
    hdata.1 hdata.2.1 hdata.2.2.1 hdata.2.2.2 t
  have hn : ‖U 1 t.val-U 0 t.val‖ = ‖U 0 t.val-U 1 t.val‖ := norm_sub_rev _ _
  exact h.trans (congrArg (fun x : ℝ => -((1 / 2 : ℝ) * x ^ 2)) hn)

end Wiener.Resolutivity.Obstacle
end
