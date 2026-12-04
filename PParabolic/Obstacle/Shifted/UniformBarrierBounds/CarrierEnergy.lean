/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSol
public import PParabolic.Obstacle.Shifted.UniformBarrierBounds.TerminalEnergy
import PParabolic.Obstacle.Shifted.UniformBarrierBounds.CarrierSupport
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolSelectedSupport
import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.RegularizedTerminalEnergyBound
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped ENNReal Topology
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28CarrierEnergyXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

private theorem c28_carrier_path_eq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) : z.base.objects.U = z.lim.U := by
  have hBaseLimits : z.base.c11Limits = z.lim := by
    rw [z.base_is_selected]
    exact z.selected.base_c11Limits
  calc
    z.base.objects.U = z.base.c11Limits.U :=
      congrArg (fun o : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d => o.U) z.base.objects_are_c11_limits
    _ = z.lim.U := congrArg PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits.U hBaseLimits

private theorem c28_carrier_gradient_eq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) : z.base.maps.G z.base.objects.w = z.maps.G z.lim.u := by
  have h := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_regsol_base_fields d z
  have hm := congrArg (fun maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d => maps.G) h.1
  have hfirst := congrArg (fun G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) => G z.base.objects.w) hm
  exact hfirst.trans (congrArg z.maps.G h.2.1)

private def c28CarrierEnergyBody {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (G : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (C : ℝ) : Prop :=
  (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖U t‖ ^ (2 : ℕ)) + ‖G‖ ^ p.val ≤
      C * (if p.val ≤ 2 then PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral d d.T +
        (d.delta : ℝ) ^ p.val * (volume d.Q).toReal +
        d.T * ‖d.q‖ ^ (2 : ℕ) * (volume d.Q).toReal
      else d.T * ‖d.q‖ ^ (2 : ℕ) * (volume d.Q).toReal)

private theorem c28CarrierEnergyTransport {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (U1 U2 : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (G1 G2 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (C : ℝ)
    (hU : U1 = U2) (hG : G1 = G2) (h : c28CarrierEnergyBody d U1 G1 C) :
    c28CarrierEnergyBody d U2 G2 C := by
  subst U2 G2
  exact h

private theorem c28CarrierEnergyFolded (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d),
      c28CarrierEnergyBody d z.lim.U (z.maps.G z.lim.u) C := by
  let C : ℝ := Classical.choose (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_actual_regsol_C20_bound p)
  have hC := Classical.choose_spec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_actual_regsol_C20_bound p)
  refine ⟨C, hC.1, ?_⟩
  intro n d z
  let U : ℝ → d.H := fun t => if ht : t ∈ Set.Icc 0 d.T then
    z.base.objects.U ⟨t, ht.1, ht.2⟩ else 0
  have hC14 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_regsol_c14_witness d z
  have hpath : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_pathOfC14 d U hC14.1 = z.base.objects.U := by
    apply ContinuousMap.ext
    intro t
    change (if ht : (t : ℝ) ∈ Set.Icc 0 d.T then
      z.base.objects.U ⟨t, ht.1, ht.2⟩ else 0) = z.base.objects.U t
    rw [dif_pos t.property]
  have henergy := hC.2 d z
  have henergy' : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step2_sup_gradient_assertion d z.base.maps
      z.base.objects.w z.base.objects.U C :=
    Eq.mp (congrArg (fun P : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step2_sup_gradient_assertion d z.base.maps
      z.base.objects.w P C) hpath) henergy
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step2_sup_gradient_assertion at henergy'
  have ht : c28CarrierEnergyBody d z.base.objects.U
      (z.base.maps.G z.base.objects.w) C :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_terminal_energy_of_C20 d (z.base.maps.G z.base.objects.w)
      z.base.objects.U C henergy'
  exact c28CarrierEnergyTransport d z.base.objects.U z.lim.U
    (z.base.maps.G z.base.objects.w) (z.maps.G z.lim.u) C
    (c28_carrier_path_eq d z) (c28_carrier_gradient_eq d z) ht


private theorem c28CarrierEnergyExpand {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (G : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (C : ℝ)
    (h : c28CarrierEnergyBody d U G C) :
  (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖U t‖ ^ (2 : ℕ)) + ‖G‖ ^ p.val ≤
      C * (if p.val ≤ 2 then PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral d d.T +
        (d.delta : ℝ) ^ p.val * (volume d.Q).toReal +
        d.T * ‖d.q‖ ^ (2 : ℕ) * (volume d.Q).toReal
      else d.T * ‖d.q‖ ^ (2 : ℕ) * (volume d.Q).toReal) := by
  exact h

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_carrier_energy (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d),
      let U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T := z.lim.U
      let G : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := z.maps.G z.lim.u
      (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖U t‖ ^ (2 : ℕ)) + ‖G‖ ^ p.val ≤
      C * (if p.val ≤ 2 then PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral d d.T +
        (d.delta : ℝ) ^ p.val * (volume d.Q).toReal +
        d.T * ‖d.q‖ ^ (2 : ℕ) * (volume d.Q).toReal
      else d.T * ‖d.q‖ ^ (2 : ℕ) * (volume d.Q).toReal) := by
  let C : ℝ := Classical.choose (Wiener.Resolutivity.Obstacle.c28CarrierEnergyFolded p)
  have hC := Classical.choose_spec (Wiener.Resolutivity.Obstacle.c28CarrierEnergyFolded p)
  refine ⟨C, hC.1, ?_⟩
  intro n d z
  exact Wiener.Resolutivity.Obstacle.c28CarrierEnergyExpand d z.lim.U (z.maps.G z.lim.u) C (hC.2 d z)

end Wiener.Resolutivity.Obstacle
end
