/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.RegularizedEnergy
import PParabolic.Analysis.LpSections
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory
open scoped ENNReal Topology
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28TerminalXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_terminal_slice {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (f : PParabolic.Space n × ℝ → ℝ) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIntegral d d.T f = ∫ y, f y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIntegral
  apply integral_congr_ae
  have hm : volume.restrict d.Q = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d
  have hmem : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, y ∈ d.Q := by
    rw [← hm]
    exact self_mem_ae_restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d).measurableSet
  filter_upwards [hmem] with y hy
  have ht : y.2 ∈ Set.Ioc (0 : ℝ) d.T := ⟨hy.2.1, hy.2.2.le⟩
  simp only [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator, if_pos ht, one_mul]

private theorem c28_terminal_gradient {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (G : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d G d.T = ‖G‖ ^ p.val := by
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral
  rw [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_terminal_slice, ← PParabolic.Analysis.Internal.lp_norm_rpow_integral p G]

private theorem c28_terminal_volume {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d d.T = (volume d.Q).toReal := by
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral
  rw [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_terminal_slice]
  have hm : volume.restrict d.Q = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d
  rw [← hm]
  simp only [integral_const, smul_eq_mul, mul_one]
  change ((volume.restrict d.Q) Set.univ).toReal = _
  rw [Measure.restrict_apply_univ]

private theorem c28_terminal_sup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SupNormSquared d U ⟨d.T, d.T_pos.le, le_rfl⟩ =
      ⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖U t‖ ^ (2 : ℕ) := by
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SupNormSquared
  have heq : Set.range (fun s : {s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T // s.val ≤ d.T} =>
      ‖U s.val‖ ^ (2 : ℕ)) = Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T =>
        ‖U t‖ ^ (2 : ℕ)) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨s, rfl⟩
      exact ⟨s.val, rfl⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨⟨t, t.property.2⟩, rfl⟩
  rw [heq]
  rfl

/-- Assuming `h20` gives the energy estimate at every time, the supremum of the
path norm and the terminal gradient norm satisfy the stated estimate, with the
two exponent ranges distinguished. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_terminal_energy_of_C20 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (G : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) (C : ℝ)
    (h20 : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SupNormSquared d U t + PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d G t.val ≤
        C * (if p.val ≤ 2 then PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral d t.val +
          (d.delta : ℝ) ^ p.val * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d t.val +
          t.val * ‖d.q‖ ^ (2 : ℕ) * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d t.val
        else t.val * ‖d.q‖ ^ (2 : ℕ) * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d t.val)) :
    (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖U t‖ ^ (2 : ℕ)) +
        ‖G‖ ^ p.val ≤
      C * (if p.val ≤ 2 then PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral d d.T +
        (d.delta : ℝ) ^ p.val * (volume d.Q).toReal +
        d.T * ‖d.q‖ ^ (2 : ℕ) * (volume d.Q).toReal
      else d.T * ‖d.q‖ ^ (2 : ℕ) * (volume d.Q).toReal) := by
  have h := h20 ⟨d.T, d.T_pos.le, le_rfl⟩
  rw [Wiener.Resolutivity.Obstacle.c28_terminal_sup, Wiener.Resolutivity.Obstacle.c28_terminal_gradient, Wiener.Resolutivity.Obstacle.c28_terminal_volume] at h
  exact h

end Wiener.Resolutivity.Obstacle
end
