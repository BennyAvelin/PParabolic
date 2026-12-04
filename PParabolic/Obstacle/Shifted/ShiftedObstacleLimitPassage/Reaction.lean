/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.SingularObstacleStability.RegSolEnergy
import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.RegularizedSolutionBarrier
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
open MeasureTheory Filter Set Wiener
open scoped ENNReal Topology
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

private theorem c29Reaction_gap {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (u ψ μ : α → ℝ) (t : α → ℝ)
    (O : Set α) (T K M : ℝ) (hK : 0 ≤ K) (hM : T * K < M)
    (ht : ∀ y ∈ O, t y ≤ T) (hconst : ∀ y ∈ O, ψ y = -M)
    (hb : ∀ᵐ y ∂ν, -t y * K ≤ u y)
    (hc : ∀ᵐ y ∂ν, μ y * (u y - ψ y) = 0) :
    0 < M - T * K ∧
    (∀ᵐ y ∂ν, y ∈ O → M - T * K ≤ u y - ψ y) ∧
    (∀ᵐ y ∂ν, y ∈ O → 0 < u y - ψ y) ∧
    (∀ᵐ y ∂ν, y ∈ O → μ y = 0) := by
  have hgap : ∀ᵐ y ∂ν, y ∈ O → M - T * K ≤ u y - ψ y := by
    filter_upwards [hb] with y hy hyO
    have hn := mul_le_mul_of_nonneg_right (ht y hyO) hK
    rw [hconst y hyO]
    linarith only [hy,hn]
  have hpos : 0 < M - T * K := sub_pos.mpr hM
  have hs : ∀ᵐ y ∂ν, y ∈ O → 0 < u y - ψ y := by
    filter_upwards [hgap] with y hy hyO
    exact hpos.trans_le (hy hyO)
  have hz : ∀ᵐ y ∂ν, y ∈ O → μ y = 0 := by
    filter_upwards [hc,hs] with y hy hg hyO
    exact (mul_eq_zero.mp hy).resolve_right (ne_of_gt (hg hyO))
  exact ⟨hpos,hgap,hs,hz⟩

/-- The constant-obstacle region is separated from the SAME canonical
solution by the explicit source gap, and the SAME reaction vanishes there. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_regsol_strict_separation {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d)
    (O : Set (PParabolic.Space n × ℝ)) (hO : O ⊆ d.Q)
    (M : ℝ) (hM : d.T * ‖d.q‖ < M)
    (hconst : ∀ y ∈ O, d.psiExtension y = -M) :
    0 < M - d.T * ‖d.q‖ ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, y ∈ O →
      M - d.T * ‖d.q‖ ≤ z.maps.P z.lim.u y - d.psiExtension y) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, y ∈ O →
      0 < z.maps.P z.lim.u y - d.psiExtension y) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, y ∈ O → z.lim.mu y = 0) := by
  have hc := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_regsol_c14_witness d z
  have hb := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_barrier_from_C14Witness d z.maps z.sections z.lim.u z.lim.du
    z.lim.mu z.ULimit hc
  have hbar : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, -y.2 * ‖d.q‖ ≤ z.maps.P z.lim.u y :=
    hb.mono (fun _ h => h.2.2)
  exact Wiener.Resolutivity.Obstacle.c29Reaction_gap (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) (z.maps.P z.lim.u) d.psiExtension
    z.lim.mu (fun y => y.2) O d.T ‖d.q‖ M (norm_nonneg _) hM
    (fun _ hy => (hO hy).2.2.le) hconst hbar hc.2.2.2.2.2.2.2

end Wiener.Resolutivity.Obstacle
end
