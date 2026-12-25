/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.Perron.Resolutivity.Argument.FPositiveSource
import PParabolic.Regularity.Continuity.Argument.FluxErrorInLiftGradient
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Argument
open Wiener Wiener.Resolutivity.Obstacle MeasureTheory Filter Set
open scoped ENNReal Topology
private theorem source_lp_eNorm {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (v : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    eLpNorm v p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) = ENNReal.ofReal ‖v‖ := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp v).eLpNorm_ne_top]

/-- Assuming `h6d` gives the positive background estimates, the flux error for each fixed
negative increment tends to zero as the positive index tends to infinity. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.negative_fixed_increment_flux_limit {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.ShiftedObstacleData n p)
    (_Θ : Set (PParabolic.Space n × ℝ)) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ)
     (_h6a : PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody d W c.minusH c.ψ D.gradient c.h c.M c.ρ H)
    (h6d : StrictMono ns ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundBody d W c.minusH (fun j => c.ψ (ns j)) D.gradient H) :
    ∀ m,
      (∀ j, MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j)
        (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2)
        p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) ∧
      Tendsto (fun j => eLpNorm (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j)
        (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2)
        p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) atTop (𝓝 0) := by
  have hbg : PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundBody d W c.minusH (fun j => c.ψ (ns j)) D.gradient H :=
    h6d.2
  obtain ⟨B,hB,hbounds⟩ := hbg.2
  let fixedFluxFinite : IsFiniteMeasure (volume.restrict d.Q) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_finite d
  have haj (j : ℕ) : MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j) p.q (volume.restrict d.Q) := by
    rw [PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact Lp.memLp _
  have hajb : ∃ B : ℝ, 0 ≤ B ∧ ∀ j, eLpNorm
      (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j) p.q (volume.restrict d.Q) ≤ ENNReal.ofReal B := by
    refine ⟨B,hB,?_⟩
    intro j
    rw [PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d, Wiener.Resolutivity.Argument.source_lp_eNorm d]
    exact ENNReal.ofReal_le_ofReal (hbounds j)
  have hajae : ∀ᵐ z ∂volume.restrict d.Q,
      Tendsto (fun j => PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j z) atTop
        (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H z)) := by
    rw [PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact hbg.1
  intro m
  let ξ := PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2
  have hξ : MemLp ξ p.q (volume.restrict d.Q) := by
    rw [PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact Lp.memLp _
  have hξb : ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ,
      eLpNorm ξ p.q (volume.restrict d.Q) ≤ ENNReal.ofReal B := by
    refine ⟨‖ξ‖,norm_nonneg _,?_⟩
    intro k
    rw [PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d, Wiener.Resolutivity.Argument.source_lp_eNorm d]
  have hξae : ∀ᵐ z ∂volume.restrict d.Q,
      Tendsto (fun _ : ℕ => ξ z) atTop (𝓝 (ξ z)) := ae_of_all _ fun _ => tendsto_const_nhds
  have hlimit := PParabolic.Regularity.Internal.Resolutivity.source_flux_error_second_limit p d.dimension_pos
    d.Q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d).measurableSet (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H)
    (fun j => PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j) (fun _ : ℕ => ξ) ξ
    haj hajb hajae (fun _ => hξ) hξb hξae
  have heq (j : ℕ) :
      PParabolic.Regularity.Internal.Resolutivity.secondFluxError p (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H)
        (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j) ξ =
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j) (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H)
        (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 := by
    funext z
    dsimp only [PParabolic.Regularity.Internal.Resolutivity.secondFluxError, PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError, ξ]
    abel
  rw [PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d, ←PParabolic.Exponent.dual_q] at hlimit
  simp only [heq] at hlimit
  exact hlimit
end Wiener.Resolutivity.Argument
end
