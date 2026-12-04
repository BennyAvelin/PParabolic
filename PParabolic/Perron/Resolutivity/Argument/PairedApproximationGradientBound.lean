/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.PairedApproximationSiteSections
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Argument
open Wiener Wiener.Resolutivity.Obstacle MeasureTheory Filter
open scoped ENNReal Topology

/-- The source approximation estimate gives a uniform finite gradient bound. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.paired_finite_gradient_bound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ)
    (hBound : ∃ Bseq : ℝ, 0 ≤ Bseq ∧ ∀ j, ‖PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j‖ ≤ Bseq) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j m,
      ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1‖ ≤ B ∧
      ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2‖ ≤ B := by
  subst W
  obtain ⟨Bseq, hBseq, hBnorm⟩ := hBound
  let a := PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H
  let B := Bseq + ‖a‖
  let K := d.T * ‖c.q.val‖ ^ (2 : ℕ) * (volume d.Q).toReal
  let E := |Cen| * (Real.rpow B p.val + K)
  have hB : 0 ≤ B := add_nonneg hBseq (norm_nonneg _)
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg d.T_pos.le (sq_nonneg _)) ENNReal.toReal_nonneg
  have hE : 0 ≤ E := mul_nonneg (abs_nonneg _) (add_nonneg (Real.rpow_nonneg hB _) hK)
  have hG (ψ : PParabolic.Perron.Internal.Resolutivity.Argument.SourceObstacle d)
      (b : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (hb : ‖b‖ ≤ B) :
      ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F c.q ψ b)‖ ≤ E ^ p.val⁻¹ := by
    let d' := PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce d c.q ψ
    have hs := h30.1 (PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData d') (PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData d') b
    let u := PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F c.q ψ b
    have he : (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖u.path t‖ ^ (2 : ℕ)) +
        Real.rpow ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u‖ p.val ≤
        Cen * (Real.rpow ‖b‖ p.val + K) := by
      convert hs.2.2.2.2.2.1 using 1 <;> rfl
    have hp0 : 0 ≤ (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖u.path t‖ ^ (2 : ℕ)) := by
      have hcont : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T => ‖u.path t‖ ^ (2 : ℕ)) := by
        fun_prop
      have hbounded := (isCompact_range hcont).bddAbove
      exact (sq_nonneg _).trans (le_ciSup hbounded (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos))
    have hpow : Real.rpow ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u‖ p.val ≤ E := by
      calc
        _ ≤ (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖u.path t‖ ^ (2 : ℕ)) +
            Real.rpow ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u‖ p.val := le_add_of_nonneg_left hp0
        _ ≤ Cen * (Real.rpow ‖b‖ p.val + K) := he
        _ ≤ |Cen| * (Real.rpow ‖b‖ p.val + K) :=
          mul_le_mul_of_nonneg_right (le_abs_self Cen)
            (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hK)
        _ ≤ E := mul_le_mul_of_nonneg_left
          (add_le_add (Real.rpow_le_rpow (norm_nonneg _) hb p.pos.le) le_rfl) (abs_nonneg _)
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpow
      (inv_nonneg.mpr p.pos.le)
    rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ p.pos.ne', Real.rpow_one] at hh
    exact hh
  refine ⟨E ^ p.val⁻¹, Real.rpow_nonneg hE _, ?_⟩
  intro j m
  constructor
  · apply hG
    exact (hBnorm j).trans (le_add_of_nonneg_right (norm_nonneg _))
  · apply hG
    exact le_add_of_nonneg_left hBseq

end Wiener.Resolutivity.Argument
end
