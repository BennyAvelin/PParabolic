/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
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

/-- A p-only pair retaining the source shifted-flux estimates. -/
structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C6FluxWitness (p : PParabolic.Exponent) where
  cp : ℝ
  Cp : ℝ
  cp_pos : 0 < cp
  Cp_pos : 0 < Cp
  properties :
    ∀ {n : ℕ}, 1 ≤ n → ∀ (delta : NNReal),
      (p.val ≤ 2 → 0 < delta) → (2 < p.val → delta = 0) →
      ∀ (a z y : PParabolic.HilbertVec n),
        (z ≠ y → 0 < inner ℝ
          (PParabolic.Existence.Internal.shiftedFlux p delta (fun _ : Unit => a) () z -
            PParabolic.Existence.Internal.shiftedFlux p delta (fun _ : Unit => a) () y) (z - y)) ∧
        (cp * ‖z‖ ^ p.val - Cp * (‖a‖ ^ p.val + (delta : ℝ) ^ p.val) ≤
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p delta (fun _ : Unit => a) () z) z) ∧
        (‖PParabolic.Existence.Internal.shiftedFlux p delta (fun _ : Unit => a) () z‖ ≤
          Cp * (‖a‖ + ‖z‖ + (delta : ℝ)) ^ (p.val - 1)) ∧
        (2 < p.val → cp * ‖z‖ ^ p.val ≤
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p delta (fun _ : Unit => a) () z) z)

/-- One pair works both for the coercivity estimate and below any given energy coercivity pair. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6FluxWitness_weaken (p : PParabolic.Exponent) (cpE CpE : ℝ)
    (hcpE : 0 < cpE) (_hCpE : 0 < CpE) :
    ∃ w : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C6FluxWitness p, w.cp ≤ cpE ∧ CpE ≤ w.Cp := by
  obtain ⟨cpF, CpF, hcpF, hCpF, hflux⟩ := PParabolic.Existence.Internal.shiftedFlux_pointwise_bounds p
  let cp := min cpE cpF
  let Cp := max CpE CpF
  have hcp : 0 < cp := lt_min hcpE hcpF
  have hCp : 0 < Cp := hCpF.trans_le (le_max_right _ _)
  have hproperties : ∀ {n : ℕ}, 1 ≤ n → ∀ (delta : NNReal),
      (p.val ≤ 2 → 0 < delta) → (2 < p.val → delta = 0) →
      ∀ (a z y : PParabolic.HilbertVec n),
        (z ≠ y → 0 < inner ℝ
          (PParabolic.Existence.Internal.shiftedFlux p delta (fun _ : Unit => a) () z -
            PParabolic.Existence.Internal.shiftedFlux p delta (fun _ : Unit => a) () y) (z - y)) ∧
        (cp * ‖z‖ ^ p.val - Cp * (‖a‖ ^ p.val + (delta : ℝ) ^ p.val) ≤
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p delta (fun _ : Unit => a) () z) z) ∧
        (‖PParabolic.Existence.Internal.shiftedFlux p delta (fun _ : Unit => a) () z‖ ≤
          Cp * (‖a‖ + ‖z‖ + (delta : ℝ)) ^ (p.val - 1)) ∧
        (2 < p.val → cp * ‖z‖ ^ p.val ≤
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p delta (fun _ : Unit => a) () z) z) := by
    intro n hn delta hsing hdeg a z y
    have hf := hflux hn delta hsing hdeg a z y
    have hz : 0 ≤ ‖z‖ ^ p.val := Real.rpow_nonneg (norm_nonneg _) _
    have ha : 0 ≤ ‖a‖ ^ p.val + (delta : ℝ) ^ p.val :=
      add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
    have hc : cp * ‖z‖ ^ p.val ≤ cpF * ‖z‖ ^ p.val :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hz
    have hC : CpF * (‖a‖ ^ p.val + (delta : ℝ) ^ p.val) ≤
        Cp * (‖a‖ ^ p.val + (delta : ℝ) ^ p.val) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) ha
    have hbase : 0 ≤ (‖a‖ + ‖z‖ + (delta : ℝ)) ^ (p.val - 1) :=
      Real.rpow_nonneg (by positivity) _
    refine ⟨hf.1, ?_, ?_, ?_⟩
    · linarith only [hf.2.1, hc, hC]
    · exact hf.2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hbase)
    · intro hp
      exact hc.trans (hf.2.2.2 hp)
  exact ⟨⟨cp, Cp, hcp, hCp, hproperties⟩, min_le_left _ _, le_max_left _ _⟩

end Wiener.Resolutivity.Obstacle
end
