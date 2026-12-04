/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationValueLimits
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationWeakLimits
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
private theorem convergence_to_ae_pinned {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {r : ℝ≥0∞} (f : ℕ → α → ℝ) (w v : α → ℝ)
    (hpin : v =ᵐ[μ] w) (hw : MemLp w r μ)
    (hconv : Tendsto (fun k => eLpNorm (fun z => f k z - w z) r μ) atTop (𝓝 0)) :
    MemLp v r μ ∧ Tendsto (fun k => eLpNorm (fun z => f k z - v z) r μ) atTop (𝓝 0) := by
  refine ⟨hw.ae_eq hpin.symm, ?_⟩
  exact hconv.congr (fun k => eLpNorm_congr_ae (hpin.mono fun z hz =>
    congrArg (fun x : ℝ => f k z - x) hz.symm))

/-- Assuming `h7a` gives monotonicity, pointwise convergence, and finite-`Lʳ` convergence,
and `hF7b` identifies the limits and bounds their gradients, the fixed negative source limits
satisfy the stated limit properties. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.negative_pinned_limit_body {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.ShiftedObstacleData n p)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ)
    (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d)
    (h7a : (∀ j, Antitone (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1)) ∧
    Antitone (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2) ∧
    (∀ j, ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      Tendsto (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z) atTop
        (𝓝 (sInf (Set.range fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z)))) ∧
    (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      Tendsto (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z) atTop
        (𝓝 (sInf (Set.range fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z)))) ∧
    (∀ r : ℝ≥0∞, 1 ≤ r → r ≠ ∞ →
      (∀ j,
        (∀ m, MemLp (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z)
          r (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) ∧
        MemLp (fun z => sInf
          (Set.range fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z))
          r (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
        Tendsto (fun m => eLpNorm
          (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z -
            sInf (Set.range fun k => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j k).1 z))
          r (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) atTop (𝓝 0)) ∧
      (∀ m, MemLp (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z)
        r (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) ∧
      MemLp (fun z => sInf
        (Set.range fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z))
        r (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      Tendsto (fun m => eLpNorm
        (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z -
          sInf (Set.range fun k => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 k).2 z))
        r (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) atTop (𝓝 0)))
    (hF7b : (∀ j, ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z = sInf (Set.range fun m =>
          PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z)) ∧
      (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z = sInf (Set.range fun m =>
          PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z)) ∧
      ∃ B : ℝ, 0 ≤ B ∧
        (∀ j, PParabolic.Perron.Internal.Resolutivity.Argument.bochnerSections (wt j)) ∧ PParabolic.Perron.Internal.Resolutivity.Argument.bochnerSections w ∧
        (∀ j m, ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1‖ ≤ B ∧
          ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2‖ ≤ B) ∧
        (∀ j, ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j)‖ ≤ B) ∧ ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w‖ ≤ B)
    (hbar : ∀ j m, ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      -c.M * c.ρ (ns m) z ≤ PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z ≤ 0 ∧
      -(d.T * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q) ≤ PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z ∧
      -c.M * c.ρ (ns m) z ≤ PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2 z ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2 z ≤ 0 ∧
      -(d.T * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q) ≤ PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2 z) :
    PParabolic.Perron.Internal.Resolutivity.Argument.negativeLimitBody d W c.q (fun m => c.ψ (ns m))
      (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns) (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) wt w ∧
    (∀ j, ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      -(d.T * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q) ≤ PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z ∧ PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z ≤ 0) ∧
    (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      -(d.T * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q) ≤ PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z ∧ PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z ≤ 0) := by
  have hwt := hF7b.1
  have hw := hF7b.2.1
  obtain ⟨_B,_hB,hwtsec,hwsec,_hfinite,_hwtBound,_hwBound⟩ := hF7b.2.2
  have hstep₁ (j m : ℕ) : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (m+1)).1 z ≤
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z :=
    (Lp.coeFn_le _ _).mpr ((h7a.1 j) (Nat.le_succ m))
  have hstep₂ (m : ℕ) : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 (m+1)).2 z ≤
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z :=
    (Lp.coeFn_le _ _).mpr (h7a.2.1 (Nat.le_succ m))
  have hpoint : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      (∀ j, Antitone (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z) ∧
        Tendsto (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z) atTop
          (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z))) ∧
      Antitone (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z) ∧
      Tendsto (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z) atTop
        (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z)) := by
    filter_upwards [ae_all_iff.mpr (fun j => ae_all_iff.mpr (hstep₁ j)),
      ae_all_iff.mpr hstep₂,ae_all_iff.mpr h7a.2.2.1,h7a.2.2.2.1,
      ae_all_iff.mpr hwt,hw] with z hs₁ hs₂ hl₁ hl₂ hp₁ hp₂
    refine ⟨fun j => ⟨antitone_nat_of_succ_le (hs₁ j),?_⟩,
      antitone_nat_of_succ_le hs₂,?_⟩
    · rw [hp₁ j]
      exact hl₁ j
    · rw [hp₂]
      exact hl₂
  have hlimit : PParabolic.Perron.Internal.Resolutivity.Argument.negativeLimitBody d W c.q (fun m => c.ψ (ns m))
      (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns) (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) wt w := by
    refine ⟨hwtsec,hwsec,?_,?_,?_⟩
    · intro r hr hrt
      have hv := h7a.2.2.2.2 r hr hrt
      refine ⟨?_,?_,?_,?_⟩
      · intro j m
        simpa only [PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt] using (hv.1 j).1 m
      · intro m
        simpa only [PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt] using hv.2.1 m
      · intro j
        exact (hv.1 j).2.1.ae_eq (Filter.EventuallyEq.symm (hwt j))
      · exact hv.2.2.1.ae_eq (Filter.EventuallyEq.symm hw)
    · simpa only [PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt] using hpoint
    · intro r hr hrt
      have hv := h7a.2.2.2.2 r hr hrt
      constructor
      · intro j
        have hh := Wiener.Resolutivity.Argument.convergence_to_ae_pinned
          (fun m z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z)
          _ (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j)) (hwt j) (hv.1 j).2.1 (hv.1 j).2.2
        simpa only [PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt] using hh.2
      · have hh := Wiener.Resolutivity.Argument.convergence_to_ae_pinned
          (fun m z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z)
          _ (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w) hw hv.2.2.1 hv.2.2.2
        simpa only [PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt] using hh.2
  refine ⟨hlimit,?_,?_⟩
  · intro j
    filter_upwards [h7a.2.2.1 j,hwt j,ae_all_iff.mpr (hbar j)] with z hl hp hb
    rw [hp]
    exact ⟨ge_of_tendsto hl (Eventually.of_forall fun m => (hb m).2.2.1),
      le_of_tendsto hl (Eventually.of_forall fun m => (hb m).2.1)⟩
  · filter_upwards [h7a.2.2.2.1,hw,ae_all_iff.mpr (hbar 0)] with z hl hp hb
    rw [hp]
    exact ⟨ge_of_tendsto hl (Eventually.of_forall fun m => (hb m).2.2.2.2.2),
      le_of_tendsto hl (Eventually.of_forall fun m => (hb m).2.2.2.2.1)⟩
end Wiener.Resolutivity.Argument
end
