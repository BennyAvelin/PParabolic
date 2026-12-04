/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.PairedApproximationBasicHelpers
import PParabolic.Perron.Resolutivity.Argument.PairedApproximationLsc
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Argument
open MeasureTheory Filter Wiener
open Wiener.Resolutivity.Obstacle
open scoped ENNReal Topology

/-- Applies `paired_lsc` to a complete given estimate for the paired source. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.paired_lsc_supplied
    (p : PParabolic.Exponent) (n : ℕ) (Cst T : ℝ)
    (_hCst : 0 < Cst) (_hT : 0 < T) (hn : 1 ≤ n)
    (d : PParabolic.ShiftedObstacleData n p) (_hTeq : d.T = T)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hΘb : Bornology.IsBounded Θ)
    (hΘQ : closure Θ ⊆ d.Q) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d)
    (_hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c) (Cen : ℝ)
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Perron.Internal.Resolutivity.Argument.C30ApplicationInput p n Cen Cst F R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d)
    (_hpositive : PParabolic.Perron.Internal.Resolutivity.Argument.positiveSourceBody d Θ D c W H ns ν)
    (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ms : ℕ → ℕ)
    (hnegative : PParabolic.Perron.Internal.Resolutivity.Argument.negativeSourceBody d Θ D c W H ns wt w ms) :
    (∀ j, ENNReal.ofReal ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j) - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w‖ ≤
      Filter.liminf (fun m => ENNReal.ofReal
        ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).1 -
          PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2‖) atTop) ∧
    (∀ j, Tendsto (fun m => eLpNorm
      (fun z => (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).1 z -
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2 z) -
        (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z))
      2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) atTop (𝓝 0)) := by
  rcases hnegative with ⟨hms, _hsections, _hineq, _hplateau, hF7a, _hfiniteBounds,
    _hwtBounds, _hwBounds, hBounds, _hfixedm, _hwtEq, _hwEq, hlocal, hWeak,
    hwtOutside, hwOutside, _hfiniteOutside, hAE⟩
  obtain ⟨B, hB, hfinite, hwt, hw⟩ := hBounds
  have hF7c : (∀ j, ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      z ∉ Θ → PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z = 0) ∧
      (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∉ Θ → PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z = 0) := by
    refine ⟨hwtOutside, ?_⟩
    filter_upwards [hwOutside] with z hz
    intro hzo
    exact (hz hzo).1
  have hbg : PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundBody d W c.minusH (fun i => c.ψ (ns i)) D.gradient H := by
    rcases _hpositive with ⟨_, _, _, _, _, _, _, _, _, _, hbackground, _, _⟩
    exact hbackground
  have hF8c : (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Θ →
      Tendsto (fun m => eLpNorm
        (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z -
          PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z) p.q (volume.restrict K)) atTop (𝓝 0)) ∧
      (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        Tendsto (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 (ms m)).2 z)
          atTop (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z))) :=
    ⟨fun K hK hKΘ => (hlocal K hK hKΘ).1, hAE⟩
  have hDiagonal : StrictMono ms ∧
      (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        Tendsto (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 (ms m)).2 z)
          atTop (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z))) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ m,
        ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2‖ ≤ B :=
    ⟨hms, hAE, B, hB, fun m => (hfinite 0 m).2⟩
  exact PParabolic.Perron.Internal.Resolutivity.Argument.paired_lsc_at_background p n hn d Θ hΘ hΘb hΘQ D c hc Cen Cst F R h30
    W hW H ns wt w ms hbg.2 hF7a ⟨B, hB, hwt, hw⟩ hF7c hlocal hF8c hDiagonal hWeak

end Wiener.Resolutivity.Argument
end
