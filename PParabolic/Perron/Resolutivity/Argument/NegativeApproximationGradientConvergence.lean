/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.Perron.Resolutivity.Argument.FPositiveSource
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationPlateauEquations
import PParabolic.Perron.Resolutivity.Argument.SourceGradientLimitPassage
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationFiniteEnergy
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationValueLimits
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationWeakLimits
import Mathlib.Tactic.NormNum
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

/-- Assuming `hc` gives the initial correction choices, `h30` gives the physical family
estimates, `hW` identifies the obstacle family, `h6a` and `h6d` give the positive correction
bounds, and `hF7b` identifies the negative limits and supplies a uniform gradient bound, the
limits satisfy their equations and the negative gradients converge locally in `L^q`. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.negative_source_F2_from_c30 {n : ℕ} (p : PParabolic.Exponent)
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (hΘQ : closure Θ ⊆ d.Q) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) 
    (h6a : PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody d W c.minusH c.ψ D.gradient c.h c.M c.ρ H)
    (h6d : StrictMono ns ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundBody d W c.minusH (fun j => c.ψ (ns j)) D.gradient H)
    (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d)
    (hF7b :
      (∀ j, ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z = sInf (Set.range fun m =>
          PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z)) ∧
      (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z = sInf (Set.range fun m =>
          PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z)) ∧
      ∃ B : ℝ, 0 ≤ B ∧
        (∀ j, PParabolic.Perron.Internal.Resolutivity.Argument.bochnerSections (wt j)) ∧ PParabolic.Perron.Internal.Resolutivity.Argument.bochnerSections w ∧
        (∀ j m, ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1‖ ≤ B ∧
          ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2‖ ≤ B) ∧
        (∀ j, ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j)‖ ≤ B) ∧ ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w‖ ≤ B) :
    (∀ j, PParabolic.Perron.Internal.Resolutivity.Argument.negativeLimitEquation d Θ c.q (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j) (wt j) ∧
      ∀ K, IsCompact K → K ⊆ Θ → Tendsto (fun m => eLpNorm
        (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z -
          PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j) z) p.q (volume.restrict K)) atTop (𝓝 0)) ∧
    (PParabolic.Perron.Internal.Resolutivity.Argument.negativeLimitEquation d Θ c.q (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) w ∧
      ∀ K, IsCompact K → K ⊆ Θ → Tendsto (fun m => eLpNorm
        (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z -
          PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z) p.q (volume.restrict K)) atTop (𝓝 0)) := by
  rcases hF7b with ⟨hwt, hw, B, hB, hwtsec, hwsec, hfiniteBound, _hwtBound, _hwBound⟩
  have hvalue := PParabolic.Perron.Internal.Resolutivity.Argument.negative_f7a_value_limits p d Θ D c Cen Cst F R h30 W hW H ns h6a h6d hc
  have hp := hvalue.2.2.2.2 p.q p.q_one_lt.le p.q_lt_top.ne
  have h₂ := hvalue.2.2.2.2 2 (by norm_num) (by norm_num)
  have hsections := PParabolic.Perron.Internal.Resolutivity.Argument.negative_c12a_finite_identities p d D c Cen Cst F R h30 W hW H ns
  have hplateau := (PParabolic.Perron.Internal.Resolutivity.Argument.negative_c30_plateau_equations p d Θ hΘ hΘQ D c hc Cen Cst F R h30
    W hW H ns h6a h6d).2.2
  constructor
  · intro j
    have hconvp := Wiener.Resolutivity.Argument.convergence_to_ae_pinned
      (fun m z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z)
      _ (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j)) (hwt j) (hp.1 j).2.1 (hp.1 j).2.2
    have hconv₂ := Wiener.Resolutivity.Argument.convergence_to_ae_pinned
      (fun m z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z)
      _ (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j)) (hwt j) (h₂.1 j).2.1 (h₂.1 j).2.2
    apply PParabolic.Perron.Internal.Resolutivity.Argument.source_F2_passage p d Θ hΘ (subset_closure.trans hΘQ) c.q
      (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j) (fun m => (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1)
      (wt j) (fun m => (hsections j m).1) (hwtsec j)
      (h₂.1 j).1 hconv₂.1 B hB (fun m => (hfiniteBound j m).1) hconvp.2 hconv₂.2
    intro K hK hKΘ
    obtain ⟨N,hN⟩ := hplateau K hK hKΘ
    exact ⟨N, fun m hm φ hsφ => ⟨(hN m hm j φ hsφ).1, (hN m hm j φ hsφ).2.2.1⟩⟩
  · have hconvp := Wiener.Resolutivity.Argument.convergence_to_ae_pinned
      (fun m z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z)
      _ (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w) hw hp.2.2.1 hp.2.2.2
    have hconv₂ := Wiener.Resolutivity.Argument.convergence_to_ae_pinned
      (fun m z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z)
      _ (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w) hw h₂.2.2.1 h₂.2.2.2
    apply PParabolic.Perron.Internal.Resolutivity.Argument.source_F2_passage p d Θ hΘ (subset_closure.trans hΘQ) c.q
      (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) (fun m => (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2)
      w (fun m => (hsections 0 m).2.2.1) hwsec
      h₂.2.1 hconv₂.1 B hB (fun m => (hfiniteBound 0 m).2) hconvp.2 hconv₂.2
    intro K hK hKΘ
    obtain ⟨N,hN⟩ := hplateau K hK hKΘ
    exact ⟨N, fun m hm φ hsφ => ⟨(hN m hm 0 φ hsφ).2.1, (hN m hm 0 φ hsφ).2.2.2⟩⟩
end Wiener.Resolutivity.Argument
end
