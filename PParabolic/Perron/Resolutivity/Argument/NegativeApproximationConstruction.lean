/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.Perron.Resolutivity.Argument.FPositiveSource
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationValueLimits
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationWeakLimits
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationFiniteEnergy
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationBarriers
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationFiniteInequalities
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationPlateauEquations
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationGradientConvergence
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationWeakGradients
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationWZeroGradient
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationFixedM
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationLimitBody
import PParabolic.Regularity.Continuity.Argument.DiagonalLocalAe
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
/-- The full negative source construction, over the already fixed positive family. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.negative_source_construction {n : ℕ} (_hn : 1 ≤ n) (p : PParabolic.Exponent)
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (hΘb : Bornology.IsBounded Θ) (hΘQ : closure Θ ⊆ d.Q)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (_hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) (ν : PParabolic.Perron.Internal.Resolutivity.Argument.SourceReactionFamily d) (hpositive : PParabolic.Perron.Internal.Resolutivity.Argument.positiveSourceBody d Θ D c W H ns ν) :
    ∃ (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ms : ℕ → ℕ),
      PParabolic.Perron.Internal.Resolutivity.Argument.negativeSourceBody d Θ D c W H ns wt w ms := by
  have h6a : PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody d W c.minusH c.ψ D.gradient c.h c.M c.ρ H := hpositive.2.2.1
  have h6d : StrictMono ns ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundBody d W c.minusH (fun j => c.ψ (ns j)) D.gradient H :=
    ⟨hpositive.1,hpositive.2.2.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨wt,w,hF7b⟩ := PParabolic.Perron.Internal.Resolutivity.Argument.negative_f7b_source_limits p d Θ D c Cen Cst F R h30
    W hW H ns h6a h6d hc
  have h7a := PParabolic.Perron.Internal.Resolutivity.Argument.negative_f7a_value_limits p d Θ D c Cen Cst F R h30 W hW H ns h6a h6d hc
  have hbar := PParabolic.Perron.Internal.Resolutivity.Argument.negative_c12b_barriers p d Θ D c Cen Cst F R h30 W hW H ns h6a h6d hc
  have hlim := PParabolic.Perron.Internal.Resolutivity.Argument.negative_pinned_limit_body p d D c W H ns wt w h7a hF7b hbar
  have hsections := PParabolic.Perron.Internal.Resolutivity.Argument.negative_c12a_finite_identities p d D c Cen Cst F R h30 W hW H ns
  have hineq := PParabolic.Perron.Internal.Resolutivity.Argument.negative_finite_inequalities p d D c Cen Cst F R h30 W hW H ns
  have hplateau := (PParabolic.Perron.Internal.Resolutivity.Argument.negative_c30_plateau_equations p d Θ hΘ hΘQ D c hc
    Cen Cst F R h30 W hW H ns h6a h6d).2.2
  have hboth := PParabolic.Perron.Internal.Resolutivity.Argument.negative_source_F2_from_c30 p d Θ hΘ hΘQ D c hc
    Cen Cst F R h30 W hW H ns h6a h6d wt w hF7b
  have hweak := PParabolic.Perron.Internal.Resolutivity.Argument.negative_weak_gradients p d Θ D c hc Cen Cst F R h30
    W hW H ns h6a h6d wt w hF7b
  have hzero := PParabolic.Perron.Internal.Resolutivity.Argument.negative_w_zero_gradients p d Θ D c hc Cen Cst F R h30
    W hW H ns h6a h6d wt w hF7b
  have hfixed := PParabolic.Perron.Internal.Resolutivity.Argument.negative_fixed_m_value_limit p d Θ D c hc Cen Cst F R h30
    W hW H ns h6a h6d
  obtain ⟨ms,hms,hAE⟩ := PParabolic.Regularity.Internal.Resolutivity.exists_increasing_subseq_ae_of_local_eLpNorm_tendsto
    p d.dimension_pos Θ hΘ hΘb
    (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2) (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w)
    (fun m => (Lp.stronglyMeasurable _).aestronglyMeasurable)
    (Lp.stronglyMeasurable _).aestronglyMeasurable (fun K hK hKΘ => hboth.2.2 K hK hKΘ)
  have hInside : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∈ Θ →
      Tendsto (fun k => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 (ms k)).2 z)
        atTop (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z)) := by
    have hVol := (ae_restrict_iff' hΘ.measurableSet).mp hAE
    exact ae_mono ((PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d).ge.trans Measure.restrict_le_self) hVol
  have hGlobal : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      Tendsto (fun k => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 (ms k)).2 z)
        atTop (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z)) := by
    filter_upwards [hInside, ae_all_iff.mpr (fun m => hzero.2.2 m), hzero.2.1]
      with z hIn hFin hLim
    by_cases hzΘ : z ∈ Θ
    · exact hIn hzΘ
    · have hconst : Tendsto
          (fun k => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 (ms k)).2 z)
          atTop (𝓝 (0 : PParabolic.HilbertVec n)) :=
        tendsto_const_nhds.congr (fun k => ((hFin (ms k) hzΘ).2).symm)
      simpa only [(hLim hzΘ).2] using hconst
  obtain ⟨B,hB,_hwtsec,_hwsec,hfinite,hwtBound,hwBound⟩ := hF7b.2.2
  refine ⟨wt,w,ms,hms,hsections,hineq,hplateau,hlim.1,?_,hlim.2.1,hlim.2.2,
    ⟨B,hB,hfinite,hwtBound,hwBound⟩,hfixed.2,?_,hboth.2.1,?_,hweak.2.2,
    hzero.1,hzero.2.1,?_,hGlobal⟩
  · intro j m
    filter_upwards [hbar j m] with z hb
    exact ⟨hb.1,hb.2.2.2.1,hb.2.2.1,hb.2.1,hb.2.2.2.2.2,hb.2.2.2.2.1⟩
  · intro j
    exact (hboth.1 j).1
  · intro K hK hKΘ
    exact ⟨hboth.2.2 K hK hKΘ,fun j => (hboth.1 j).2 K hK hKΘ⟩
  · intro m
    exact (hzero.2.2 m).mono (fun z hz hnot => (hz hnot).2)
end Wiener.Resolutivity.Argument
end
