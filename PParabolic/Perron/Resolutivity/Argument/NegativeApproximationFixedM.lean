/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.Perron.Resolutivity.Argument.FPositiveSource
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationFixedPaths
import PParabolic.Perron.Resolutivity.Argument.PairedPathL2Bound
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationFiniteEnergy
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationValueLimits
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
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.negative_fixed_m_value_limit {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.ShiftedObstacleData n p)
    (Θ : Set (PParabolic.Space n × ℝ)) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) 
    (h6a : PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody d W c.minusH c.ψ D.gradient c.h c.M c.ρ H)
    (h6d : StrictMono ns ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundBody d W c.minusH (fun j => c.ψ (ns j)) D.gradient H) :
    (∀ j m,
      MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1) 2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      MemLp (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2) 2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      MemLp (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z -
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2 z)
        2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) ∧
    ∀ m, Tendsto (fun j => eLpNorm
      (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z -
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2 z)
      2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) atTop (𝓝 0) := by
  have hpaths := PParabolic.Perron.Internal.Resolutivity.Argument.negative_fixed_m_uniform_paths p d Θ D c Cen Cst F R h30 W hW H ns h6a h6d
  have hsections := PParabolic.Perron.Internal.Resolutivity.Argument.negative_c12a_finite_identities p d D c Cen Cst F R h30 W hW H ns
  have hvalue := PParabolic.Perron.Internal.Resolutivity.Argument.negative_f7a_value_limits p d Θ D c Cen Cst F R h30 W hW H ns h6a h6d hc
  have htwo := hvalue.2.2.2.2 2 (by norm_num) (by norm_num)
  have hfinite (j m : ℕ) : MemLp
      (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z -
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z)
      2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := ((htwo.1 j).1 m).sub (htwo.2.1 m)
  let C := (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / (2 : ℝ))
  have hC : 0 ≤ C := Real.rpow_nonneg ENNReal.toReal_nonneg _
  refine ⟨fun j m => ⟨(htwo.1 j).1 m,htwo.2.1 m,hfinite j m⟩, ?_⟩
  intro m
  have hreal : Tendsto (fun j => (eLpNorm
      (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z -
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z)
      2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let δ := ε / (C + 1)
    have hδ : 0 < δ := div_pos hε (by linarith only [hC])
    have hδε : δ * (C + 1) = ε := by
      dsimp only [δ]
      exact div_mul_cancel₀ ε (by linarith only [hC])
    have hsmall : δ * C < ε := by nlinarith only [hδε,hδ]
    filter_upwards [hpaths m δ hδ] with j hj
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg]
    have hbound := PParabolic.Perron.Internal.Resolutivity.Argument.source_pair_l2_of_path_bound d
      (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2
      (hsections j m).1 (hsections 0 m).2.2.1
      (hsections j m).2.1 (hsections 0 m).2.2.2
      (hfinite j m) δ hδ.le (fun t => (hj t).le)
    exact hbound.trans_lt hsmall
  have he := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hreal
  have heq (j : ℕ) : ENNReal.ofReal ((eLpNorm
      (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z -
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z)
      2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal) = eLpNorm
      (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z -
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z)
      2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := ENNReal.ofReal_toReal (hfinite j m).eLpNorm_ne_top
  have he' := he.congr heq
  have he'' : Tendsto (fun j => eLpNorm
      (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z -
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z)
      2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using he'
  exact he''.congr (fun j => congrArg (fun v : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d => eLpNorm
    (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue v z)
    2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (show (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 = (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2 from rfl))
end Wiener.Resolutivity.Argument
end
