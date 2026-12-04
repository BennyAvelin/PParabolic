/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Time-spliced admissible competitors. -/
module
public import PParabolic.Obstacle.Shifted.OrderedObstacleComparison.SpliceMaximum
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_splice_time {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (psi2 : PParabolic.Space n × ℝ → ℝ)
    (hpsi2_smooth : ContDiff ℝ (⊤ : ℕ∞) psi2)
    (hpsi2_compact : HasCompactSupport psi2)
    (hpsi2_support : tsupport psi2 ⊆ d.Q)
    (hpsi2_nonpos : ∀ y ∈ d.Q, psi2 y ≤ 0)
    (hpsi : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      d.psiExtension (x,s) ≤ psi2 (x,s))
    (w1 w2 : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (hobs1 : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      d.psiExtension (x,s) ≤ (w1 s).val.snd x)
    (hobs2 : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      psi2 (x,s) ≤ (w2 s).val.snd x)
    (t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ d.T) :
    ∃ dplus r v1 v2 : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
      dplus = PParabolic.Obstacle.Internal.sourceTimePositivePart d.dimension_pos p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T d.T_pos (w1 - w2) ∧
      (r : ℝ → PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) =ᵐ[
        PParabolic.FunctionSpaces.timeMeasure d.T]
        (Set.Ioc 0 t).indicator (fun s => dplus s) ∧
      v1 = w1 - r ∧
      v2 = w2 + r ∧
      (∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        (dplus s).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
          fun x => Set.indicator {y | ((w1 - w2) s).val.snd y > 0}
            (fun y => ((w1 - w2) s).val.fst.val.snd y) x) ∧
      (∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        (v1 s).val.snd x = if s ∈ Set.Ioc 0 t then
          min ((w1 s).val.snd x) ((w2 s).val.snd x) else (w1 s).val.snd x) ∧
      (∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        (v2 s).val.snd x = if s ∈ Set.Ioc 0 t then
          max ((w1 s).val.snd x) ((w2 s).val.snd x) else (w2 s).val.snd x) ∧
      (∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        d.psiExtension (x,s) ≤ (v1 s).val.snd x) ∧
      (∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        psi2 (x,s) ≤ (v2 s).val.snd x) := by
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_step1 d psi2 hpsi2_smooth hpsi2_compact hpsi2_support hpsi2_nonpos
    hpsi w1 w2 hobs1 hobs2 t ht0 htT

end Wiener.Resolutivity.Obstacle
end
