/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.FunctionSpaces.TimeDependent.TimeDifferenceQuotients
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter Set
open scoped ENNReal
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerTimeLpNormBound {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (μ : Measure α) (p : PParabolic.Exponent) (f : α → E)
    (hf : MemLp f p.q μ) (B : ℝ)
    (hB : (∫ x, ‖f x‖ ^ p.val ∂μ) ≤ B) :
    ‖hf.toLp f‖ ≤ B ^ (1 / p.val) := by
  rw [Lp.norm_toLp, toReal_eLpNorm]
  change lpNorm f (.ofReal p.val) μ ≤ B ^ (1 / p.val)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp [p.pos.not_ge])
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal p.pos.le]
  simpa only [one_div] using Real.rpow_le_rpow
    (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    hB (div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) p.pos.le)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceTimeNormTransport {E : Type*} [NormedAddCommGroup E]
    (T : ℝ) (q : ℝ≥0∞) (f : ℝ → E)
    (hf : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val) q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    ∃ hg : MemLp f q (PParabolic.FunctionSpaces.timeMeasure T),
      ‖hg.toLp f‖ = ‖hf.toLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val)‖ := by
  have hmap : Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) = PParabolic.FunctionSpaces.timeMeasure T := by
    change Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) = volume.restrict (Set.Ioo 0 T)
    exact map_comap_subtype_coe measurableSet_Ioo volume
  have hg : MemLp f q (PParabolic.FunctionSpaces.timeMeasure T) := by
    rw [← hmap, (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff]
    exact hf
  refine ⟨hg, ?_⟩
  rw [Lp.norm_toLp, Lp.norm_toLp, ← hmap,
    (MeasurableEmbedding.subtype_coe measurableSet_Ioo).eLpNorm_map_measure]
  rfl


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerTimeSubtypeExtensionBound {E : Type*} [NormedAddCommGroup E]
    (T : ℝ) (p : PParabolic.Exponent) (g : PParabolic.FunctionSpaces.Evolution.Time 0 T → E)
    (hg : MemLp g p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) (B : ℝ)
    (hB : (∫ t, ‖g t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ≤ B) :
    ∃ f : ℝ → E, ∃ hf : MemLp f p.q (PParabolic.FunctionSpaces.timeMeasure T),
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, f t.val = g t) ∧ ‖hf.toLp f‖ ≤ B ^ (1 / p.val) := by
  classical
  let f : ℝ → E := fun t => if ht : t ∈ Set.Ioo (0 : ℝ) T then g ⟨t, ht⟩ else 0
  have heq : ∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, f t.val = g t := by
    intro t
    simp only [f, dif_pos t.property]
  have hfg : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val) = g := funext heq
  have hfsub : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by rw [hfg]; exact hg
  obtain ⟨hf, hnorm⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceTimeNormTransport T p.q f hfsub
  refine ⟨f, hf, heq, ?_⟩
  rw [hnorm]
  have hb := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerTimeLpNormBound (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) p g hg B hB
  simpa only [hfg] using hb


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceTimeNormBoundFromSubtype {E : Type*} [NormedAddCommGroup E]
    (T : ℝ) (p : PParabolic.Exponent) (f : ℝ → E) (hf : MemLp f p.q (PParabolic.FunctionSpaces.timeMeasure T)) (B : ℝ)
    (hB : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, ‖f t.val‖ ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ≤ B) :
    ‖hf.toLp f‖ ≤ B ^ (1 / p.val) := by
  have hmap : Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) = PParabolic.FunctionSpaces.timeMeasure T := by
    change Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) = volume.restrict (Set.Ioo 0 T)
    exact map_comap_subtype_coe measurableSet_Ioo volume
  have hfsub : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
    rw [← hmap, (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff] at hf
    exact hf
  obtain ⟨hg, hnorm⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceTimeNormTransport T p.q f hfsub
  have hnorm' : ‖hf.toLp f‖ = ‖hfsub.toLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val)‖ := by
    simpa only using hnorm
  rw [hnorm']
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerTimeLpNormBound (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) p _ hfsub B hB

end Wiener.Resolutivity.Obstacle
end
