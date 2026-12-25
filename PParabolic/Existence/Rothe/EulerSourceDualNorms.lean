/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerBarDualIntegrability
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Source-time dual norm bounds for the abstract Euler representatives. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourceDualNormsGraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourceDualNormsGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourceDualNormsDualNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourceDualNormsDualNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d

private theorem eulerSourceDualNormsTimeNormTransport {E : Type*}
    [NormedAddCommGroup E] (T : ℝ) (q : ℝ≥0∞) (f : ℝ → E)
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

private theorem eulerSourceDualNormsTimeNormBoundFromSubtype {E : Type*}
    [NormedAddCommGroup E] (T : ℝ) (p : PParabolic.Exponent) (f : ℝ → E)
    (hf : MemLp f p.q (PParabolic.FunctionSpaces.timeMeasure T)) (B : ℝ)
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
    rw [← hmap, (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff]
      at hf
    exact hf
  obtain ⟨hg, hnorm⟩ := eulerSourceDualNormsTimeNormTransport T p.q f hfsub
  have hnorm' : ‖hf.toLp f‖ =
      ‖hfsub.toLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val)‖ := by
    simpa only using hnorm
  rw [hnorm']
  rw [Lp.norm_toLp, toReal_eLpNorm]
  change lpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val) (.ofReal p.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ≤ B ^ (1 / p.val)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp [p.pos.not_ge])
    ENNReal.ofReal_ne_top hfsub.aestronglyMeasurable, ENNReal.toReal_ofReal p.pos.le]
  simpa only [one_div] using Real.rpow_le_rpow
    (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    hB (div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) p.pos.le)

/-- A budget on the averaged Euler operator gives its source-time dual norm. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourcePAtBarXStarBound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (B : ℝ)
    (hB : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      PParabolic.Existence.Internal.Existence.Rothe.eulerPAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ B) :
    ∃ hf : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN
      (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u)) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T),
      ‖hf.toLp (PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN
        (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u))‖ ≤ B ^ (1 / p.conjugate) := by
  let f := PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u)
  have hf := PParabolic.Existence.Internal.Existence.Rothe.eulerPPath_memLp d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u)
  refine ⟨hf, ?_⟩
  have hb : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, ‖f t.val‖ ^ p.dual.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ B := by
    simpa only [f, PParabolic.Existence.Internal.Existence.Rothe.eulerPAtBarNorm, PParabolic.Exponent.dual_val] using hB
  simpa only [PParabolic.Exponent.dual_val] using
    Wiener.Existence.Rothe.eulerSourceDualNormsTimeNormBoundFromSubtype d.T p.dual f hf B hb

/-- A budget on the discrete derivative path gives its source-time dual norm. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourceDStepXStarBound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) (B : ℝ)
    (hB : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      PParabolic.Existence.Internal.Existence.Rothe.eulerDStepNorm d N hN u t.val ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ B) :
    ∃ hf : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T),
      ‖hf.toLp (PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u)‖ ≤ B ^ (1 / p.conjugate) := by
  let f := PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u
  have hf := PParabolic.Existence.Internal.Existence.Rothe.eulerDStep_memLp d N hN u
  refine ⟨hf, ?_⟩
  have hb : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, ‖f t.val‖ ^ p.dual.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ B := by
    simpa only [f, PParabolic.Existence.Internal.Existence.Rothe.eulerDStepNorm, PParabolic.Exponent.dual_val] using hB
  simpa only [PParabolic.Exponent.dual_val] using
    Wiener.Existence.Rothe.eulerSourceDualNormsTimeNormBoundFromSubtype d.T p.dual f hf B hb

end Wiener.Existence.Rothe
end
