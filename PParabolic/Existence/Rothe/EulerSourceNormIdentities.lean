/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerJointFieldIntegrability
public import PParabolic.Existence.Rothe.EulerDualBudgetAverages
public import PParabolic.FunctionSpaces.TimeDependent.AffineProfiles
public import PParabolic.Existence.Rothe.Variational.EulerApproximationBounds
public import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Source time norms and subtype transport for the abstract Euler family. -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourceNormsT16GraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourceNormsT16GraphNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

private theorem eulerSourceNormsT16LpNormBound {α E : Type*} [MeasurableSpace α]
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

/-- The source-time `Lᵖ` norm of the Euler bar path is bounded by its p-power integral. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourceBarXNormBound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (B : ℝ)
    (hB : (∫ t, ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t‖ ^ p.val
      ∂PParabolic.FunctionSpaces.timeMeasure d.T) ≤ B) :
    ∃ hf : MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u) p.q (PParabolic.FunctionSpaces.timeMeasure d.T),
      ‖hf.toLp (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u)‖ ≤ B ^ (1 / p.val) := by
  let hf := PParabolic.Existence.Internal.Existence.Rothe.eulerSourceBarTime_memLp d N hN u
  exact ⟨hf, Wiener.Existence.Rothe.eulerSourceNormsT16LpNormBound _ p _ hf B hB⟩

private theorem eulerSourceNormsT16TimeNormTransport {E : Type*} [NormedAddCommGroup E]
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

private theorem eulerSourceNormsT16SubtypeExtensionBound {E : Type*}
    [NormedAddCommGroup E] (T : ℝ) (p : PParabolic.Exponent)
    (g : PParabolic.FunctionSpaces.Evolution.Time 0 T → E)
    (hg : MemLp g p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) (B : ℝ)
    (hB : (∫ t, ‖g t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ≤ B) :
    ∃ f : ℝ → E, ∃ hf : MemLp f p.q (PParabolic.FunctionSpaces.timeMeasure T),
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, f t.val = g t) ∧
      ‖hf.toLp f‖ ≤ B ^ (1 / p.val) := by
  classical
  let f : ℝ → E := fun t =>
    if ht : t ∈ Set.Ioo (0 : ℝ) T then g ⟨t, ht⟩ else 0
  have heq : ∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, f t.val = g t := by
    intro t
    simp only [f, dif_pos t.property]
  have hfg : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val) = g := funext heq
  have hfsub : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
    rw [hfg]
    exact hg
  obtain ⟨hf, hnorm⟩ := eulerSourceNormsT16TimeNormTransport T p.q f hfsub
  refine ⟨f, hf, heq, ?_⟩
  rw [hnorm]
  have hb := eulerSourceNormsT16LpNormBound (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)
    p g hg B hB
  simpa only [hfg] using hb

/-- Extend the affine Euler interpolation from the closed time subtype to the source interval,
with its time-space norm controlled by the given integral bound. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourceHatXNormFromSubtype {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (B : ℝ)
    (hB : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ B) :
    ∃ f : ℝ → d.V, ∃ hf : MemLp f p.q (PParabolic.FunctionSpaces.timeMeasure d.T),
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        f t.val = PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      ‖hf.toLp f‖ ≤ B ^ (1 / p.val) := by
  exact Wiener.Existence.Rothe.eulerSourceNormsT16SubtypeExtensionBound d.T p
    (fun t => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
      (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (PParabolic.Existence.Internal.Evolution.memLp_affineProfile d.T_pos hN u p.q) B hB

end Wiener.Existence.Rothe
end
