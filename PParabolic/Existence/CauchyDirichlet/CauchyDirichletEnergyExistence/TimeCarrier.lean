/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import PParabolic.FunctionSpaces.TimeDependent.StrongTimeAveraging
import PParabolic.FunctionSpaces.ParabolicSobolev.Data.TranslationGradient
import Mathlib.Tactic
import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Transport between the literal open time carrier and the Ioc time measure. -/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

/-- The inclusion of actual interior times preserves the source Ioc measure. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_time_inclusion_measurePreserving (a b : ℝ) :
    MeasurePreserving (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time a b → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (volume.restrict (Ioc a b)) := by
  refine ⟨measurable_subtype_coe, ?_⟩
  rw [PParabolic.FunctionSpaces.Evolution.timeMeasure, map_comap_subtype_coe measurableSet_Ioo]
  exact Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))

/-- Restriction to actual times is an isometry on each Bochner Lp space. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeRestriction (a b : ℝ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Lp E q (volume.restrict (Ioc a b)) →ₗᵢ[ℝ]
      Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
  Lp.compMeasurePreservingₗᵢ ℝ (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time a b → ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_time_inclusion_measurePreserving a b)

/-- The restriction is represented by ordinary evaluation at the same time. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeRestriction_coe (a b : ℝ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Lp E q (volume.restrict (Ioc a b))) :
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeRestriction a b q E f : PParabolic.FunctionSpaces.Evolution.Time a b → E) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a b] fun t => f t.val := by
  exact Lp.coeFn_compMeasurePreserving f (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_time_inclusion_measurePreserving a b)
private def dd12_timeExtend {a b : ℝ} {E : Type*} [Zero E]
    (f : PParabolic.FunctionSpaces.Evolution.Time a b → E) (t : ℝ) : E :=
  if h : t ∈ Ioo a b then f ⟨t, h⟩ else 0

private theorem dd12_timeExtend_val {a b : ℝ} {E : Type*} [Zero E]
    (f : PParabolic.FunctionSpaces.Evolution.Time a b → E) (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
    dd12_timeExtend f t.val = f t := by
  simp only [dd12_timeExtend, dif_pos t.property]

private theorem dd12_timeExtend_memLp {a b : ℝ} {q : ℝ≥0∞} {E : Type*}
    [NormedAddCommGroup E] (f : PParabolic.FunctionSpaces.Evolution.Time a b → E)
    (hf : MemLp f q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    MemLp (dd12_timeExtend f) q (volume.restrict (Ioc a b)) := by
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
  rw [← map_comap_subtype_coe measurableSet_Ioo]
  apply (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff.mpr
  simpa only [Function.comp_def, dd12_timeExtend_val, PParabolic.FunctionSpaces.Evolution.timeMeasure] using hf

/-- Every source time Lp class is the restriction of an Ioc time Lp class. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeRestriction_surjective (a b : ℝ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Function.Surjective (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeRestriction a b q E) := by
  intro u
  let h := Wiener.Resolutivity.Dirichlet.dd12_timeExtend_memLp (fun t => u t) (Lp.memLp u)
  let v := h.toLp (Wiener.Resolutivity.Dirichlet.dd12_timeExtend (fun t => u t))
  refine ⟨v, ?_⟩
  apply Lp.ext
  have h₁ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeRestriction_coe a b q E v
  have h₂ := (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_time_inclusion_measurePreserving a b).quasiMeasurePreserving.ae h.coeFn_toLp
  filter_upwards [h₁, h₂] with t ht ht'
  exact ht.trans (ht'.trans (Wiener.Resolutivity.Dirichlet.dd12_timeExtend_val (fun s => u s) t))

/-- The two Bochner Lp carriers are canonically linearly isometric. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeLpEquiv (a b : ℝ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Lp E q (volume.restrict (Ioc a b)) ≃ₗᵢ[ℝ]
      Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
  LinearIsometryEquiv.ofSurjective (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeRestriction a b q E)
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeRestriction_surjective a b q E)

/-- The inverse transport preserves the given source Lp representative. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeLpEquiv_symm_coe (a b : ℝ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeLpEquiv a b q E).symm u t.val) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a b] fun t => u t := by
  have h := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeRestriction_coe a b q E ((PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeLpEquiv a b q E).symm u)
  rw [show PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeRestriction a b q E ((PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeLpEquiv a b q E).symm u) = u from
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_timeLpEquiv a b q E).apply_symm_apply u] at h
  exact h.symm

end Wiener.Resolutivity.Dirichlet
end
