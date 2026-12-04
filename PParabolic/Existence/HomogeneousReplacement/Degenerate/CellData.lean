/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.CellEuler
public import PParabolic.Equation.Operator.Euler.ReactionPairing
public import Mathlib.MeasureTheory.Measure.WithDensity
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement


/-! Discrete forcing averages and rough-shift restrictions for the original
space-time data. These identities ensure cell membership before each step. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Wiener.Replacement

/-- Literal pointwise time-cell average of the given forcing. -/
@[expose] noncomputable def _root_.PParabolic.Existence.Internal.Replacement.cellForcing {n : ℕ} {b T : ℝ}
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (f : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (x : PParabolic.Space n) : ℝ :=
  (∫ τ, f x τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) / (t.val - s.val)

/-- A scalar forcing is a constant-in-the-value bounded reaction, solely to reuse
the existing actual-cell averaging theorem. -/
private theorem forcing_as_reaction {n : ℕ} {D : Set (PParabolic.Space n)} {b T M : ℝ}
    {f : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hf : AEStronglyMeasurable (fun xt : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f xt.1 xt.2)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hbound : ∀ᵐ xt ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |f xt.1 xt.2| ≤ M) :
    PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M (fun x τ _ => f x τ) := by
  refine ⟨⟨fun _ => hf.aemeasurable.nullMeasurable, ae_of_all _ fun _ => continuous_const⟩, ?_⟩
  filter_upwards [hbound] with xt hxt
  exact ⟨fun _ => hxt, fun _ _ _ => le_rfl⟩

/-- Bounded given forcing produces an actual L2 cell datum; no L2 average is an
additional assumption. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.cellForcing_memLp_two {n : ℕ} {D : Set (PParabolic.Space n)}
    (hb : Bornology.IsBounded D) {b T M : ℝ}
    {f : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hf : AEStronglyMeasurable (fun xt : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f xt.1 xt.2)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hbound : ∀ᵐ xt ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |f xt.1 xt.2| ≤ M)
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val) :
    MemLp (PParabolic.Existence.Internal.Replacement.cellForcing s t f) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hr := (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.cellReaction (hg := (Wiener.Replacement.forcing_as_reaction hf hbound)) s t hst)
  exact (PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.comp_memLp_two (hf := hr) (aestronglyMeasurable_const (b := (0 : ℝ))))

/-- Actual spatial L2 class of the original forcing average. -/
@[expose] noncomputable def _root_.PParabolic.Existence.Internal.Replacement.cellForcingLp {n : ℕ} {D : Set (PParabolic.Space n)}
    (hb : Bornology.IsBounded D) {b T M : ℝ}
    {f : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hf : AEStronglyMeasurable (fun xt : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f xt.1 xt.2)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hbound : ∀ᵐ xt ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |f xt.1 xt.2| ≤ M)
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val) : PParabolic.FunctionSpaces.ValueLp D :=
  (PParabolic.Existence.Internal.Replacement.cellForcing_memLp_two hb hf hbound s t hst).toLp (PParabolic.Existence.Internal.Replacement.cellForcing s t f)

theorem _root_.PParabolic.Existence.Internal.Replacement.cellForcingLp_ae {n : ℕ} {D : Set (PParabolic.Space n)}
    (hb : Bornology.IsBounded D) {b T M : ℝ}
    {f : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hf : AEStronglyMeasurable (fun xt : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f xt.1 xt.2)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hbound : ∀ᵐ xt ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |f xt.1 xt.2| ≤ M)
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val) :
    (PParabolic.Existence.Internal.Replacement.cellForcingLp hb hf hbound s t hst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      PParabolic.Existence.Internal.Replacement.cellForcing s t f :=
  (PParabolic.Existence.Internal.Replacement.cellForcing_memLp_two hb hf hbound s t hst).coeFn_toLp

/-- Nonnegativity of the original forcing survives the literal cell averaging. -/
private theorem cellForcing_nonneg {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    {f : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hf : ∀ᵐ xt ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f xt.1 xt.2)
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ PParabolic.Existence.Internal.Replacement.cellForcing s t f x := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
    dsimp [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]; infer_instance
  have hle : (PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ≤
      PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  have hcell := Measure.ae_ae_of_ae_prod (hf.filter_mono (ae_mono hle))
  exact hcell.mono fun x hx => div_nonneg (integral_nonneg_of_ae hx) (sub_pos.mpr hst).le

/-- Restricting a given Lp space-time shift to a normalized time cell preserves
its actual field and requires no boundedness or temporal continuity. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.memLp_normalizedCell {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    (p : PParabolic.Exponent) {a : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n}
    (ha : MemLp a p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val) :
    MemLp a p.q ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
    dsimp [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]; infer_instance
  have hle : (PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ≤
      PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  rw [PParabolic.Existence.Internal.Replacement.normalizedCellMeasure, Measure.prod_smul_right]
  exact (ha.mono_measure hle).smul_measure
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hst)))

end Wiener.Replacement
