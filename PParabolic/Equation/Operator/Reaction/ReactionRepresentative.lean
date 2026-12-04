/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Operator.Euler.ReactionPairing
namespace Wiener
end Wiener
namespace Wiener.IsBoundedNonincreasingReaction
end Wiener.IsBoundedNonincreasingReaction


/-! A common full-measure set for every scalar reaction argument.

The piecewise representative is continuous and antitone at every spatial point.
Its change from the original reaction is confined to a single null set, so it
preserves compositions with arbitrary scalar fields simultaneously.
-/

@[expose] public section

open MeasureTheory Filter

namespace Wiener

/-- The spatial set on which all of the original scalar conditions hold. -/
def _root_.PParabolic.Equation.Internal.reactionGoodSet {n : ℕ} (M : ℝ) (f : PParabolic.Space n → ℝ → ℝ) : Set (PParabolic.Space n) :=
  {x | Continuous (f x) ∧ (∀ s : ℝ, |f x s| ≤ M) ∧ Antitone (f x)}

/-- The common-null-set representative used only for analytic constructions. -/
noncomputable def _root_.PParabolic.Equation.Internal.regularizedReaction {n : ℕ} (M : ℝ)
    (f : PParabolic.Space n → ℝ → ℝ) (x : PParabolic.Space n) (s : ℝ) : ℝ := by
  classical
  exact if x ∈ PParabolic.Equation.Internal.reactionGoodSet M f then f x s else 0

theorem _root_.PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.ae_mem_reactionGoodSet {n : ℕ}
    {D : Set (PParabolic.Space n)} {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∈ PParabolic.Equation.Internal.reactionGoodSet M f := (PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.ae_scalar_conditions (hf := hf))

/-- The set is measurable for the completed restricted spatial measure. -/
theorem _root_.PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.nullMeasurableSet_reactionGoodSet {n : ℕ}
    {D : Set (PParabolic.Space n)} {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) :
    NullMeasurableSet (PParabolic.Equation.Internal.reactionGoodSet M f) (PParabolic.FunctionSpaces.spatialMeasure D) := by
  have hbad : (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.Equation.Internal.reactionGoodSet M f)ᶜ = 0 :=
    mem_ae_iff.mp (PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.ae_mem_reactionGoodSet (hf := hf))
  simpa only [compl_compl] using (NullMeasurableSet.of_null hbad).compl

private theorem regularizedReaction_continuous {n : ℕ} (M : ℝ)
    (f : PParabolic.Space n → ℝ → ℝ) (x : PParabolic.Space n) : Continuous (PParabolic.Equation.Internal.regularizedReaction M f x) := by
  classical
  by_cases hx : x ∈ PParabolic.Equation.Internal.reactionGoodSet M f
  · have heq : PParabolic.Equation.Internal.regularizedReaction M f x = f x := funext fun _ => if_pos hx
    rw [heq]
    exact hx.1
  · have heq : PParabolic.Equation.Internal.regularizedReaction M f x = fun _ => 0 := funext fun _ => if_neg hx
    rw [heq]
    exact continuous_const

private theorem regularizedReaction_antitone {n : ℕ} (M : ℝ)
    (f : PParabolic.Space n → ℝ → ℝ) (x : PParabolic.Space n) : Antitone (PParabolic.Equation.Internal.regularizedReaction M f x) := by
  classical
  by_cases hx : x ∈ PParabolic.Equation.Internal.reactionGoodSet M f
  · have heq : PParabolic.Equation.Internal.regularizedReaction M f x = f x := funext fun _ => if_pos hx
    rw [heq]
    exact hx.2.2
  · intro s t _hst
    simp only [PParabolic.Equation.Internal.regularizedReaction, if_neg hx, le_refl]

/-- The absolute bound also handles the vacuous negative-M, zero-measure case. -/
private theorem regularizedReaction_abs_le {n : ℕ} (M : ℝ)
    (f : PParabolic.Space n → ℝ → ℝ) (x : PParabolic.Space n) (s : ℝ) :
    |PParabolic.Equation.Internal.regularizedReaction M f x s| ≤ |M| := by
  classical
  by_cases hx : x ∈ PParabolic.Equation.Internal.reactionGoodSet M f
  · simpa only [PParabolic.Equation.Internal.regularizedReaction, if_pos hx] using
      (show |f x s| ≤ M from hx.2.1 s).trans (le_abs_self M)
  · simpa only [PParabolic.Equation.Internal.regularizedReaction, if_neg hx, abs_zero] using abs_nonneg M

theorem _root_.PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.ae_regularizedReaction_eq {n : ℕ}
    {D : Set (PParabolic.Space n)} {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ∀ s, PParabolic.Equation.Internal.regularizedReaction M f x s = f x s := by
  filter_upwards [(PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.ae_mem_reactionGoodSet (hf := hf))] with x hx
  intro s
  exact if_pos hx

/-- No measurability of the scalar field is needed for this common-set identity. -/
theorem _root_.PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.regularizedReaction_comp_ae_eq {n : ℕ}
    {D : Set (PParabolic.Space n)} {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) (u : PParabolic.Space n → ℝ) :
    (fun x => PParabolic.Equation.Internal.regularizedReaction M f x (u x)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => f x (u x)) := by
  filter_upwards [(PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.ae_regularizedReaction_eq (hf := hf))] with x hx
  exact hx (u x)

private theorem IsBoundedNonincreasingReaction.regularizedReaction_nullMeasurable_section {n : ℕ}
    {D : Set (PParabolic.Space n)} {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) (s : ℝ) :
    NullMeasurable (fun x => PParabolic.Equation.Internal.regularizedReaction M f x s) (PParabolic.FunctionSpaces.spatialMeasure D) := by
  exact (hf.1.1 s).congr ((PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.regularizedReaction_comp_ae_eq (hf := hf) (fun _ => s))).symm

/-- Joint measurability uses the completed spatial sigma algebra. -/
theorem _root_.PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.regularizedReaction_joint_measurable {n : ℕ}
    {D : Set (PParabolic.Space n)} {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) :
    Measurable (fun z : NullMeasurableSpace (PParabolic.Space n) (PParabolic.FunctionSpaces.spatialMeasure D) × ℝ =>
      PParabolic.Equation.Internal.regularizedReaction M f z.1 z.2) := by
  have hj := measurable_uncurry_of_continuous_of_measurable
    (fun x : NullMeasurableSpace (PParabolic.Space n) (PParabolic.FunctionSpaces.spatialMeasure D) =>
      Wiener.regularizedReaction_continuous M f x)
    (fun s : ℝ => ((Wiener.IsBoundedNonincreasingReaction.regularizedReaction_nullMeasurable_section (hf := hf) s)).measurable')
  exact hj.comp measurable_swap

end Wiener
