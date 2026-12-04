/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Operator.Euler.Reaction
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
namespace Wiener
end Wiener
namespace Wiener.IsBoundedNonincreasingReaction
end Wiener.IsBoundedNonincreasingReaction
namespace Wiener.IsCaratheodoryOn
end Wiener.IsCaratheodoryOn


/-! Measurability and integrability of the bounded Euler reaction pairing. -/

@[expose] public section

open MeasureTheory

namespace Wiener

/-- A Carathéodory reaction composed with an a.e. strongly measurable scalar field
is a.e. strongly measurable.  The spatial sections are only null measurable. -/
theorem _root_.PParabolic.Equation.Internal.IsCaratheodoryOn.comp_aestronglyMeasurable {n : ℕ}
    {D : Set (PParabolic.Space n)} {f : PParabolic.Space n → ℝ → ℝ} (hf : PParabolic.Equation.Internal.IsCaratheodoryOn D f)
    {u : PParabolic.Space n → ℝ} (hu : AEStronglyMeasurable u (PParabolic.FunctionSpaces.spatialMeasure D)) :
    AEStronglyMeasurable (fun x => f x (u x)) (PParabolic.FunctionSpaces.spatialMeasure D) := by
  classical
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let X := NullMeasurableSpace (PParabolic.Space n) μ
  let good : Set X := {x | Continuous (f x)}
  have hgood_ae : ∀ᵐ x : X ∂μ.completion, x ∈ good := by
    change ∀ᵐ x : PParabolic.Space n ∂μ, Continuous (f x)
    exact hf.2
  have hbad : @MeasurableSet X inferInstance goodᶜ :=
    measurableSet_of_null (mem_ae_iff.mp hgood_ae)
  have hgood : @MeasurableSet X inferInstance good := by
    simpa only [compl_compl] using hbad.compl
  let corrected : ℝ → X → ℝ := fun s x => if x ∈ good then f x s else 0
  have hcorrected_cont (x : X) : Continuous (fun s => corrected s x) := by
    by_cases hx : x ∈ good
    · have hx' : Continuous (f x) := hx
      simpa only [corrected, if_pos hx] using hx'
    · simp only [corrected, if_neg hx]
      exact continuous_const
  have hcorrected_meas (s : ℝ) : Measurable (corrected s) := by
    refine Measurable.piecewise hgood ?_ measurable_const
    exact (hf.1 s).measurable'
  have hjoint : Measurable (Function.uncurry corrected) :=
    measurable_uncurry_of_continuous_of_measurable hcorrected_cont hcorrected_meas
  have hu' : Measurable (fun x : X => u x) := by
    exact hu.aemeasurable.nullMeasurable.measurable'
  have hcomp : Measurable (fun x : X => corrected (u x) x) := by
    exact hjoint.comp (hu'.prodMk measurable_id)
  have hae : (fun x : X => corrected (u x) x) =ᵐ[μ.completion]
      (fun x => f x (u x)) := by
    filter_upwards [hgood_ae] with x hx
    exact if_pos hx
  have hnull : NullMeasurable (fun x => f x (u x)) μ := by
    have hc : NullMeasurable (fun x : PParabolic.Space n => corrected (u x) x) μ := hcomp
    exact NullMeasurable.congr hc hae
  exact hnull.aemeasurable.aestronglyMeasurable

/-- A uniformly bounded Carathéodory reaction belongs to `L²` on a finite
restricted spatial measure after composition with any measurable value. -/
theorem _root_.PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.comp_memLp_two {n : ℕ}
    {D : Set (PParabolic.Space n)} [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)]
    {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ} (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f)
    {u : PParabolic.Space n → ℝ} (hu : AEStronglyMeasurable u (PParabolic.FunctionSpaces.spatialMeasure D)) :
    MemLp (fun x => f x (u x)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := by
  apply MemLp.of_bound (hf.1.comp_aestronglyMeasurable hu) M
  filter_upwards [hf.2] with x hx
  simpa only [Real.norm_eq_abs] using hx.1 (u x)

/-- The bounded reaction paired with an actual `L²` value representative is
integrable on a finite restricted spatial measure. -/
theorem _root_.PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.integrable_mul_value {n : ℕ}
    {D : Set (PParabolic.Space n)} [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)]
    {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ} (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f)
    {u v : PParabolic.Space n → ℝ} (hu : AEStronglyMeasurable u (PParabolic.FunctionSpaces.spatialMeasure D))
    (hv : MemLp v 2 (PParabolic.FunctionSpaces.spatialMeasure D)) :
    Integrable (fun x => f x (u x) * v x) (PParabolic.FunctionSpaces.spatialMeasure D) := by
  exact ((PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.comp_memLp_two (hf := hf) hu)).integrable_mul hv

/-- The same pairing is integrable when the test value is supplied as the
canonical representative of the local Euler energy space. -/
theorem _root_.PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.integrable_mul_energyValue {n : ℕ}
    {D : Set (PParabolic.Space n)} [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)]
    {p : PParabolic.Exponent} {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f)
    {u : PParabolic.Space n → ℝ} (hu : AEStronglyMeasurable u (PParabolic.FunctionSpaces.spatialMeasure D))
    (v : PParabolic.FunctionSpaces.EnergySpace p D) :
    Integrable (fun x => f x (u x) * (v.value : PParabolic.Space n → ℝ) x)
      (PParabolic.FunctionSpaces.spatialMeasure D) := by
  exact (PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.integrable_mul_value (hf := hf) hu (Lp.memLp v.value))

end Wiener
