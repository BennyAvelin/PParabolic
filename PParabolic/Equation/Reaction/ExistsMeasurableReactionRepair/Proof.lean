/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Evolution.CellReaction
public import PParabolic.Equation.Operator.Reaction.ScalarPrimitive
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import PParabolic.Equation.Operator.Reaction.MeasurableRepair

/-! Proof of theorem `PParabolic.Equation.Reaction.exists_measurable_reaction_repair` (manuscript, `supp:lem:reaction-repair`).-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace PParabolic.Internal.TierA

/-- (manuscript, `supp:lem:reaction-repair`): Assemble the common-set repair and
signed-primitive outputs with shared witnesses.
-/
theorem exists_measurable_reaction_repair
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (g : X → ℝ → ℝ) (M : ℝ)
    (hm : ∀ r, AEStronglyMeasurable (fun x => g x r) μ)
    (hc : ∀ᵐ x ∂μ, Continuous (g x) ∧ Antitone (g x) ∧ ∀ r, |g x r| ≤ M) :
    ∃ (E : Set X) (gtilde : X → ℝ → ℝ),
      MeasurableSet E ∧ μ Eᶜ = 0 ∧
      (∀ x ∈ E, ∀ r, gtilde x r = g x r ∧ |gtilde x r| ≤ M) ∧
      (∀ x, Continuous (gtilde x) ∧ Antitone (gtilde x) ∧
        ∀ r, |gtilde x r| ≤ max M 0) ∧
      (∀ x ∉ E, ∀ r, gtilde x r = 0) ∧
      Measurable (fun xr : X × ℝ => gtilde xr.1 xr.2) ∧
      (∀ r, Measurable (fun x => gtilde x r)) ∧
      Measurable (fun xs : X × ℝ => ∫ r in (0 : ℝ)..xs.2, gtilde xs.1 r) ∧
      (∀ x ∈ E, ∀ s, (∫ r in (0 : ℝ)..s, gtilde x r) =
        ∫ r in (0 : ℝ)..s, g x r) ∧
      (∀ w : X → ℝ,
        (fun x => gtilde x (w x)) =ᵐ[μ] (fun x => g x (w x)) ∧
        (fun x => ∫ r in (0 : ℝ)..w x, gtilde x r) =ᵐ[μ]
          (fun x => ∫ r in (0 : ℝ)..w x, g x r)) ∧
      (∀ x s r, |(∫ a in (0 : ℝ)..s, gtilde x a) -
          (∫ a in (0 : ℝ)..r, gtilde x a)| ≤ max M 0 * |s-r|) ∧
      (∀ x s, |∫ a in (0 : ℝ)..s, gtilde x a| ≤ max M 0 * |s|) ∧
      (∀ x, ConcaveOn ℝ univ (fun s => ∫ r in (0 : ℝ)..s, gtilde x r)) := by
  classical
  obtain ⟨E, gtilde, hEmeas, hEfull, hrepair, hregular, hzero, hsections, hjoint⟩ :=
    PParabolic.Equation.Reaction.exists_measurable_antitone_repair μ g M hm hc
  obtain ⟨hprimitiveMeas, hprimitiveEq, hgraphs, hLipschitz, hprimitiveBound,
      hconcave⟩ :=
    PParabolic.Equation.Internal.measurable_scalarPrimitive_and_ae_eq_of_repair μ g gtilde M E hEfull hrepair hregular hjoint
  exact ⟨E, gtilde, hEmeas, hEfull, hrepair, hregular, hzero, hjoint, hsections,
    hprimitiveMeas, hprimitiveEq, hgraphs, hLipschitz, hprimitiveBound, hconcave⟩

end PParabolic.Internal.TierA
