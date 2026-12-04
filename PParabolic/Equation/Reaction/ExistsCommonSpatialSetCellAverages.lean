-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Evolution.CellReaction
public import PParabolic.Equation.Operator.Reaction.ScalarPrimitive
public import PParabolic.Equation.Reaction.ExistsCommonSpatialSetCellAverages.Proof

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace PParabolic.Equation.Reaction
open PParabolic.FunctionSpaces.Evolution

/-- Source (manuscript, `supp:lem:cell-averages`). -/
theorem exists_common_spatial_set_cell_averages
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {b T : ℝ} (hbt : b < T)
    (g gtilde : X × Time b T → ℝ → ℝ) (M : ℝ) (E : Set (X × Time b T))
    (hE : MeasurableSet E) (hnull : (μ.prod (timeMeasure b T)) Eᶜ = 0)
    (heq : ∀ y ∈ E, ∀ r, gtilde y r = g y r ∧ |g y r| ≤ M)
    (hjoint : Measurable (fun yr : (X × Time b T) × ℝ => gtilde yr.1 yr.2))
    (hscalar : ∀ y, Continuous (gtilde y) ∧ Antitone (gtilde y) ∧
      ∀ r, |gtilde y r| ≤ max M 0) :
    ∃ D0 : Set X, MeasurableSet D0 ∧ μ D0ᶜ = 0 ∧
      (∀ x ∈ D0,
        timeMeasure b T {t | (x,t) ∉ E} = 0 ∧
        (∀ᵐ t ∂timeMeasure b T, ∀ r, gtilde (x,t) r = g (x,t) r)) ∧
      ∀ s t : ClosedTime b T, s.val < t.val →
        let avg := fun x r => (∫ τ, gtilde (x,τ) r ∂timeSliceMeasure s t) /
          (t.val-s.val)
        Measurable (fun xr : X × ℝ => avg xr.1 xr.2) ∧
        (∀ x, Continuous (avg x) ∧ Antitone (avg x) ∧
          ∀ r, |avg x r| ≤ max M 0) ∧
        (∀ x ∈ D0, ∀ r, |avg x r| ≤ M) ∧
        (∀ x q, (∫ r in (0 : ℝ)..q, avg x r) =
          (∫ τ, (∫ r in (0 : ℝ)..q, gtilde (x,τ) r) ∂timeSliceMeasure s t) /
            (t.val-s.val)) ∧
        (∀ x ∈ D0, ∀ q, (∫ r in (0 : ℝ)..q, avg x r) =
          (∫ τ, (∫ r in (0 : ℝ)..q, g (x,τ) r) ∂timeSliceMeasure s t) /
            (t.val-s.val)) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierA.exists_common_spatial_set_cell_averages (hscalar := hscalar) (hjoint := hjoint) (heq := heq) (hnull := hnull) (hE := hE) (hbt := hbt) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic.Equation.Reaction
-- FROZEN_ANCHOR_SUFFIX_END
