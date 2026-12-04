/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.CellData
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.StepEstimates
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement


/-! The time-cell step for a given rough field and bounded forcing on the full source cylinder. -/

public section

open MeasureTheory
open scoped ENNReal

namespace Wiener.Replacement

variable {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
  {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
  {b T M : ℝ} (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val)
  {a : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n}
  (ha : MemLp a p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
  {f : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
  (hf : AEStronglyMeasurable (fun xt : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f xt.1 xt.2)
    (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
  (hbound : ∀ᵐ xt ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |f xt.1 xt.2| ≤ M)

/-- The raw equation has the original space-time shift and the original scalar
forcing averaged on the actual cell. -/
@[expose] def _root_.PParabolic.Existence.Internal.Replacement.SatisfiesGivenCellEuler (q : PParabolic.FunctionSpaces.ValueLp D) (z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) : Prop :=
  ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
    (t.val - s.val)⁻¹ * inner ℝ ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)) - q)
      ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp))) +
      (∫ xt, inner ℝ (PParabolic.Equation.pFlux p (a xt + z.gradientLp xt.1) - PParabolic.Equation.pFlux p (a xt))
        (v.gradientLp xt.1) ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)) =
    -(∫ x, PParabolic.Existence.Internal.Replacement.cellForcing s t f x * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp) x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D)

private theorem givenCell_flux_eq (z v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.Existence.Internal.Replacement.lpShiftedFlux p ((PParabolic.Existence.Internal.Replacement.memLp_normalizedCell p ha s t hst).toLp a)
      (PParabolic.Existence.Internal.Replacement.cellGradient (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) z)
      (PParabolic.Existence.Internal.Replacement.cellGradient (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) v) =
      ∫ xt, inner ℝ (PParabolic.Equation.pFlux p (a xt + z.gradientLp xt.1) - PParabolic.Equation.pFlux p (a xt))
        (v.gradientLp xt.1) ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) := by
  change PParabolic.Existence.Internal.Replacement.cellFlux (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) hn p ho hb
    ((PParabolic.Existence.Internal.Replacement.memLp_normalizedCell p ha s t hst).toLp a) z v = _
  rw [PParabolic.Existence.Internal.Replacement.cellFlux_apply]
  apply integral_congr_ae
  filter_upwards [(PParabolic.Existence.Internal.Replacement.memLp_normalizedCell p ha s t hst).coeFn_toLp] with xt hxt
  rw [hxt]

private theorem givenCell_load_eq (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    inner ℝ (PParabolic.Existence.Internal.Replacement.cellForcingLp hb hf hbound s t hst)
      ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp))) =
      ∫ x, PParabolic.Existence.Internal.Replacement.cellForcing s t f x * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp) x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [PParabolic.Existence.Internal.Replacement.cellForcingLp_ae hb hf hbound s t hst] with x hx
  rw [hx, Real.inner_apply]

private theorem satisfiesGivenCellEuler_iff (q : PParabolic.FunctionSpaces.ValueLp D) (z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.Existence.Internal.Replacement.SatisfiesGivenCellEuler hn p hp ho hb s t hst (a := a) (f := f) q z ↔
      ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        (t.val - s.val)⁻¹ * inner ℝ ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)) - q)
          ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp))) +
          PParabolic.Existence.Internal.Replacement.lpShiftedFlux p ((PParabolic.Existence.Internal.Replacement.memLp_normalizedCell p ha s t hst).toLp a)
            (PParabolic.Existence.Internal.Replacement.cellGradient (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) z)
            (PParabolic.Existence.Internal.Replacement.cellGradient (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) v) =
        -inner ℝ (PParabolic.Existence.Internal.Replacement.cellForcingLp hb hf hbound s t hst)
          ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp))) := by
  simp only [PParabolic.Existence.Internal.Replacement.SatisfiesGivenCellEuler, givenCell_flux_eq hn p ho hb s t hst ha,
    givenCell_load_eq hn p hp ho hb s t hst hf hbound]

/-- Exact raw-data formula for the objective consumed by the minimizer theorem. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.givenCell_functional_eq (q : PParabolic.FunctionSpaces.ValueLp D) (z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) hn p ho hb hp
      (t.val - s.val) q (PParabolic.Existence.Internal.Replacement.cellForcingLp hb hf hbound s t hst)
      ((PParabolic.Existence.Internal.Replacement.memLp_normalizedCell p ha s t hst).toLp a) z =
    ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)) - q‖ ^ 2 / (2 * (t.val - s.val)) +
      (∫ xt, (‖a xt + z.gradientLp xt.1‖ ^ p.val / p.val - ‖a xt‖ ^ p.val / p.val -
        inner ℝ (PParabolic.Equation.pFlux p (a xt)) (z.gradientLp xt.1))
        ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)) +
      (∫ x, PParabolic.Existence.Internal.Replacement.cellForcing s t f x * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp) x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
  change _ + PParabolic.Existence.Internal.Replacement.lpShiftedEnergy p _ _ + inner ℝ (PParabolic.Existence.Internal.Replacement.cellForcingLp hb hf hbound s t hst)
    ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp))) = _
  rw [Wiener.Replacement.givenCell_load_eq hn p hp ho hb s t hst hf hbound z]
  congr 1
  congr 1
  apply integral_congr_ae
  filter_upwards [(PParabolic.Existence.Internal.Replacement.memLp_normalizedCell p ha s t hst).coeFn_toLp,
    PParabolic.Existence.Internal.Replacement.cellGradient_ae (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) z] with xt hxt hz
  rw [hxt, hz]
  rfl

include ha hf hbound in
/-- The original data also produces a minimizer of its literal quadratic,
normalized Bregman and positive scalar-load objective. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.exists_givenCell_minimizer (q : PParabolic.FunctionSpaces.ValueLp D) :
    ∃ z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (∀ w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) hn p ho hb hp
          (t.val - s.val) q (PParabolic.Existence.Internal.Replacement.cellForcingLp hb hf hbound s t hst)
          ((PParabolic.Existence.Internal.Replacement.memLp_normalizedCell p ha s t hst).toLp a) z ≤
        PParabolic.Existence.Internal.Replacement.cellStepFunctional (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) hn p ho hb hp
          (t.val - s.val) q (PParabolic.Existence.Internal.Replacement.cellForcingLp hb hf hbound s t hst)
          ((PParabolic.Existence.Internal.Replacement.memLp_normalizedCell p ha s t hst).toLp a) w) ∧
      PParabolic.Existence.Internal.Replacement.SatisfiesGivenCellEuler hn p hp ho hb s t hst (a := a) (f := f) q z := by
  obtain ⟨z, hz, heq⟩ := PParabolic.Existence.Internal.Replacement.exists_averagedEuler_step p hp
    (PParabolic.Existence.Internal.Replacement.cellGradient (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst))
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb)
      (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)) (sub_pos.mpr hst) q
    (PParabolic.Existence.Internal.Replacement.cellForcingLp hb hf hbound s t hst) ((PParabolic.Existence.Internal.Replacement.memLp_normalizedCell p ha s t hst).toLp a)
  exact ⟨z, hz, (Wiener.Replacement.satisfiesGivenCellEuler_iff hn p hp ho hb s t hst ha hf hbound q z).mpr heq⟩

include ha hf hbound in
/-- Assuming `ha` gives the rough full-cylinder `Lᵖ` shift and `hf` and `hbound` give bounded
measurable forcing data, there is a unique Euler step on the Dirichlet carrier for any `L²`
previous datum; the forcing is nonpositive. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.exists_unique_givenCellEuler (q : PParabolic.FunctionSpaces.ValueLp D) :
    ∃! z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      PParabolic.Existence.Internal.Replacement.SatisfiesGivenCellEuler hn p hp ho hb s t hst (a := a) (f := f) q z := by
  let G := PParabolic.Existence.Internal.Replacement.cellGradient (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst) (hn := hn) (p := p) (ho := ho) (hb := hb)
  let Q := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb)
    (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)
  let A := (PParabolic.Existence.Internal.Replacement.memLp_normalizedCell p ha s t hst).toLp a
  let F := PParabolic.Existence.Internal.Replacement.cellForcingLp hb hf hbound s t hst
  obtain ⟨z, _, hz⟩ := PParabolic.Existence.Internal.Replacement.exists_averagedEuler_step p hp G Q (sub_pos.mpr hst) q F A
  refine ⟨z, (Wiener.Replacement.satisfiesGivenCellEuler_iff hn p hp ho hb s t hst ha hf hbound q z).mpr hz, ?_⟩
  intro w hw
  exact PParabolic.Existence.Internal.Replacement.averagedEuler_step_unique p hp G Q (sub_pos.mpr hst) q F A w z
    ((Wiener.Replacement.satisfiesGivenCellEuler_iff hn p hp ho hb s t hst ha hf hbound q w).mp hw) hz

include ha in
/-- Every actual raw-data solution satisfies the source's shift-independent
one-cell estimate in terms of its genuine V-star forcing load. -/
private theorem exists_givenCellEuler_energy_constant :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : PParabolic.FunctionSpaces.ValueLp D) (z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb),
      PParabolic.Existence.Internal.Replacement.SatisfiesGivenCellEuler hn p hp ho hb s t hst (a := a) (f := f) q z →
      (1 / 2 : ℝ) * ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp))‖ ^ 2 +
        (1 / 2 : ℝ) * ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)) - q‖ ^ 2 +
        ((t.val - s.val) * PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p / 2) * ‖z‖ ^ p.val ≤
      (1 / 2 : ℝ) * ‖q‖ ^ 2 + C * (t.val - s.val) *
        ‖PParabolic.Existence.Internal.Replacement.stepLoad (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb)
          (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)) (PParabolic.Existence.Internal.Replacement.cellForcingLp hb hf hbound s t hst)‖ ^
            p.conjugate := by
  obtain ⟨C, hC, hE⟩ := PParabolic.Existence.Internal.Replacement.exists_averagedEuler_energy_constant
    (V := PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (H := PParabolic.FunctionSpaces.ValueLp D)
    (μ := (PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst)) p
  refine ⟨C, hC, fun q z hz => ?_⟩
  exact hE hp (PParabolic.Existence.Internal.Replacement.cellGradient (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t hst))
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp))
    (t.val - s.val) (sub_pos.mpr hst) q (PParabolic.Existence.Internal.Replacement.cellForcingLp hb hf hbound s t hst)
    ((PParabolic.Existence.Internal.Replacement.memLp_normalizedCell p ha s t hst).toLp a) z
    ((satisfiesGivenCellEuler_iff hn p hp ho hb s t hst ha hf hbound q z).mp hz)

end Wiener.Replacement
