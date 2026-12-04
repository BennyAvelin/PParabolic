/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
Portions adapted from CoarseGraining (https://github.com/scottnarmstrong/CoarseGraining)
by Scott Armstrong, Tuomo Kuusi et al., Apache-2.0; see licenses/CoarseGraining-APACHE-2.0.txt.
-/

module

public import PParabolic.Analysis.ScalarLpReflexivity
public import PParabolic.FunctionSpaces.Lp.FiniteLpCoordinates
import Mathlib.Analysis.Normed.Operator.Bilinear
namespace Wiener
end Wiener
namespace Wiener.FiniteTargetLp
end Wiener.FiniteTargetLp


/-! Canonical bidual evaluation on finite-dimensional-target Lp, in the original
measure, exponent and target norm. The basis and scalar representatives are
chosen only within the existential proof; the statement makes no canonical
choice of basis. -/

public section

open MeasureTheory

namespace Wiener.FiniteTargetLp

/-- Every bidual element of the original finite-target Lp space is evaluation at
an actual Lp element, for any finite measure and every exponent above one. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.FiniteTargetLp.surjective_inclusionInDoubleDual
    {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : Measure α) [IsFiniteMeasure μ] (p : PParabolic.Exponent) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Lp E p.q μ)) := by
  classical
  let b := Module.finBasis ℝ E
  let X := Lp E p.q μ
  let Xs := Lp ℝ p.q μ
  let coordinate := PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinateLp b p μ
  let injection := PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.injectionLp b p μ
  intro B
  have hCoordinate : ∀ i : Fin (Module.finrank ℝ E), ∃ v : Xs,
      NormedSpace.inclusionInDoubleDual ℝ Xs v =
        B.comp ((ContinuousLinearMap.compL ℝ X Xs ℝ).flip (coordinate i)) := by
    intro i
    exact PParabolic.Analysis.Internal.LpDuality.surjective_inclusionInDoubleDual μ p _
  choose c hc using hCoordinate
  refine ⟨∑ i, injection i (c i), ?_⟩
  ext L
  have hReconstruct (L : X →L[ℝ] ℝ) :
      L = ∑ i, (L.comp (injection i)).comp (coordinate i) := by
    ext x
    calc
      L x = L (∑ i, injection i (coordinate i x)) :=
        congrArg L (PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinate_reconstruction b p μ x)
      _ = ∑ i, L (injection i (coordinate i x)) := map_sum L _ _
      _ = (∑ i, (L.comp (injection i)).comp (coordinate i)) x := by
        simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply]
  have hEvaluation : B L = L (∑ i, injection i (c i)) := by
    calc
      B L = B (∑ i, (L.comp (injection i)).comp (coordinate i)) :=
        congrArg B (hReconstruct L)
      _ = ∑ i, B ((L.comp (injection i)).comp (coordinate i)) := map_sum B _ _
      _ = ∑ i, (L.comp (injection i)) (c i) := by
        apply Finset.sum_congr rfl
        intro i _
        have hEval := congrArg
          (fun T : StrongDual ℝ (StrongDual ℝ Xs) => T (L.comp (injection i))) (hc i)
        simpa only [NormedSpace.dual_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply] using hEval.symm
      _ = L (∑ i, injection i (c i)) := by
        rw [map_sum]
        simp only [ContinuousLinearMap.comp_apply]
  exact hEvaluation.symm

/-- The representing Lp element passes every dual test and has the exact norm.
It is unique, including for a zero measure or a zero-dimensional target. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.FiniteTargetLp.exists_unique_dual_tests_norm
    {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : Measure α) [IsFiniteMeasure μ] (p : PParabolic.Exponent)
    (B : StrongDual ℝ (StrongDual ℝ (Lp E p.q μ))) :
    ∃! v : Lp E p.q μ,
      (∀ L : StrongDual ℝ (Lp E p.q μ), L v = B L) ∧ ‖v‖ = ‖B‖ := by
  obtain ⟨v, hv⟩ := PParabolic.FunctionSpaces.Internal.FiniteTargetLp.surjective_inclusionInDoubleDual μ p B
  refine ⟨v, ⟨?_, ?_⟩, ?_⟩
  · intro L
    exact congrArg (fun T : StrongDual ℝ (StrongDual ℝ (Lp E p.q μ)) => T L) hv
  · calc
      ‖v‖ = ‖NormedSpace.inclusionInDoubleDual ℝ (Lp E p.q μ) v‖ :=
        ((NormedSpace.inclusionInDoubleDualLi ℝ (E := Lp E p.q μ)).norm_map v).symm
      _ = ‖B‖ := congrArg norm hv
  · intro w hw
    apply (NormedSpace.inclusionInDoubleDualLi ℝ (E := Lp E p.q μ)).injective
    exact (ContinuousLinearMap.ext hw.1).trans hv.symm

end Wiener.FiniteTargetLp
