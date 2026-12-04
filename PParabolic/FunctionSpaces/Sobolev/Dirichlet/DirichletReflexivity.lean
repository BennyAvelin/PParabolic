/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Lp.FiniteTargetLpReflexivity
public import PParabolic.Analysis.BidualTransfer
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletGradientRange
public import PParabolic.Analysis.StrongDualReflexivity
namespace Wiener
end Wiener
namespace Wiener.DirichletSpace
end Wiener.DirichletSpace
namespace Wiener.GradientLp
end Wiener.GradientLp


/-! Canonical bidual evaluation on the original Dirichlet space and its dual.
The norm is exactly the Euclidean-gradient Lp norm. Boundedness gives the finite
spatial measure, and source completeness makes the literal gradient range closed.
No L² threshold, compactness assertion, or infinite-target Lp result is used. -/

public section

open MeasureTheory

namespace Wiener

namespace GradientLp

/-- The actual Euclidean-gradient ambient Lp space has surjective canonical
bidual evaluation for every bounded domain and every local exponent above one. -/
theorem _root_.PParabolic.FunctionSpaces.GradientLp.Internal.surjective_inclusionInDoubleDual {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hb : Bornology.IsBounded D) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (PParabolic.FunctionSpaces.GradientLp p D)) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  exact PParabolic.FunctionSpaces.Internal.FiniteTargetLp.surjective_inclusionInDoubleDual
    (E := PParabolic.HilbertVec n) (PParabolic.FunctionSpaces.spatialMeasure D) p

end GradientLp

namespace DirichletSpace

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- Canonical bidual evaluation is onto for the original source V with its exact
Euclidean-gradient norm. The closed-range and ambient facts are proved inputs
inside this proof, not additional premises on V. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.surjective_inclusionInDoubleDual :
    Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)) := by
  have hRange := PParabolic.Analysis.Internal.inclusionInDoubleDual_surjective_closedSubmodule
    (PParabolic.FunctionSpaces.DirichletSpace.gradientRangeSubmodule (hn := hn) (p := p) (ho := ho) (hb := hb))
    PParabolic.FunctionSpaces.DirichletSpace.isClosed_gradientRangeSubmodule
    (PParabolic.FunctionSpaces.GradientLp.Internal.surjective_inclusionInDoubleDual p D hb)
  exact PParabolic.Analysis.Internal.inclusionInDoubleDual_surjective_of_continuousLinearEquiv
    (PParabolic.FunctionSpaces.DirichletSpace.gradientRangeLinearIsometryEquiv (hn := hn) (p := p) (ho := ho)
      (hb := hb)).symm.toContinuousLinearEquiv hRange

/-- Every bidual element is represented uniquely by an actual source V element,
with equality on all dual tests and equality of norms. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.exists_unique_dual_tests_norm
    (B : StrongDual ℝ (StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb))) :
    ∃! v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (∀ L : StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb), L v = B L) ∧ ‖v‖ = ‖B‖ := by
  obtain ⟨v, hv⟩ := PParabolic.FunctionSpaces.DirichletSpace.surjective_inclusionInDoubleDual B
  refine ⟨v, ⟨?_, ?_⟩, ?_⟩
  · intro L
    exact congrArg
      (fun T : StrongDual ℝ (StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)) => T L) hv
  · calc
      ‖v‖ = ‖NormedSpace.inclusionInDoubleDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) v‖ :=
        ((NormedSpace.inclusionInDoubleDualLi ℝ
          (E := PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)).norm_map v).symm
      _ = ‖B‖ := congrArg norm hv
  · intro w hw
    apply (NormedSpace.inclusionInDoubleDualLi ℝ
      (E := PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)).injective
    exact (ContinuousLinearMap.ext hw.1).trans hv.symm

/-- The dual of the actual source V also has surjective canonical evaluation,
under exactly the original geometric and exponent premises. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.surjective_inclusionInDoubleDual_strongDual :
    Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb))) :=
  PParabolic.Analysis.Internal.inclusionInDoubleDual_surjective_strongDual PParabolic.FunctionSpaces.DirichletSpace.surjective_inclusionInDoubleDual

/-- Every bidual element of V* is represented by an actual continuous functional
on the original V, uniquely and on all continuous dual tests. -/
private theorem exists_unique_dual_tests_strongDual
    (B : StrongDual ℝ (StrongDual ℝ (StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)))) :
    ∃! f : StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb),
      ∀ L : StrongDual ℝ (StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)), L f = B L := by
  obtain ⟨f, hf⟩ := PParabolic.FunctionSpaces.DirichletSpace.surjective_inclusionInDoubleDual_strongDual B
  refine ⟨f, ?_, ?_⟩
  · intro L
    exact congrArg
      (fun T : StrongDual ℝ (StrongDual ℝ (StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb))) =>
        T L) hf
  · intro g hg
    apply (NormedSpace.inclusionInDoubleDualLi ℝ
      (E := StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb))).injective
    exact (ContinuousLinearMap.ext hg).trans hf.symm

end DirichletSpace
end Wiener
