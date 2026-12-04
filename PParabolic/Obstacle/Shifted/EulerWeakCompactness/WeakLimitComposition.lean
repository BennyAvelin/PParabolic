/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.StepOneGrouped
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.Joint
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.JointObstacleBarrier
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.WeakStarConversion
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.UniformPenaltyEstimates
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentTypesProjection
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentCanonicalMaps
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentSourceEnergy
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ObstacleLevelTestingData
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ApproximationPathStatement
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.JointLimitFacts
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentJointResults
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentConclusion
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentExtraction
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! Composition of the source-data limit statements for selected solutions. -/

@[expose] public section
noncomputable section

namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped ENNReal Topology

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XModule PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarNormedAddCommGroup
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarNormedSpace PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarModule

/- Elimination lemma for the five-fold existential in the main theorem. -/
private theorem c11ParentI_exists5_elim {A B C D E : Type*}
    {P : A → B → C → D → E → Prop} {S : Prop}
    (h : ∃ a b c d e, P a b c d e)
    (f : ∀ a b c d e, P a b c d e → S) : S := by
  rcases h with ⟨a, b, c, d, e, hp⟩
  exact f a b c d e hp

private theorem c11Parent_at_fixed_limits
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hC10 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C10Full d)
    (epsilon : ℕ → ℝ) (hepsilon : ∀ k, 0 < epsilon k)
    (hepsilon_zero : Tendsto epsilon atTop (𝓝 0))
    (u : ℕ → d.X) (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H)
    (xi : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (R : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hR : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualLpFacts d R)
    (hXi : ∀ k, (xi k : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d (u k) y))
    (hMu : ∀ k, (mu k : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d (u k) y - d.psiExtension y))
    (hC7 : ∀ k, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data d (epsilon k) (u k) (du k) (U k))
    (hC9 : ∀ k, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data d (epsilon k) (u k) (du k) (U k) →
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C9Data d (epsilon k) (u k) (mu k) R) 
    (uLimit : d.X) (duLimit : d.XStar)
    (xiLimit : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (muLimit : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (sigma : ℕ → ℕ)
    (hStep1Body : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDStep1Body d u du xi mu R
      uLimit duLimit xiLimit muLimit sigma) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDConclusion d u du U xi mu := by
  have hStep2 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentD_applyStep2 d hC10 epsilon hepsilon
    hepsilon_zero u du U xi mu R hR hXi hMu hC7 hC9
    uLimit duLimit xiLimit muLimit sigma hStep1Body
  refine Exists.elim hStep2.2 ?_
  intro ULimit hTraceFields
  have hResults := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentE_jointResults d
    epsilon hepsilon hepsilon_zero u du U xi mu uLimit duLimit xiLimit muLimit sigma
    R hR hStep1Body hXi hMu hStep2 ULimit hTraceFields hC7
  have hFacts := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentI_jointFacts d u du xi mu
    uLimit duLimit xiLimit muLimit sigma R hR hStep1Body
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_conclusion_of_fields d u du U xi mu
    uLimit duLimit xiLimit muLimit sigma hStep1Body.1 hFacts hStep2
    ULimit hTraceFields hResults


private theorem c11Parent_from_derived_inputs
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hC10 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C10Full d)
    (epsilon : ℕ → ℝ) (hepsilon : ∀ k, 0 < epsilon k)
    (hepsilon_zero : Tendsto epsilon atTop (𝓝 0))
    (u : ℕ → d.X) (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H)
    (xi : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (R : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hR : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualLpFacts d R)
    (hXi : ∀ k, (xi k : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d (u k) y))
    (hMu : ∀ k, (mu k : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d (u k) y - d.psiExtension y))
    (hC7 : ∀ k, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data d (epsilon k) (u k) (du k) (U k))
    (hC9 : ∀ k, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data d (epsilon k) (u k) (du k) (U k) →
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C9Data d (epsilon k) (u k) (mu k) R) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDConclusion d u du U xi mu := by
  have hExtract := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_extract_source_limits d hC10 epsilon hepsilon hepsilon_zero
    u du U xi mu R hR hXi hMu hC7 hC9
  exact c11ParentI_exists5_elim hExtract
    (fun uLimit duLimit xiLimit muLimit sigma hRaw =>
      c11Parent_at_fixed_limits d hC10 epsilon hepsilon hepsilon_zero
        u du U xi mu R hR hXi hMu hC7 hC9
        uLimit duLimit xiLimit muLimit sigma hRaw)


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℕ → ℝ) (hepsilon : ∀ k, 0 < epsilon k)
    (hepsilon_zero : Tendsto epsilon atTop (𝓝 0))
    (u : ℕ → d.X) (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H)
    (xi : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (R : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hR : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualLpFacts d R)
    (hXi : ∀ k, (xi k : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d (u k) y))
    (hMu : ∀ k, (mu k : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d (u k) y - d.psiExtension y))
    (hC7 : ∀ k, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data d (epsilon k) (u k) (du k) (U k)) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDConclusion d u du U xi mu := by
  have hC10 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C10Full_of_source_data d
  have hC9 : ∀ k, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data d (epsilon k) (u k) (du k) (U k) →
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C9Data d (epsilon k) (u k) (mu k) R := by
    intro k _hk
    exact (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_source_C9_bundle d (epsilon k) (hepsilon k)
      (u k) (du k) (U k) (mu k) R hR (hMu k) (hC7 k)).1
  exact Wiener.Resolutivity.Obstacle.c11Parent_from_derived_inputs d hC10
    epsilon hepsilon hepsilon_zero u du U xi mu R hR hXi hMu hC7 hC9

end Wiener.Resolutivity.Obstacle
end
