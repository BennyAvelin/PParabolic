/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentTypesProjection
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.CommonSubsequence
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentRNMapIdentity
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.UniformEnergyWitness
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.RecoverCappedEvolution
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.TransportObstacleTestBounds
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped ENNReal Topology
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XModule PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarNormedAddCommGroup
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarNormedSpace PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarModule

private theorem c11Parent_map_exists5 {A B C D E : Type*}
    {P Q : A → B → C → D → E → Prop}
    (h : ∃ a b c d e, P a b c d e)
    (f : ∀ a b c d e, P a b c d e → Q a b c d e) :
    ∃ a b c d e, Q a b c d e := by
  rcases h with ⟨a, b, c, d, e, hp⟩
  exact ⟨a, b, c, d, e, f a b c d e hp⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_extract_source_limits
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
    ∃ uLimit : d.X, ∃ duLimit : d.XStar,
    ∃ xiLimit : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
    ∃ muLimit : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d), ∃ sigma : ℕ → ℕ,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDStep1Body d u du xi mu R uLimit duLimit xiLimit muLimit sigma := by
  have hMaps := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_RN_map_agreement d
  have hRaw := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_c11_step1_common_subsequence d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_C10_RN d hC10)
    epsilon hepsilon hepsilon_zero u du U xi mu R hR
    (by
      intro k
      filter_upwards [hXi k, hMaps.2 (u k)] with y hx hg
      exact hx.trans (congrArg (fun a : PParabolic.HilbertVec n =>
        PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y a) hg))
    (by
      intro k
      filter_upwards [hMu k, hMaps.1 (u k)] with y hm hp
      exact hm.trans (congrArg (fun a : ℝ =>
        -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k) (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (a - d.psiExtension y)) hp))
    (by intro k; exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_C7_to_RN d (epsilon k) (u k) (du k) (U k) (hC7 k))
    (by
      intro k _
      exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_C9_to_RN d (epsilon k) (u k) (mu k) R (hC9 k (hC7 k)))
  exact Wiener.Resolutivity.Obstacle.c11Parent_map_exists5 hRaw (by
    intro uLimit duLimit xiLimit muLimit sigma hBody
    unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDStep1Body
    exact hBody)

end Wiener.Resolutivity.Obstacle
end
