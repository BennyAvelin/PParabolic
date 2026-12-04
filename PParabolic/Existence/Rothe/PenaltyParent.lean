/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Geometry
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.SourceCompose
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.TimeEmbedding
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! The capped-penalty time-dual construction for abstract evolution data. -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

/-- The independent coefficient and measurable obstacle give the source
capped-penalty time-dual map for any source-value representation. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.cappedPenalty_parent {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
    ∀ (F : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD d.T →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d)),
    (∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      F u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD (u t) x) →
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ B : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD d.T → PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier p hD d.T,
        (∀ u, ∃ g : Lp ℝ ∞ (PParabolic.Existence.Rothe.productMeasure d),
          ((g : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Rothe.productMeasure d]
            fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon d.coefficient y
              (F u y - d.psiExtension y)) ∧
          PParabolic.Existence.Internal.sourceA6ResidualPairing p hD d.T g
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD d.T (B u))) ∧
        Continuous B ∧
        (∀ u v, (∫ t, PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD d.T (B u) t (v t)
            ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon d.coefficient y
            (F u y - d.psiExtension y) * F v y ∂PParabolic.Existence.Rothe.productMeasure d) ∧
        (∀ u v, 0 ≤ ∫ t,
          PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD d.T (B u) t ((u - v) t) -
            PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p hD d.T (B v) t ((u - v) t)
              ∂PParabolic.FunctionSpaces.timeMeasure d.T) := by
  intro hD F hF epsilon he
  have hDb : Bornology.IsBounded d.D := PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d
  have hDpos : 0 < volume d.D := PParabolic.Existence.Internal.Existence.Rothe.domain_measure_pos d
  have hh : MemLp d.coefficient ∞ (PParabolic.Existence.Rothe.productMeasure d) := by
    rw [← PParabolic.Existence.Rothe.cylinder_measure_eq d]
    exact d.coefficient_memLp
  have hpsi : AEStronglyMeasurable d.psiExtension (PParabolic.Existence.Rothe.productMeasure d) := by
    rw [← PParabolic.Existence.Rothe.cylinder_measure_eq d]
    exact d.psi_measurable
  have hpositive : ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d, 0 ≤ d.coefficient y :=
    Filter.Eventually.of_forall d.coefficient_nonneg
  exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyA6Source_composition d.dimension_pos p hD hDb hDpos d.T d.T_pos
    F hF epsilon he d.coefficient d.psiExtension hh hpsi hpositive

end Wiener.Existence.Rothe
end
