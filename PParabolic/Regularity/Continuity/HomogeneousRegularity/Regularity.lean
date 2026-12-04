/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.DegenerateIteration
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.Predicate
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.SingularRepresentative
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.SingularCommonModulus
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.SingularCompactness
public import PParabolic.Regularity.Degenerate.ForcedOscillationConstruction
public import PParabolic.Regularity.Degenerate.ExponentialSupersolutionTransport
public import PParabolic.Equation.Weak.Basic.Restriction
public import PParabolic.Regularity.Comparison.DegenerateStartingCylinder
public import PParabolic.Equation.Weak.ParabolicDifferentiation
public import PParabolic.Equation.Weak.Continuous.SliceTransfer
public import PParabolic.FunctionSpaces.TimeDependent.StandardAnalysis
import PParabolic.Regularity.Continuity.General.RegularityAssembly
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

/-! Centered finite homogeneous iteration from the source constructor. -/
public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Weak

theorem _root_.PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_homogeneous_regularity {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val) :
    (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ), PParabolic.IsWeakSolution p U u →
      ∀ M : ℝ, 0 ≤ M → (∀ᵐ z ∂volume.restrict U, |u z| ≤ M) →
      ∃ v : PParabolic.Space n × ℝ → ℝ,
        v =ᵐ[volume.restrict U] u ∧ PParabolic.IsPParabolic p U v) ∧
    (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (E : Set (PParabolic.Space n × ℝ)), IsCompact E → E ⊆ U →
      ∀ M : ℝ, 0 ≤ M → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ u : PParabolic.Space n × ℝ → ℝ, PParabolic.IsWeakSolution p U u →
        (∀ᵐ z ∂volume.restrict U, |u z| ≤ M) →
        ∃ v : PParabolic.Space n × ℝ → ℝ,
          v =ᵐ[volume.restrict U] u ∧ PParabolic.IsPParabolic p U v ∧
          ∀ x ∈ E, ∀ y ∈ E, dist x y < δ → |v x-v y| < ε) ∧
    (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ u : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j, PParabolic.IsWeakSolution p U (u j)) →
      (∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ j, ∀ᵐ z ∂volume.restrict E, |u j z| ≤ M) →
      ∃ (v : ℕ → PParabolic.Space n × ℝ → ℝ) (f : PParabolic.Space n × ℝ → ℝ) (φ : ℕ → ℕ),
        (∀ j, v j =ᵐ[volume.restrict U] u j ∧ PParabolic.IsPParabolic p U (v j)) ∧
        StrictMono φ ∧ PParabolic.IsPParabolic p U f ∧
        ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
          TendstoUniformlyOn (fun j => v (φ j)) f atTop E) ∧
    (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (v : ℕ → PParabolic.Space n × ℝ → ℝ) (f : PParabolic.Space n × ℝ → ℝ),
      (∀ j, PParabolic.IsPParabolic p U (v j)) →
      (∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
        ∃ M : ℝ, ∀ j, ∀ z ∈ E, |v j z| ≤ M) →
      (∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
        TendstoUniformlyOn v f atTop E) → PParabolic.IsPParabolic p U f) := by
  rcases hp with ⟨hpLow, hpHigh⟩ | hp2
  · exact PParabolic.Regularity.Internal.LocalEnergy.Weak.boundedHomogeneousRegularity_of_singular hn p hpLow hpHigh
  · exact PParabolic.Regularity.Internal.LocalEnergy.Weak.boundedHomogeneousRegularity_of_degenerate hn p hp2

end Wiener.LocalEnergy.Weak
