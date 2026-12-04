/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Resolutivity.Data.Final
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Spine
end Wiener.Resolutivity.Spine


public section

namespace Wiener.Resolutivity.Spine

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

/-- Approximation of boundary data by the flat-torus resolvent with bounded source. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Spine.b1_data_boundary_density
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {T r : ℝ} (hT : 0 < T) (hr : 0 < r) (x : PParabolic.Space n)
    (Θ : Set (PParabolic.Space n × ℝ)) (_hΘopen : IsOpen Θ)
    (_hΘne : Θ.Nonempty)
    (hΘbdd : Bornology.IsBounded Θ)
    (hΘQ : closure Θ ⊆
      ({y : PParabolic.Space n | PParabolic.spatialLength (y-x) < r} ×ˢ Ioo (0 : ℝ) T))
    (f : C(frontier Θ, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : PParabolic.Space n × Icc (0 : ℝ) T → ℝ,
      let D₀ : Set (PParabolic.Space n) :=
        {y | PParabolic.spatialLength (y-x) < r}
      let Q : Set (PParabolic.Space n × ℝ) := D₀ ×ˢ Ioo (0 : ℝ) T
      let Fbar : PParabolic.Space n × ℝ → ℝ :=
        PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F
      let a : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
        PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit Fbar
      let b : PParabolic.Space n × ℝ → ℝ :=
        PParabolic.Equation.Internal.Resolutivity.Data.temporalDifferenceQuotientLimit Fbar
      let boundaryTime : frontier Θ → Icc (0 : ℝ) T := fun z =>
        ⟨z.val.2, ⟨(hΘQ (frontier_subset_closure z.property)).2.1.le,
          (hΘQ (frontier_subset_closure z.property)).2.2.le⟩⟩
      let boundaryError : frontier Θ → ℝ := fun z =>
        ‖F (z.val.1, boundaryTime z) - f z‖
      ContinuousOn F (closure D₀ ×ˢ (Set.univ : Set (Icc (0 : ℝ) T))) ∧
      sSup (Set.range boundaryError) < ε ∧
      Measurable a ∧ MemLp Fbar (⊤ : ℝ≥0∞) (volume.restrict Q) ∧
      MemLp a (⊤ : ℝ≥0∞) (volume.restrict Q) ∧
      MemLp a p.q (volume.restrict Q) ∧
      MemLp b (⊤ : ℝ≥0∞) (volume.restrict Q) ∧
      (∀ t : Icc (0 : ℝ) T, ∀ i : Fin n,
        PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn D₀ i (fun y => F (y,t))
          (fun y => a (y,t) i)) ∧
      (∀ φ : PParabolic.Space n × ℝ → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Q →
        -(∫ z in Q, Fbar z * (fderiv ℝ φ z (0,1)) ∂volume) =
          ∫ z in Q, b z * φ z ∂volume) ∧
      ∃ source : PParabolic.Space n × ℝ → ℝ,
        Measurable source ∧
        (∀ φ : PParabolic.Space n × ℝ → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Q →
          ∫ z in Q,
            (-Fbar z * (fderiv ℝ φ z (0,1)) +
              inner ℝ (PParabolic.Equation.pFlux p (a z))
                (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z)) ∂volume =
          ∫ z in Q, source z * φ z ∂volume) ∧
        ∃ C : ℝ, ∀ᵐ z ∂(volume.restrict Q), |source z| ≤ C := by
  exact PParabolic.Equation.Internal.Resolutivity.Data.exists_final_boundary_approximation_with_bounded_source
    hn p hT hr x Θ _hΘopen hΘbdd hΘQ f ε hε

end Wiener.Resolutivity.Spine
