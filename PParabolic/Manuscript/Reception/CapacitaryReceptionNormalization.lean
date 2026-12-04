/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Capacity.IntrinsicScalingLemma
public section
noncomputable section
open Set MeasureTheory Wiener
open Wiener.Capacity Wiener.Comparison
open scoped ENNReal
namespace Wiener.Sufficiency

theorem reception_intrinsic_normalization_equation_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u)
    (d : PParabolic.CapacityDatum n) (q r b : ℝ) (hq : 0 < q) (hr : 0 < r) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
    let V := T ⁻¹' U
    let v := fun z => q⁻¹ * u (T z)
    ∃ μu : Measure U,
      IsLocallyFiniteMeasure μu ∧ Measure.Regular μu ∧
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ) (volume.restrict U) ∧
          (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) =
            ∫ y : U, φ.val y.val ∂μu) ∧
        (∀ ν : Measure U,
          (IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
            ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
              PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u H ∧
              (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
                Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ)
                  (volume.restrict U) ∧
                (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ y) =
                  ∫ y : U, φ.val y.val ∂ν)) → ν = μu) ∧
        PParabolic.IsWeakSupersolution p V v ∧
        (PParabolic.IsWeakSolution p U u →
          PParabolic.IsWeakSolution p V v) ∧
        ∃ μv : Measure V,
          IsLocallyFiniteMeasure μv ∧ Measure.Regular μv ∧
          ∃ Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V v Gv ∧
            (∀ φ : PParabolic.Analysis.smoothTestSubmodule V,
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv φ)
                (volume.restrict V) ∧
              (∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv φ y) =
                ∫ y : V, φ.val y.val ∂μv) ∧
            (∀ ν : Measure V,
              (IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
                ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
                  PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V v H ∧
                  (∀ φ : PParabolic.Analysis.smoothTestSubmodule V,
                    Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ)
                      (volume.restrict V) ∧
                    (∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ y) =
                      ∫ y : V, φ.val y.val ∂ν)) → ν = μv) ∧
            (∀ F : Set (PParabolic.Space n × ℝ), MeasurableSet F → F ⊆ V →
              μv (Subtype.val ⁻¹' F) =
                ENNReal.ofReal ((q * r ^ n)⁻¹) *
                  μu (Subtype.val ⁻¹' (T '' F))) ∧
            (∀ φ : PParabolic.Analysis.smoothTestSubmodule V,
              (∫ y in U,
                -u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
                  (PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0 : PParabolic.Space n) b r s φ) y) =
                q * r ^ n *
                  (∫ y in V,
                    -(q⁻¹ * u (T y)) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y) ∧
              (∫ y in U,
                inner ℝ (PParabolic.Equation.pFlux p (G y))
                  (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
                    (PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0 : PParabolic.Space n) b r s φ) y)) =
                q ^ (p.val - 1) * r ^ ((n : ℝ) - p.val) * s *
                  (∫ y in V,
                    inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient
                      (0 : PParabolic.Space n) b r s q G y))
                      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) ∧
              (∫ y in U,
                inner ℝ (PParabolic.Equation.pFlux p (G y))
                  (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
                    (PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0 : PParabolic.Space n) b r s φ) y)) =
                q * r ^ n *
                  (∫ y in V,
                    inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient
                      (0 : PParabolic.Space n) b r s q G y))
                      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y))) ∧
        ∃ d' : PParabolic.CapacityDatum n,
          d'.radius = d.radius / r ∧
          d'.bottom = (d.bottom - b) / s ∧
          d'.top = (d.top - b) / s ∧
          d'.height = d.height / q ∧
          d'.compactSet = T ⁻¹' d.compactSet ∧
          T ⁻¹' PParabolic.Capacity.cylinder d = PParabolic.Capacity.cylinder d' ∧
          T ⁻¹' PParabolic.Capacity.continuation d = PParabolic.Capacity.continuation d' ∧
          (∀ z ∈ PParabolic.Capacity.continuation d',
            PParabolic.balayage p d'.radius d'.bottom
              (PParabolic.Capacity.obstacle d') z =
              ((q⁻¹ : ℝ) : EReal) *
                PParabolic.balayage p d.radius d.bottom
                  (PParabolic.Capacity.obstacle d) (T z)) := by
  exact PParabolic.Capacity.Internal.Legacy.Capacity.intrinsic_scaling_lemma_source hn p hp U hU u hu d q r b hq hr

theorem reception_intrinsic_normalization_capacity_source {n : ℕ}
    (_hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (_hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n)
    (q r b : ℝ) (_hq : 0 < q) (_hr : 0 < r) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
    ∃ d' : PParabolic.CapacityDatum n,
      d'.radius = d.radius / r ∧ d'.bottom = (d.bottom - b) / s ∧
      d'.top = (d.top - b) / s ∧ d'.height = d.height / q ∧
      d'.compactSet = T ⁻¹' d.compactSet ∧
      T ⁻¹' PParabolic.Capacity.cylinder d = PParabolic.Capacity.cylinder d' ∧
      T ⁻¹' PParabolic.Capacity.continuation d = PParabolic.Capacity.continuation d' ∧
      (∀ z ∈ PParabolic.Capacity.continuation d',
        PParabolic.balayage p d'.radius d'.bottom (PParabolic.Capacity.obstacle d') z =
          ((q⁻¹ : ℝ) : EReal) *
            PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (T z)) ∧
      ∃ (u v : PParabolic.Space n × ℝ → ℝ)
        (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (μu : Measure (PParabolic.Capacity.cylinder d)) (μv : Measure (PParabolic.Capacity.cylinder d')),
        (∀ z ∈ PParabolic.Capacity.continuation d, (u z : EReal) =
          PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z) ∧
        (∀ z ∈ PParabolic.Capacity.continuation d', (v z : EReal) =
          PParabolic.balayage p d'.radius d'.bottom (PParabolic.Capacity.obstacle d') z) ∧
        (∀ z ∈ PParabolic.Capacity.continuation d', v z = q⁻¹ * u (T z)) ∧
        PParabolic.IsWeakSupersolution p (PParabolic.Capacity.cylinder d) u ∧
        PParabolic.IsWeakSupersolution p (PParabolic.Capacity.cylinder d') v ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.cylinder d) u G ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.cylinder d') v H ∧
        IsLocallyFiniteMeasure μu ∧ Measure.Regular μu ∧
        IsLocallyFiniteMeasure μv ∧ Measure.Regular μv ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.cylinder d),
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ)
            (volume.restrict (PParabolic.Capacity.cylinder d)) ∧
          (∫ z in PParabolic.Capacity.cylinder d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) =
            ∫ z : PParabolic.Capacity.cylinder d, φ.val z.val ∂μu) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.cylinder d'),
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ)
            (volume.restrict (PParabolic.Capacity.cylinder d')) ∧
          (∫ z in PParabolic.Capacity.cylinder d', PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ z) =
            ∫ z : PParabolic.Capacity.cylinder d', φ.val z.val ∂μv) ∧
        (∀ ν : Measure (PParabolic.Capacity.cylinder d), IsLocallyFiniteMeasure ν →
          Measure.Regular ν →
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.cylinder d),
            (∫ z in PParabolic.Capacity.cylinder d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) =
              ∫ z : PParabolic.Capacity.cylinder d, φ.val z.val ∂ν) → ν = μu) ∧
        (∀ ν : Measure (PParabolic.Capacity.cylinder d'), IsLocallyFiniteMeasure ν →
          Measure.Regular ν →
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.cylinder d'),
            (∫ z in PParabolic.Capacity.cylinder d', PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ z) =
              ∫ z : PParabolic.Capacity.cylinder d', φ.val z.val ∂ν) → ν = μv) ∧
        (∀ F : Set (PParabolic.Space n × ℝ), MeasurableSet F → F ⊆ PParabolic.Capacity.cylinder d' →
          μv (Subtype.val ⁻¹' F) = ENNReal.ofReal ((q * r ^ n)⁻¹) *
            μu (Subtype.val ⁻¹' (T '' F))) ∧
        μv (Subtype.val ⁻¹' d'.compactSet) = ENNReal.ofReal ((q * r ^ n)⁻¹) *
          μu (Subtype.val ⁻¹' d.compactSet) := by
  exact PParabolic.Capacity.Internal.Comparison.intrinsic_capacitary_potential_mass_transport_source
    _hn p _hp d q r b _hq _hr

end Wiener.Sufficiency

