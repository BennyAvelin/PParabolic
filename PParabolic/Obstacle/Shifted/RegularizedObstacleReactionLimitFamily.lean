/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.RegularizedObstacleReaction
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.LegacyBridge
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.SourceComposition
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentCanonicalMaps
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter Wiener
open scoped ENNReal Topology
attribute [local irreducible] PParabolic.MixedGraph
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAdd PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAddCommMonoid PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXSpace
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyModule PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarAdd PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarSpace
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarModule PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyExplicitStarTopology

/-- Assuming the source identifications `_hPsource`, `_hGsource` and the regular-solution
conditions `hC14`, the variational inequality holds for every admissible test.
The conclusion also gives the equation on a difference and the finiteness bounds. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C15_step1_source
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (_hPsource : ∀ v : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, P v (x,t) =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (v.val t) x)
    (_hGsource : ∀ v : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, G v (x,t) =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (v.val t) x)
    (u₀ : d.X) (du₀ : d.XStar) (U₀ : ℝ → d.H)
    (rho₀ : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hC14 :
    ContinuousOn U₀ (Set.Icc 0 d.T) ∧ U₀ 0 = 0 ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U₀ t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u₀ t) ∧
    (∀ (w : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, du₀.val t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u₀ t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P u₀ y) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      0 ≤ rho₀ y ∧ rho₀ y ≤ max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
    (∀ v : d.X,
      (∫ t, du₀ t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u₀ y))
          (G v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
      ∫ y, (d.q y + rho₀ y) * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (rho₀ : PParabolic.Space n × ℝ → ℝ) * (fun y => P u₀ y-d.psiExtension y)
      =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] (fun _ => 0)) :
    ((∀ v : d.X, (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P v y) →
      (∫ t, du₀ t ((v - u₀).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u₀ y))
          (G (v - u₀) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d ≥
        ∫ y, d.q y * P (v - u₀) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (∀ w : d.X,
      (∫ t, du₀ t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u₀ y)) (G w y)
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, (d.q y + rho₀ y) * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, 0 ≤ rho₀ y ∧ rho₀ y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      rho₀ y * (P u₀ y - d.psiExtension y) = 0)) ∧
    (∀ v : d.X, (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P v y) →
      (∫ t, du₀ t ((v - u₀).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u₀ y))
          (G (v - u₀) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d ≥
        ∫ y, d.q y * P (v - u₀) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d ∧
      ((∫ t, du₀ t ((v - u₀).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u₀ y))
          (G (v - u₀) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d -
        ∫ y, d.q y * P (v - u₀) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ y, rho₀ y * P (v - u₀) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d ∧
      Integrable (fun t => du₀ t ((v - u₀).1 t)) (PParabolic.FunctionSpaces.timeMeasure d.T) ∧
      Integrable (fun y => inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u₀ y))
        (G (v - u₀) y)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      Integrable (fun y => d.q y * P (v - u₀) y) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      Integrable (fun y => rho₀ y * P (v - u₀) y) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      Integrable (fun y => rho₀ y * (P v y - d.psiExtension y))
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      Integrable (fun y => rho₀ y * (P u₀ y - d.psiExtension y))
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      (∫ y, rho₀ y * P (v - u₀) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        (∫ y, rho₀ y * (P v y - d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) -
        (∫ y, rho₀ y * (P u₀ y - d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      0 ≤ ∫ y, rho₀ y * P (v - u₀) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (∀ v : d.X, (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P v y) →
      0 ≤ (∫ y, rho₀ y * (P v y - d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) -
        (∫ y, rho₀ y * (P u₀ y - d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) := by
  have hBounds : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      0 ≤ rho₀ y ∧ rho₀ y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y := by
    change ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      0 ≤ rho₀ y ∧ rho₀ y ≤ max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0
    exact hC14.2.2.2.2.2.1
  have hResult := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C15_step1 d P G _hPsource _hGsource u₀ du₀ rho₀
    ⟨⟨U₀, hC14.1, hC14.2.1, hC14.2.2.1, hC14.2.2.2.1⟩,
      hC14.2.2.2.2.1, hBounds, hC14.2.2.2.2.2.2.1, hC14.2.2.2.2.2.2.2⟩
  refine ⟨hResult.1, hResult.2, ?_⟩
  intro v hv
  have hDetail := hResult.2 v hv
  exact hDetail.2.2.2.2.2.2.2.2.1 ▸ hDetail.2.2.2.2.2.2.2.2.2


/-- The variational inequality for every pair satisfying the regularized-solution conditions. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C15_source
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (_hPsource : ∀ v : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, P v (x,t) =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (v.val t) x)
    (_hGsource : ∀ v : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, G v (x,t) =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (v.val t) x)
    (u₀ : d.X) (du₀ : d.XStar) (U₀ : ℝ → d.H)
    (rho₀ : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hC14 :
    ContinuousOn U₀ (Set.Icc 0 d.T) ∧ U₀ 0 = 0 ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U₀ t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u₀ t) ∧
    (∀ (w : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, du₀.val t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u₀ t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P u₀ y) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      0 ≤ rho₀ y ∧ rho₀ y ≤ max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
    (∀ v : d.X,
      (∫ t, du₀ t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u₀ y))
          (G v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
      ∫ y, (d.q y + rho₀ y) * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (rho₀ : PParabolic.Space n × ℝ → ℝ) * (fun y => P u₀ y-d.psiExtension y)
      =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] (fun _ => 0)) :
    (∀ v : d.X, (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P v y) →
      (∫ t, du₀ t ((v - u₀).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u₀ y))
          (G (v - u₀) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d ≥
        ∫ y, d.q y * P (v - u₀) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (∀ w : d.X,
      (∫ t, du₀ t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u₀ y)) (G w y)
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, (d.q y + rho₀ y) * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, 0 ≤ rho₀ y ∧ rho₀ y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      rho₀ y * (P u₀ y - d.psiExtension y) = 0) := by
  exact (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C15_step1_source d P G _hPsource _hGsource u₀ du₀ U₀ rho₀ hC14).1

/-- Assuming `hXi` and `hMu` identify the flux and reaction fields and `hC7` supplies
the stated source data for each penalized solution, a strictly increasing
subsequence has a regular-solution limit satisfying the variational inequality,
with value and reaction identified with the corresponding subsequential limits. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C15_source_family
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℕ → ℝ) (hepsilon : ∀ k, 0 < epsilon k)
    (hepsilon_zero : Tendsto epsilon atTop (𝓝 0))
    (u : ℕ → d.X) (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H)
    (xi : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hXi : ∀ k, (xi k : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d (u k) y))
    (hMu : ∀ k, (mu k : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d (u k) y - d.psiExtension y))
    (hC7 : ∀ k, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data d (epsilon k) (u k) (du k) (U k)) :
    let P := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d
    let G := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d
    ∃ (u₀ : d.X) (du₀ : d.XStar) (U₀ : ℝ → d.H)
      (rho₀ : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (sigma : ℕ → ℕ),
    StrictMono sigma ∧
    (∀ L : StrongDual ℝ d.X,
      Tendsto (fun k => L (u (sigma k))) atTop (𝓝 (L u₀))) ∧
    (∀ z : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      Tendsto (fun k => ∫ y, mu (sigma k) y * z y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) atTop
        (𝓝 (∫ y, rho₀ y * z y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) ∧
    (ContinuousOn U₀ (Set.Icc 0 d.T) ∧ U₀ 0 = 0 ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U₀ t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u₀ t) ∧
    (∀ (w : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, du₀.val t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u₀ t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P u₀ y) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      0 ≤ rho₀ y ∧ rho₀ y ≤ max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
    (∀ v : d.X,
      (∫ t, du₀ t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u₀ y))
          (G v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
      ∫ y, (d.q y + rho₀ y) * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (rho₀ : PParabolic.Space n × ℝ → ℝ) * (fun y => P u₀ y-d.psiExtension y)
      =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] (fun _ => 0)) ∧
    (((∀ v : d.X, (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P v y) →
      (∫ t, du₀ t ((v - u₀).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u₀ y))
          (G (v - u₀) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d ≥
        ∫ y, d.q y * P (v - u₀) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (∀ w : d.X,
      (∫ t, du₀ t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u₀ y)) (G w y)
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, (d.q y + rho₀ y) * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, 0 ≤ rho₀ y ∧ rho₀ y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      rho₀ y * (P u₀ y - d.psiExtension y) = 0)) ∧
    (∀ v : d.X, (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P v y) →
      (∫ t, du₀ t ((v - u₀).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u₀ y))
          (G (v - u₀) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d ≥
        ∫ y, d.q y * P (v - u₀) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d ∧
      ((∫ t, du₀ t ((v - u₀).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u₀ y))
          (G (v - u₀) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d -
        ∫ y, d.q y * P (v - u₀) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ y, rho₀ y * P (v - u₀) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d ∧
      Integrable (fun t => du₀ t ((v - u₀).1 t)) (PParabolic.FunctionSpaces.timeMeasure d.T) ∧
      Integrable (fun y => inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u₀ y))
        (G (v - u₀) y)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      Integrable (fun y => d.q y * P (v - u₀) y) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      Integrable (fun y => rho₀ y * P (v - u₀) y) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      Integrable (fun y => rho₀ y * (P v y - d.psiExtension y))
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      Integrable (fun y => rho₀ y * (P u₀ y - d.psiExtension y))
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      (∫ y, rho₀ y * P (v - u₀) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        (∫ y, rho₀ y * (P v y - d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) -
        (∫ y, rho₀ y * (P u₀ y - d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      0 ≤ ∫ y, rho₀ y * P (v - u₀) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (∀ v : d.X, (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P v y) →
      0 ≤ (∫ y, rho₀ y * (P v y - d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) -
        (∫ y, rho₀ y * (P u₀ y - d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) := by
  have hSource := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_source_C11_contact_family d epsilon hepsilon hepsilon_zero
    u du U xi mu hXi hMu hC7
  obtain ⟨u₀, du₀, U₀, xi₀, rho₀, sigma, hSigma, hC11, hC14⟩ := hSource
  exact ⟨u₀, du₀, U₀, rho₀, sigma, hSigma, hC11.1, hC11.2.2.2.1, hC14,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C15_step1_source d
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d)
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_value_sections d) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_gradient_sections d)
      u₀ du₀ U₀ rho₀ hC14⟩

end Wiener.Resolutivity.Obstacle
end
