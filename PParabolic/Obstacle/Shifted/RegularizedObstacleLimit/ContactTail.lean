/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.LegacyBridge
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.LegacyContactSupport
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
open MeasureTheory Filter
open scoped ENNReal Topology
attribute [local irreducible] PParabolic.MixedGraph
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAdd PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAddCommMonoid PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXSpace
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyModule PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarAdd PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarSpace
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarModule PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyExplicitStarTopology

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_contact_tail_of_penalty_products {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (uSeq : ℕ → d.X) (u : d.X)
    (muSeq : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ)
    (hProducts : ∃ h₁ : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      (h₁ : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        (fun y => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
      ∃ g : ℕ → Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        (∀ k, (g k : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
          fun y => muSeq k y * (P (uSeq k) y-d.psiExtension y)) ∧
        (∀ k, ‖g k‖ ≤ epsilon k * ‖h₁‖) ∧
        Tendsto (fun k => epsilon k * ‖h₁‖) atTop (𝓝 0) ∧
        Tendsto (fun k => ‖g k‖) atTop (𝓝 0))
    (hWeakMu : ∀ g : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      Tendsto (fun k => ∫ y, muSeq k y*g y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
        atTop (𝓝 (∫ y, mu y*g y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)))
    (hReactionNonneg : ∀ k,
      0 ≤ ∫ y, (muSeq k y-mu y)*(P (uSeq k) y-P u y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (hMuCross : Tendsto
      (fun k => ∫ y, mu y*(P (uSeq k) y-P u y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
      atTop (𝓝 0))
    (hObstacle : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, P u y ≥ d.psiExtension y)
    (hMuBounds : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      0 ≤ mu y ∧ mu y ≤ max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) :
    let muKGap : ℕ → ℝ := fun k =>
      ∫ y, muSeq k y*(P (uSeq k) y-P u y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
    let muKObstacle : ℕ → ℝ := fun k =>
      ∫ y, muSeq k y*(P (uSeq k) y-d.psiExtension y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
    let muKFixed : ℕ → ℝ := fun k =>
      ∫ y, muSeq k y*(P u y-d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
    let muFixedObstacle : ℝ :=
      ∫ y, mu y*(P u y-d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
    (∀ ε, 0 < ε → ∀ᶠ k in atTop, muKGap k > -ε) ∧
      (0 : EReal) ≤ Filter.liminf (fun k => (muKGap k:EReal)) atTop ∧
      (∀ k, muKGap k=muKObstacle k-muKFixed k) ∧
      Tendsto muKObstacle atTop (𝓝 0) ∧
      Tendsto muKFixed atTop (𝓝 muFixedObstacle) ∧
      Tendsto muKGap atTop (𝓝 (-muFixedObstacle)) ∧
      MemLp (fun y => P u y-d.psiExtension y) 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      muFixedObstacle ≤ 0 ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, 0 ≤ mu y) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, 0 ≤ P u y-d.psiExtension y) ∧
      (∫ y, mu y*(P u y-d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)=0 ∧
      (mu : PParabolic.Space n × ℝ → ℝ)*(fun y => P u y-d.psiExtension y) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        (fun _ => 0) := by
  rcases hProducts with ⟨h₁, _hCoeff, g, hProductAE, _hBound, _hUpperLimit, hNormLimit⟩
  have hBounds : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      0 ≤ mu y ∧ mu y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y := hMuBounds
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_legacy_part2_support d P uSeq u muSeq mu g hProductAE hNormLimit
    hWeakMu hReactionNonneg hMuCross hObstacle hBounds
end Wiener.Resolutivity.Obstacle
end
