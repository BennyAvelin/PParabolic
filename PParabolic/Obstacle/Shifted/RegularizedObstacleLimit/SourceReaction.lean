/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.LegacyBridge
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.LandedFlux
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.LandedTime
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.FluxSign
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.LegacyReaction
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.LegacyDual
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

private theorem c14Source_time_nonnegative (a b c : ℝ)
    (h : a = c+b) (hc : 0 ≤ c) : 0 ≤ a-b := by linarith

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_source_reaction_argument
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (_hPsource : ∀ v : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, P v (x,t) =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (v.val t) x)
    (_hGsource : ∀ v : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, G v (x,t) =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (v.val t) x)
    (epsilon : ℕ → ℝ) (hepsilon : ∀ k, 0 < epsilon k)
    (_hepsilon_zero : Tendsto epsilon atTop (𝓝 0))
    (u : ℕ → d.X) (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H)
    (xi : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (rho : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u₀ : d.X) (du₀ : d.XStar) (U₀ : ℝ → d.H)
    (xi₀ : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (rho₀ : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hXi : ∀ k, (xi k : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u k) y))
    (hRho : ∀ k, (rho k : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (P (u k) y-d.psiExtension y)))
    (hC7 : ∀ k, ContinuousOn (U k) (Set.Icc 0 d.T) ∧ U k 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        U k t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u k) t) ∧
      (∀ (w : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, (du k).val t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u k) t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      (∀ w : d.X,
        (∫ t, (du k).val t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u k) y)) (G w y) +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k) (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
              (P (u k) y-d.psiExtension y) * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hC11 :
      (∀ L : StrongDual ℝ d.X, Tendsto (fun k => L (u k)) atTop (𝓝 (L u₀))) ∧
      (∀ L : StrongDual ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)),
        Tendsto (fun k => L (du k)) atTop (𝓝 (L du₀))) ∧
      (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
        Tendsto (fun k => L (xi k)) atTop (𝓝 (L xi₀))) ∧
      (∀ z : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        Tendsto (fun k => ∫ y, rho k y * z y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) atTop
          (𝓝 (∫ y, rho₀ y * z y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) d.T, ∀ L : StrongDual ℝ d.H,
        Tendsto (fun k => L (U k t)) atTop (𝓝 (L (U₀ t)))) ∧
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
      (∀ w : d.X,
        (∫ t, du₀.val t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          (∫ y, inner ℝ (xi₀ y) (G w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ y, (d.q y + rho₀ y) * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    (let C14Step2Output : Prop := (
        let timeTerm : ℕ → ℝ := fun k =>
            (∫ t, du k t ((u k-u₀).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) -
              ∫ t, du₀ t ((u k-u₀).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T
          let fluxTerm : ℕ → ℝ := fun k =>
            ∫ y, inner ℝ (xi k y-xi₀ y) (G (u k) y-G u₀ y)
              ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
          let reactionTerm : ℕ → ℝ := fun k =>
            ∫ y, (rho k y-rho₀ y) * (P (u k) y-P u₀ y)
              ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
          (∀ k,
            (∫ t, du k t ((u k-u₀).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
              (1/2 : ℝ) * ‖U k d.T -
                U₀ d.T‖^2 +
              ∫ t, du₀ t ((u k-u₀).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) ∧
          (∀ k, 0 ≤ timeTerm k) ∧
          (∀ k, 0 ≤ fluxTerm k) ∧
          (∀ k, timeTerm k + fluxTerm k = reactionTerm k) ∧
          (∀ k, 0 ≤ reactionTerm k) ∧
          (∃ L : StrongDual ℝ d.X,
            ∀ v : d.X,
              L v = ∫ y, rho₀ y * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
          Tendsto
            (fun k => ∫ y, rho₀ y * (P (u k) y-P u₀ y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
            atTop (𝓝 0)
      );
      C14Step2Output) ∧
    (xi₀ =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u₀ y)) ∧
    (∀ v : d.X,
      (∫ t, du₀ t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u₀ y))
          (G v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
      ∫ y, (d.q y + rho₀ y) * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  have hTime := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_landed_time_identity d P G _hPsource _hGsource epsilon hepsilon
    _hepsilon_zero u du U xi rho u₀ du₀ U₀ xi₀ rho₀ hXi hRho hC7 hC11
  have hFluxData := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_source_flux_equation d P G _hPsource _hGsource epsilon hepsilon
    _hepsilon_zero u du U xi rho u₀ du₀ U₀ xi₀ rho₀ hXi hRho hC7 hC11
  rcases hFluxData with ⟨hFlux, hEquation⟩
  rcases hC11 with ⟨hWU, _, _, hWM, _, _, _, _, _, hObs, hBounds, hWeakEq⟩
  have hTimeNonneg : ∀ k, 0 ≤
      (∫ t, du k t ((u k-u₀).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) -
        ∫ t, du₀ t ((u k-u₀).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
    intro k
    exact Wiener.Resolutivity.Obstacle.c14Source_time_nonnegative _ _ _ (hTime k)
      (mul_nonneg (by norm_num) (sq_nonneg _))
  have hFluxNonneg := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_source_flux_nonnegative d (fun k => G (u k)) (G u₀) xi xi₀ hXi hFlux
  have hReaction := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_legacy_reaction_support d P G epsilon (fun k => k) hepsilon
    u du rho U xi u u₀ du du₀ xi xi₀ rho rho₀ hXi hC7 hRho
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => Filter.Eventually.of_forall (fun _ => rfl))
    hWeakEq hTimeNonneg hFluxNonneg
  have hCross := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_legacy_reaction_cross_and_dual d P u u₀ rho₀ (fun L => hWU (show StrongDual ℝ d.X from L))
  refine ⟨?_, hFlux, hEquation⟩
  exact ⟨hTime, hTimeNonneg, hFluxNonneg, hReaction.1, hReaction.2, hCross.1, hCross.2⟩

end Wiener.Resolutivity.Obstacle
end
