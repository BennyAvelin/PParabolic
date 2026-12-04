/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.LegacyBridge
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.LandedParent
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.CappedEvolutionBody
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

private theorem c14Source_extend_six
    {A B C D E F : Type*} {P Q R : A → B → C → D → E → F → Prop}
    (h : ∃ a b c d e f, P a b c d e f ∧ Q a b c d e f)
    (next : ∀ a b c d e f, P a b c d e f → Q a b c d e f →
      R a b c d e f) :
    ∃ a b c d e f, P a b c d e f ∧ Q a b c d e f ∧
      R a b c d e f := by
  obtain ⟨a, b, c, d, e, f, hp, hq⟩ := h
  have hr := next a b c d e f hp hq
  exact ⟨a, b, c, d, e, f, hp, hq, hr⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_source_C11_contact_family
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
      (xi₀ : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (rho₀ : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (sigma : ℕ → ℕ),
      StrictMono sigma ∧
      ((∀ L : StrongDual ℝ d.X, Tendsto (fun k => L (u (sigma k))) atTop (𝓝 (L u₀))) ∧
      (∀ L : StrongDual ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)),
        Tendsto (fun k => L (du (sigma k))) atTop (𝓝 (L du₀))) ∧
      (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
        Tendsto (fun k => L (xi (sigma k))) atTop (𝓝 (L xi₀))) ∧
      (∀ z : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        Tendsto (fun k => ∫ y, mu (sigma k) y * z y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) atTop
          (𝓝 (∫ y, rho₀ y * z y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) d.T, ∀ L : StrongDual ℝ d.H,
        Tendsto (fun k => L (U (sigma k) t)) atTop (𝓝 (L (U₀ t)))) ∧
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
        ∫ y, (d.q y + rho₀ y) * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) ∧
      (    ContinuousOn U₀ (Set.Icc 0 d.T) ∧ U₀ 0 = 0 ∧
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
      =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] (fun _ => 0)) := by
  have hSource := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Legacy_source_result d epsilon hepsilon hepsilon_zero u du U xi mu hXi hMu hC7
  have hData := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Legacy_limit_data d u du U xi mu hSource
  obtain ⟨hP, hG, hLimits⟩ := hData
  refine Wiener.Resolutivity.Obstacle.c14Source_extend_six hLimits ?_
  intro u₀ du₀ U₀ xi₀ rho₀ sigma hSigma hC11
  have hC7' := fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_C7_source_body d
    (epsilon (sigma k)) (u (sigma k)) (du (sigma k)) (U (sigma k)) (hC7 (sigma k))
  have hParent := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_source_bounded_contact_reaction d
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d) hP hG
    (fun k => epsilon (sigma k)) (fun k => hepsilon (sigma k))
    (hepsilon_zero.comp hSigma.tendsto_atTop)
    (fun k => u (sigma k)) (fun k => du (sigma k)) (fun k => U (sigma k))
    (fun k => xi (sigma k)) (fun k => mu (sigma k)) u₀ du₀ U₀ xi₀ rho₀
    (fun k => hXi (sigma k)) (fun k => hMu (sigma k)) hC7' hC11
  exact hParent
end Wiener.Resolutivity.Obstacle
end
