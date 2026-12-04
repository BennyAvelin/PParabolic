/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Analysis.Euclidean
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import PParabolic.Existence.Rothe.Legacy.EulerCellOperator
import PParabolic.Analysis.BochnerFoundations.WeakCompactness
import PParabolic.FunctionSpaces.Lp.FiniteTargetLpReflexivity
import PParabolic.FunctionSpaces.ParabolicSobolev.Reflexive
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny

public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.Coercivity
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.TailBundle
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.EpsilonTail
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.Helpers
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

namespace Wiener.Resolutivity.Obstacle


/-- Common weak and weak-star subsequence for the actual penalized family.
The reaction limit stays in the interval from zero to the positive residual. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_c11_step1_common_subsequence
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    let Pmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
        Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
      Classical.choose (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_step1_estimates d)
    let hC10GradientMaps := Classical.choose_spec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_step1_estimates d)
    let Gmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
        Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
      Classical.choose hC10GradientMaps
    let C7Data : ℝ → PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →
        PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T → (ℝ → d.H) → Prop :=
      fun epsilon u du U =>
        ContinuousOn U (Set.Icc 0 d.T) ∧
        U 0 = 0 ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
          U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t) ∧
        (∀ (w : d.V) (φ : ℝ → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo 0 d.T →
          (∫ t, du t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
            -(∫ t, inner ℝ
              (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
              deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
        (∀ v : d.X,
          (∫ t, du t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
            ∫ y, (inner ℝ
              (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y)) (Gmap v y) +
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
                (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
                (Pmap u y - d.psiExtension y) * Pmap v y)
              ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
            ∫ y, d.q y * Pmap v y ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    let C9Data : ℝ → PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →
        Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) →
        Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) → Prop :=
      fun epsilon u mu R =>
        (∀ᵐ y ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
          Pmap u y ≥ d.psiExtension y - epsilon) ∧
        (∀ᵐ y ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
          0 ≤ mu y ∧ mu y ≤ Lp.posPart R y) ∧
        (∀ᵐ y ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
          -epsilon * Lp.posPart R y ≤
            mu y * (Pmap u y - d.psiExtension y) ∧
          mu y * (Pmap u y - d.psiExtension y) ≤ 0)
    let C10Bound : ℝ → PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →
        PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →
        (ℝ → d.H) →
        Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) →
        Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) → Prop :=
      fun C u du U xi mu =>
        (⨆ t : Set.Icc (0 : ℝ) d.T, ‖U t.1‖) +
          ‖u‖ + ‖du‖ + ‖xi‖ + ‖mu‖ ≤ C
    let C10Full : Prop :=
      ∃ C : ℝ, ∀ (epsilon : ℝ), 0 < epsilon → epsilon ≤ 1 →
        ∀ (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
          (du : PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
          (U : ℝ → d.H)
          (xi : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
          (mu : Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
          C7Data epsilon u du U →
          ((xi : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)]
            fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y)) →
          ((mu : PParabolic.Space n × ℝ → ℝ) =ᵐ[(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)]
            fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
              (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
              (Pmap u y - d.psiExtension y)) →
          C10Bound C u du U xi mu
    ∀ (_hC10 : C10Full)
      (epsilon : ℕ → ℝ)
      (_hepsilon_pos : ∀ k, 0 < epsilon k)
      (_hepsilon_zero : Tendsto epsilon atTop (𝓝 0))
      (u : ℕ → PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
      (du : ℕ → PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
      (U : ℕ → ℝ → d.H)
      (xi : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (mu : ℕ → Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (R : Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (_hR : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualLpFacts d R)
      (_hXi : ∀ k,
        (xi k : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)]
          fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap (u k) y))
      (_hMu : ∀ k,
        (mu k : PParabolic.Space n × ℝ → ℝ) =ᵐ[(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)]
          fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
            (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
            (Pmap (u k) y - d.psiExtension y))
      (_hC7 : ∀ k, C7Data (epsilon k) (u k) (du k) (U k))
      (_hC9 : ∀ k, C7Data (epsilon k) (u k) (du k) (U k) →
        C9Data (epsilon k) (u k) (mu k) R),
    ∃ uLimit : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
    ∃ duLimit : PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
    ∃ xiLimit : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
    ∃ muLimit : Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d), ∃ σ : ℕ → ℕ,
      StrictMono σ ∧
      (∀ L : StrongDual ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T),
        Tendsto (fun k => L (u (σ k))) atTop (𝓝 (L uLimit))) ∧
      (∀ L : StrongDual ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T),
        Tendsto (fun k => L (du (σ k))) atTop (𝓝 (L duLimit))) ∧
      (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
        Tendsto (fun k => L (xi (σ k))) atTop (𝓝 (L xiLimit))) ∧
      0 ≤ muLimit ∧ muLimit ≤ Lp.posPart R ∧
      (∀ v : Lp ℝ (1 : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        Tendsto (fun k => ∫ y, mu (σ k) y * v y ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
          atTop (𝓝 (∫ y, muLimit y * v y ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)))) := by
  intro Pmap hC10GradientMaps Gmap C7Data C9Data C10Bound C10Full hC10
  let C : ℝ := Classical.choose hC10
  let hC10all := Classical.choose_spec hC10
  intro epsilon _hepsilon_pos _hepsilon_zero
  let hEpsilonTail := PParabolic.Obstacle.Internal.cData_c11_epsilon_small_tail epsilon _hepsilon_zero
  let N : ℕ := Classical.choose hEpsilonTail
  have hsmall : ∀ k, epsilon (N + k) ≤ 1 := Classical.choose_spec hEpsilonTail
  intro u du U xi mu R _hR _hXi _hMu _hC7 _hC9
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  have hμfinite : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_finite d
  have hBound (k : ℕ) :
      ‖u (N + k)‖ ≤ C ∧ ‖du (N + k)‖ ≤ C ∧
      ‖xi (N + k)‖ ≤ C ∧ ‖mu (N + k)‖ ≤ C := by
    have hsum := hC10all (epsilon (N + k))
      (_hepsilon_pos (N + k)) (hsmall k)
      (u (N + k)) (du (N + k)) (U (N + k))
      (xi (N + k)) (mu (N + k))
      (_hC7 (N + k)) (_hXi (N + k)) (_hMu (N + k))
    have hsup : 0 ≤ (⨆ t : Set.Icc (0 : ℝ) d.T, ‖U (N + k) t.1‖) :=
      Real.iSup_nonneg (fun t => norm_nonneg (U (N + k) t.1))
    have hu : 0 ≤ ‖u (N + k)‖ := norm_nonneg _
    have hdu : 0 ≤ ‖du (N + k)‖ := norm_nonneg _
    have hxi : 0 ≤ ‖xi (N + k)‖ := norm_nonneg _
    have hmu : 0 ≤ ‖mu (N + k)‖ := norm_nonneg _
    constructor
    · linarith [hsum, hsup, hdu, hxi, hmu]
    constructor
    · linarith [hsum, hsup, hu, hxi, hmu]
    constructor
    · linarith [hsum, hsup, hu, hdu, hmu]
    · linarith [hsum, hsup, hu, hdu, hxi]
  have hReactionOrder (k : ℕ) :
      0 ≤ mu k ∧ mu k ≤ Lp.posPart R := by
    have hc9 := _hC9 k (_hC7 k)
    have hPair : ∀ᵐ y ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        0 ≤ mu k y ∧ mu k y ≤ Lp.posPart R y := hc9.2.1
    have hNonneg : ∀ᵐ y ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d), 0 ≤ mu k y :=
      hPair.mono (fun y hy => hy.1)
    have hLe : ∀ᵐ y ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        mu k y ≤ Lp.posPart R y := hPair.mono (fun y hy => hy.2)
    exact ⟨(Lp.coeFn_nonneg (mu k)).mp hNonneg,
      (Lp.coeFn_le (mu k) (Lp.posPart R)).mp hLe⟩
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_c11_bounded_tail_subsequence d u du xi mu
    (Lp.posPart R) hμfinite N C hBound
    (fun k => hReactionOrder (N + k))

end Wiener.Resolutivity.Obstacle
end
