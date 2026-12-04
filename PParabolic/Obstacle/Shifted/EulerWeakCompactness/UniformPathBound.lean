/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
import PParabolic.Analysis.Exponent
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.SourcePathBound
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace Wiener.Resolutivity.Obstacle

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_uniform_path_bound
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℕ → ℝ) (hepsilon : ∀ k, 0 < epsilon k)
    (hepsilon_zero : Tendsto epsilon atTop (𝓝 0))
    (u : ℕ → PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (du : ℕ → PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (U : ℕ → ℝ → d.H) :
    let Pmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
        Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
      Classical.choose (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_step1_estimates d)
    let hC10GradientMaps := Classical.choose_spec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_step1_estimates d)
    let Gmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
        Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
      Classical.choose hC10GradientMaps
    let C7Data : ℝ → PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →
        PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T → (ℝ → d.H) → Prop :=
      fun eps uk duk Uk =>
        ContinuousOn Uk (Set.Icc 0 d.T) ∧
        Uk 0 = 0 ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
          Uk t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T uk t) ∧
        (∀ (w : d.V) (φ : ℝ → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo 0 d.T →
          (∫ t, duk t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
            -(∫ t, inner ℝ
              (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T uk t)
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
              deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
        (∀ v : d.X,
          (∫ t, duk t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
            ∫ y, (inner ℝ
              (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap uk y)) (Gmap v y) +
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta eps
                (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
                (Pmap uk y - d.psiExtension y) * Pmap v y)
              ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
            ∫ y, d.q y * Pmap v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    ∀ (_hC7 : ∀ k, C7Data (epsilon k) (u k) (du k) (U k)),
      ∃ B : ℝ, ∀ k (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T), ‖U k t.val‖ ≤ B := by
  intro Pmap hC10GradientMaps Gmap C7Data hC7
  let c11SequenceXModule : Module ℝ d.X :=
    @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
  have hProps := Classical.choose_spec hC10GradientMaps
  have hParentBound := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_c10_parent_path_bound d
    Pmap.toLinearMap.toFun Gmap.toLinearMap.toFun hProps.1 hProps.2.1
  let C : ℝ := Classical.choose hParentBound
  have hAll := (Classical.choose_spec hParentBound).2
  have hEventually : ∀ᶠ k in atTop, epsilon k ≤ 1 := by
    have hlt : ∀ᶠ k in atTop, epsilon k < 1 :=
      hepsilon_zero.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
    exact hlt.mono (fun k hk => hk.le)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hEventually
  have hTailPoint (k : ℕ) (hk : N ≤ k)
      (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) : ‖U k t.val‖ ≤ C := by
    have hData := hC7 k
    exact hAll (epsilon k) (hepsilon k) (hN k hk) (u k) (du k) (U k)
      hData.1 hData.2.1 hData.2.2.1 hData.2.2.2.1 hData.2.2.2.2 t
  have hLocalBound (k : ℕ) : ∃ b : ℝ, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
      ‖U k t.val‖ ≤ b := by
    obtain ⟨b, hb⟩ := isCompact_Icc.bddAbove_image
      (f := fun t : ℝ => ‖U k t‖) (hC7 k).1.norm
    refine ⟨b, ?_⟩
    intro t
    exact hb ⟨t.val, t.property, rfl⟩
  let b (k : ℕ) : ℝ := max 0 (Classical.choose (hLocalBound k))
  have hb_nonneg (k : ℕ) : 0 ≤ b k := le_max_left _ _
  have hb_local (k : ℕ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
      ‖U k t.val‖ ≤ b k := by
    exact (Classical.choose_spec (hLocalBound k) t).trans (le_max_right _ _)
  let B : ℝ := max 0 C + ∑ k ∈ Finset.range N, b k
  refine ⟨B, ?_⟩
  intro k t
  by_cases hk : N ≤ k
  · have hCbound := hTailPoint k hk t
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range N, b i :=
      Finset.sum_nonneg fun i hi => hb_nonneg i
    dsimp [B]
    exact hCbound.trans (le_trans (le_max_right 0 C) (le_add_of_nonneg_right hsum_nonneg))
  · have hkN : k < N := Nat.lt_of_not_ge hk
    have hsum := Finset.single_le_sum (fun i hi => hb_nonneg i)
      (Finset.mem_range.mpr hkN) (f := b)
    have hlocal := hb_local k t
    dsimp [B]
    exact hlocal.trans (le_trans hsum (le_add_of_nonneg_left (le_max_left 0 C)))

end Wiener.Resolutivity.Obstacle
end
