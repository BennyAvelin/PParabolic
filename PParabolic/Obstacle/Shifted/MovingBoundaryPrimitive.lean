/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.PositivePartEnergy
public import PParabolic.FunctionSpaces.Sobolev.Energy.Space
public import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.CanonicalDual
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.FunctionSpaces.TimeDependent.TimeDifferenceQuotients
public import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.Banach
public import PParabolic.FunctionSpaces.TimeDependent.PositivePartTimeChain
public import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
public import PParabolic.Obstacle.Shifted.MovingTruncationSpatial
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import PParabolic.FunctionSpaces.GelfandTriple.Source.LionsMagenesEnergyPath
import PParabolic.FunctionSpaces.GelfandTriple.Source.PositivePartEnergyChainRule
import PParabolic.Obstacle.Shifted.SourceGraphLattice
import PParabolic.FunctionSpaces.TimeDependent.TimeBoundaryIdentity
import PParabolic.FunctionSpaces.TimeDependent.BochnerPrimitive
import PParabolic.Equation.Evolution.PositiveDifferenceTestDensity
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

import PParabolic.Obstacle.Shifted.MovingTruncationScalarIncrements
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
public import PParabolic.Equation.Evolution.Equation
import PParabolic.Existence.Rothe.Variational.AffineDerivativeCompactness
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! The source moving-boundary positive-part energy chain. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology ContDiff
namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106gGraphNormedSpace1 {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106gCLMNormedSpace1 (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := E) (F := F) (𝕜' := ℝ)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106gCLMModule1 (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Module ℝ (E →L[ℝ] F) := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106gCLMNormedSpace1 E F |>.toModule

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_sourceA3_time_data
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {T : ℝ} (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (hweakW : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 T →
      (∫ t, G.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure T) =
        -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure T)) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
        (u : ℝ → PParabolic.MixedGraph p hD) t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ∧
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
        (G : ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD)) t.val)
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ∧
    ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        (G : ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD)) t.val v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
            ((u : ℝ → PParabolic.MixedGraph p hD) t.val))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  let huSource : MemLp (fun t : ℝ => (u : ℝ → PParabolic.MixedGraph p hD) t)
      p.q (PParabolic.FunctionSpaces.timeMeasure T) := Lp.memLp u
  let huTime : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
      (u : ℝ → PParabolic.MixedGraph p hD) t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_memLp_sourceTime_restrict huSource
  let hGSource : MemLp (G : ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure T) := Lp.memLp G
  let hGTime : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
      (G : ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD)) t.val)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_memLp_sourceTime_restrict hGSource
  refine ⟨huTime, hGTime, ?_⟩
  intro v φ hφ hcφ hs
  have hsource := hweakW v φ hφ hcφ hs
  calc
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, G.1 t.val v * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        ∫ x, G.1 x v * φ x ∂PParabolic.FunctionSpaces.timeMeasure T :=
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_integral_sourceTime_eq_time (fun x => G.1 x v * φ x)).symm
    _ = -(∫ x, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 x))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ x ∂PParabolic.FunctionSpaces.timeMeasure T) := hsource
    _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
          exact congrArg Neg.neg (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_integral_sourceTime_eq_time
            (fun x => inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 x))
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ x))

/-- The complete positive-test part of the moving-truncation argument: one fixed
source path and flux, the integrated squeeze, strong local limits and all three
tested integral limits over the full positive-parameter neighbourhood. -/
private def sourceTestSupportEndpointDistance {T : ℝ} (φ : ℝ → ℝ) : ℝ≥0∞ :=
  ⨅ x : tsupport φ, Metric.infEDist (x : ℝ) ({0, T} : Set ℝ)

private theorem rn106_margin_of_testSupportEndpointDistance {T : ℝ}
    {φ : ℝ → ℝ} (hT : 0 < T) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioo 0 T)
    {h : ℝ} (hh : 0 < h)
    (hd : ENNReal.ofReal h < sourceTestSupportEndpointDistance (T := T) φ) :
    ∃ δ : ℝ, 0 < δ ∧ h < δ ∧ tsupport φ ⊆ Ioo δ (T-δ) := by
  by_cases hne : (tsupport φ).Nonempty
  · obtain ⟨δ₀, hδ₀, hsδ₀⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_exists_test_margin_basic
      (T := T) (φ := φ) hc hs hT
    have hδ₀d : ENNReal.ofReal δ₀ ≤ sourceTestSupportEndpointDistance (T := T) φ := by
      apply le_iInf
      intro x
      have hx := hsδ₀ x.2
      have hx0 : δ₀ ≤ dist (x : ℝ) 0 := by
        have hxpos : 0 < (x : ℝ) := by linarith [hx.1]
        rw [Real.dist_eq, sub_zero, abs_of_pos hxpos]
        have hδx : δ₀ < (x : ℝ) := by simpa using hx.1
        exact le_of_lt hδx
      have hxT : δ₀ ≤ dist (x : ℝ) T := by
        have hxt : (x : ℝ) < T := by linarith [hx.2]
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxt), neg_sub]
        exact le_of_lt (by linarith [hx.2])
      apply (Metric.le_infEDist (x := (x : ℝ)) (s := ({0, T} : Set ℝ))).2
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal hx0
      · rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal hxT
    have hfinite : sourceTestSupportEndpointDistance (T := T) φ ≠ (∞ : ℝ≥0∞) := by
      obtain ⟨x, hx⟩ := hne
      apply ne_top_of_le_ne_top (Metric.infEDist_ne_top (by simp : ({0, T} : Set ℝ).Nonempty))
      exact iInf_le
        (fun y : tsupport φ => Metric.infEDist (y : ℝ) ({0, T} : Set ℝ))
        ⟨x, hx⟩
    have hhreal : h < (sourceTestSupportEndpointDistance (T := T) φ).toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal hh.le hfinite).mp hd
    let δ : ℝ := (h + (sourceTestSupportEndpointDistance (T := T) φ).toReal) / 2
    have hhδ : h < δ := by dsimp [δ]; linarith
    have hδd : δ < (sourceTestSupportEndpointDistance (T := T) φ).toReal := by
      dsimp [δ]
      linarith
    refine ⟨δ, lt_trans hh hhδ, hhδ, ?_⟩
    intro x hx
    have hdx : sourceTestSupportEndpointDistance (T := T) φ ≤
        Metric.infEDist (x : ℝ) ({0, T} : Set ℝ) := by
      change (⨅ y : tsupport φ, Metric.infEDist (y : ℝ) ({0, T} : Set ℝ)) ≤ _
      exact iInf_le
        (fun y : tsupport φ => Metric.infEDist (y : ℝ) ({0, T} : Set ℝ))
        ⟨x, hx⟩
    have hδx : δ < Metric.infDist (x : ℝ) ({0, T} : Set ℝ) := by
      change δ < (Metric.infEDist (x : ℝ) ({0, T} : Set ℝ)).toReal
      have hpoint : Metric.infEDist (x : ℝ) ({0, T} : Set ℝ) ≠ (∞ : ℝ≥0∞) :=
        Metric.infEDist_ne_top (by simp : ({0, T} : Set ℝ).Nonempty)
      exact lt_of_lt_of_le hδd (ENNReal.toReal_mono hpoint hdx)
    have hdist0 : Metric.infDist (x : ℝ) ({0, T} : Set ℝ) ≤ dist (x : ℝ) 0 :=
      Metric.infDist_le_dist_of_mem (by simp : (0 : ℝ) ∈ ({0, T} : Set ℝ))
    have hdistT : Metric.infDist (x : ℝ) ({0, T} : Set ℝ) ≤ dist (x : ℝ) T :=
      Metric.infDist_le_dist_of_mem (by simp : T ∈ ({0, T} : Set ℝ))
    have hxI := hs hx
    have hδx0 : δ < (x : ℝ) := by
      have h := lt_of_lt_of_le hδx hdist0
      simpa only [Real.dist_eq, sub_zero, abs_of_pos hxI.1] using h
    have hδxT : δ < T - (x : ℝ) := by
      have h := lt_of_lt_of_le hδx hdistT
      simpa only [Real.dist_eq, abs_of_neg (sub_neg.mpr hxI.2), neg_sub] using h
    constructor
    · exact hδx0
    · linarith
  · refine ⟨h + 1, by linarith, by linarith, ?_⟩
    intro x hx
    exact (hne ⟨x, hx⟩).elim

private theorem rn106_memLp_zeroExtend {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {T : ℝ} {q : ℝ≥0∞}
    {g : PParabolic.FunctionSpaces.Evolution.Time 0 T → X}
    (hg : MemLp g q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    MemLp (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g) q volume := by
  have hcoe (t : PParabolic.FunctionSpaces.Evolution.Time 0 T) :
      PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g t.val = g t := by
    simp only [PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend, dif_pos t.property]
  have hrest : MemLp (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g) q
      (volume.restrict (Ioo 0 T)) := by
    rw [← map_comap_subtype_coe measurableSet_Ioo,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff]
    simpa only [Function.comp_def, hcoe, PParabolic.FunctionSpaces.Evolution.timeMeasure] using hg
  have hzero : (Ioo 0 T).indicator (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g) =
      PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g := by
    funext t
    by_cases ht : t ∈ Ioo 0 T
    · exact indicator_of_mem ht _
    · rw [indicator_of_notMem ht, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend,
        dif_neg ht]
  rw [← hzero]
  exact (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hrest

private theorem rn106_local_compact_translation_limits
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {T : ℝ} {p : PParabolic.Exponent} {f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ V}
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    {z : PParabolic.FunctionSpaces.Evolution.Time 0 T → V}
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    ∀ a b : ℝ, 0 < a → a ≤ b → b < T →
      Tendsto (fun h : ℝ => eLpNorm
        (fun t : ℝ => PParabolic.Analysis.Internal.movingTimeAverage h
          (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f) t -
            PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f t)
        p.dual.q (volume.restrict (Icc a b)))
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
      Tendsto (fun h : ℝ => eLpNorm
        (fun t : ℝ => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend z (t+h) -
          PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend z t)
        p.q (volume.restrict (Icc a b)))
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  have hf0 := rn106_memLp_zeroExtend hf
  have hz0 := rn106_memLp_zeroExtend hz
  have hid : Tendsto (fun h : ℝ => h) (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  let hstep : ℝ → ℝ := fun h => if hh : 0 < h then h else 1
  have hstepPos (h : ℝ) : 0 < hstep h := by
    by_cases hh : 0 < h
    · simp [hstep, hh]
    · simp [hstep, hh]
  have hstepEq : hstep =ᶠ[nhdsWithin 0 (Ioi 0)] fun h => h := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    change 0 < h at hh
    simp [hstep, hh]
  have hstepTendsto : Tendsto hstep (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
    hid.congr' hstepEq.symm
  have havgStep := PParabolic.Analysis.Internal.tendsto_eLpNorm_movingTimeAverage_sub
    p.dual hf0 hstepPos hstepTendsto
  have havgEq : (fun h : ℝ => eLpNorm
      (fun t : ℝ => PParabolic.Analysis.Internal.movingTimeAverage (hstep h)
        (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f) t -
          PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f t)
      p.dual.q volume) =ᶠ[nhdsWithin 0 (Ioi 0)]
      (fun h => eLpNorm (fun t : ℝ => PParabolic.Analysis.Internal.movingTimeAverage h
        (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f) t -
          PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f t)
        p.dual.q volume) := by
    filter_upwards [hstepEq] with h hh
    simp [hh]
  have havg := havgStep.congr' havgEq
  have hneg : Tendsto (fun h : ℝ => -h) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    simpa only [Pi.neg_apply, neg_zero] using hid.neg
  have hshift := (PParabolic.Analysis.Internal.tendsto_eLpNorm_translate_sub p hz0).comp hneg
  intro a b ha hab hb
  constructor
  · apply ENNReal.tendsto_nhds_zero.2
    intro ε hε
    let η : ℝ≥0∞ := min ε 1
    have hη : 0 < η := lt_min hε (by norm_num)
    have hηtop : η ≠ (∞ : ℝ≥0∞) := ne_of_lt
      (lt_of_le_of_lt (min_le_right ε 1) (by norm_num))
    have hηhalf : 0 < η / 2 := ENNReal.half_pos (ne_of_gt hη)
    have hηε : η / 2 < ε :=
      (ENNReal.half_lt_self (ne_of_gt hη) hηtop).trans_le (min_le_left ε 1)
    have he := ENNReal.tendsto_nhds_zero.1 havg (η / 2) hηhalf
    filter_upwards [he] with h hh
    have hsmall : eLpNorm (fun t : ℝ => PParabolic.Analysis.Internal.movingTimeAverage h
          (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f) t -
            PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f t)
          p.dual.q (volume.restrict (Icc a b)) < ε := by
      calc
        eLpNorm (fun t : ℝ => PParabolic.Analysis.Internal.movingTimeAverage h
            (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f) t -
              PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f t)
            p.dual.q (volume.restrict (Icc a b)) ≤
          eLpNorm (fun t : ℝ => PParabolic.Analysis.Internal.movingTimeAverage h
            (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f) t -
              PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f t) p.dual.q volume :=
                eLpNorm_restrict_le _ _ _ _
        _ ≤ η / 2 := hh
        _ < ε := hηε
    exact hsmall.le
  · apply ENNReal.tendsto_nhds_zero.2
    intro ε hε
    let η : ℝ≥0∞ := min ε 1
    have hη : 0 < η := lt_min hε (by norm_num)
    have hηtop : η ≠ (∞ : ℝ≥0∞) := ne_of_lt
      (lt_of_le_of_lt (min_le_right ε 1) (by norm_num))
    have hηhalf : 0 < η / 2 := ENNReal.half_pos (ne_of_gt hη)
    have hηε : η / 2 < ε :=
      (ENNReal.half_lt_self (ne_of_gt hη) hηtop).trans_le (min_le_left ε 1)
    have he := ENNReal.tendsto_nhds_zero.1 hshift (η / 2) hηhalf
    filter_upwards [he] with h hh
    have hh' : eLpNorm (fun t : ℝ => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend z (t+h) -
          PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend z t) p.q volume ≤ η / 2 := by
      simpa [Function.comp_apply, sub_neg_eq_add] using hh
    have hsmall : eLpNorm (fun t : ℝ => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend z (t+h) -
          PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend z t)
          p.q (volume.restrict (Icc a b)) < ε := by
      calc
        eLpNorm (fun t : ℝ => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend z (t+h) -
            PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend z t)
            p.q (volume.restrict (Icc a b)) ≤
          eLpNorm (fun t : ℝ => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend z (t+h) -
            PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend z t) p.q volume :=
                eLpNorm_restrict_le _ _ _ _
        _ ≤ η / 2 := hh'
        _ < ε := hηε
    exact hsmall.le

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_source_moving_local_limits_part
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {hD : IsOpen D}
    {T : ℝ} (hn : 1 ≤ n) (hT : 0 < T)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (C : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ))
    (hCnonneg : ∀ t, 0 ≤ C t)
    {f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hz : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
        PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u t.val)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    (∀ a b : ℝ, 0 < a → a ≤ b → b < T →
      Tendsto (fun h : ℝ => eLpNorm
        (fun t : ℝ => PParabolic.Analysis.Internal.movingTimeAverage h
          (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f) t -
            PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f t)
        p.dual.q (volume.restrict (Icc a b)))
        (nhdsWithin 0 (Ioi 0)) (𝓝 0)) ∧
    (∀ a b : ℝ, 0 < a → a ≤ b → b < T →
      Tendsto (fun h : ℝ => eLpNorm
        (fun t : ℝ => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend
            (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
              PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u τ.val)
            (t+h) - PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend
              (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
                PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u τ.val) t)
        p.q (volume.restrict (Icc a b)))
        (nhdsWithin 0 (Ioi 0)) (𝓝 0)) := by
  let zTime : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD := fun t =>
    PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u t.val
  have hlocal := Wiener.Resolutivity.Obstacle.rn106_local_compact_translation_limits hf (z := zTime) hz
  refine ⟨?_, ?_⟩
  · intro a b ha hab hb
    exact (hlocal a b ha hab hb).1
  · intro a b ha hab hb
    exact (hlocal a b ha hab hb).2

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_every_admissible_test_step
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {D : Set (PParabolic.Space n)} {T : ℝ} (hT : 0 < T)
    (j : V →L[ℝ] PParabolic.FunctionSpaces.ValueLp D) (U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    {p : PParabolic.Exponent} {f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ V}
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U t) -
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U s) =
          ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    {w : PParabolic.FunctionSpaces.Evolution.Time 0 T → V}
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      j (w t) = Lp.posPart (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) :
    ∀ (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 T → (∀ x, 0 ≤ φ x) →
      ∀ (h : ℝ) (hh : 0 < h),
        ENNReal.ofReal h <
          (⨅ x : tsupport φ, Metric.infEDist (x : ℝ) ({0, T} : Set ℝ)) →
      ∃ δ : ℝ, ∃ hδ : 0 < δ, ∃ hsmall : h < δ,
        tsupport φ ⊆ Ioo δ (T-δ) ∧
        (∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ),
          (h⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
            (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh
              hsmall t) -
              U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))))
              (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) =
            PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hT hδ hh
              hsmall f t
                (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)) ∧
        (∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ),
          (h⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
            (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh
              hsmall t) -
              U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))))
              (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh
                hsmall w t) =
            PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hT hδ hh
              hsmall f t
                (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh
                  hsmall w t)) ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
          PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hT hδ hh
            hsmall f t
              (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) ≤
          ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
            ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh
                  hsmall t)) 0 -
              PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / h)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ) ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
            ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh
                  hsmall t)) 0 -
              PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / h)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) ≤
          ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
            PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hT hδ hh
              hsmall f t
                (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh
                  hsmall w t)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ) := by
  intro φ hφ hc hs hφnonneg h hh hdist
  obtain ⟨δ, hδ, hhδ, hsδ⟩ := Wiener.Resolutivity.Obstacle.rn106_margin_of_testSupportEndpointDistance
    hT hc hs hh hdist
  have havg := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_pathQuotient_eq_primitive hT j U hf hinc hδ hh hhδ
  have hleft : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ),
      (h⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
        (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hhδ t) -
          U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))))
          (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) =
        PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hT hδ hh hhδ f t
          (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) := by
    filter_upwards with t
    exact congrArg (fun F : StrongDual ℝ V =>
      F (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)) (havg t)
  have hright : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ),
      (h⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
        (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hhδ t) -
          U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))))
          (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hhδ w t) =
        PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hT hδ hh hhδ f t
          (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hhδ w t) := by
    filter_upwards with t
    exact congrArg (fun F : StrongDual ℝ V =>
      F (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hhδ w t)) (havg t)
  have hsand := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_integrated_positive_part_sandwich hT j U
    (f := f) hf hinc (w := w) hw hshared hδ hh hhδ
    hφ.continuous hφnonneg
  exact ⟨δ, hδ, hhδ, hsδ, hleft, hright, hsand⟩

private theorem rn106_source_moving_boundary_primitive
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {hD : IsOpen D}
    {T : ℝ} (j : PParabolic.MixedGraph p hD →L[ℝ] PParabolic.FunctionSpaces.ValueLp D)
    (C : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ)) (one : PParabolic.FunctionSpaces.ValueLp D)
    (U Y : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    (hY : ∀ r, Y r = -C r • one - U r)
    {G : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    {dc : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ} (k : StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hk : k = PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j one)
    (hU : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U t) -
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U s) =
          ∫ τ, G τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    (hC : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      C t - C s = ∫ τ, dc τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T) (hst : s.val ≤ t.val)
    (hGi : Integrable G (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t))
    (hdci : Integrable dc (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)) :
    PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (Y t) -
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (Y s) =
        ∫ τ, -G τ - dc τ • k ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_boundary_shift_increment j C one U Y hY k hk hU hC s t hst hGi hdci


end Wiener.Resolutivity.Obstacle
