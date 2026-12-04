/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.UniqueApproximateRepresentatives
public import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolUniqueVI
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolUniqueQ
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolUniqueTime
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolUniqueTimeSum
import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.CutoffValueAndGradientProducts
import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.ProductRestrictions
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.WeakAdapter
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.WeakPathSubtraction
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.GradientRepresentative
import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergyLimit
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter Wiener
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

private theorem rgu1_timeMeasure_map (T : ℝ) :
    Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) = PParabolic.FunctionSpaces.timeMeasure T := by
  change Measure.map (Subtype.val : Set.Ioo (0 : ℝ) T → ℝ)
      (volume.comap (Subtype.val : Set.Ioo (0 : ℝ) T → ℝ)) =
        volume.restrict (Set.Ioo 0 T)
  exact map_comap_subtype_coe measurableSet_Ioo volume

private theorem rgu1_ae_to_time {T : ℝ} {P : ℝ → Prop}
    (h : ∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure T, P r) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T, P t.val := by
  have hmap : ∀ᵐ r ∂Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T), P r := by
    rw [rgu1_timeMeasure_map]
    exact h
  exact MeasureTheory.ae_of_ae_map measurable_subtype_coe.aemeasurable hmap

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_c14_weak_to_c3 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (du : d.XStar)
    (hweak : ∀ (w : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, du t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d u du := by
  intro w φ hφ hc hs
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let _rgu1C3GraphAdd : NormedAddCommGroup d.V :=
    PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
  let _ : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
  let _ : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD
  have hsection : (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T u : ℝ → d.H) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure d.T] fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t) :=
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD).coeFn_compLpL u
  have hright :
      (∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T u t)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD w) * deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD w) * deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
    apply integral_congr_ae
    filter_upwards [hsection] with t ht
    exact congrArg (fun z : d.H =>
      inner ℝ z (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD w) * deriv φ t) ht
  exact (hweak w φ hφ hc hs).trans (congrArg Neg.neg hright)
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_difference_weak
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : Fin 2 → d.X) (du : Fin 2 → d.XStar)
    (U : Fin 2 → ℝ → d.H)
    (hcont : ∀ i, ContinuousOn (U i) (Set.Icc 0 d.T))
    (hrep : ∀ i, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U i t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u i) t)
    (hweak : ∀ i, PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d (u i) (du i))
    (i0 i1 : Fin 2) :
    ∀ (v : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        ((du i0 - du i1).val t.val) v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
       -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            ((u i0-u i1).val t.val))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let _rgu1DifferenceGraphAdd : NormedAddCommGroup d.V :=
    PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
  let _ : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
  let _ : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD
  let H0 : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T :=
    ⟨fun t => U i0 t.val, (hcont i0).domRestrict⟩
  let H1 : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T :=
    ⟨fun t => U i1 t.val, (hcont i1).domRestrict⟩
  have hsection0 : (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T (u i0) : ℝ → d.H) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure d.T] fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((u i0).val t) :=
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD).coeFn_compLpL (u i0)
  have hsection1 : (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T (u i1) : ℝ → d.H) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure d.T] fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((u i1).val t) :=
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD).coeFn_compLpL (u i1)
  have hmix0 : (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((u i0).val t)) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure d.T] fun t => U i0 t := by
    filter_upwards [hsection0, hrep i0] with t hs hr
    exact hs.symm.trans hr.symm
  have hmix1 : (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((u i1).val t)) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure d.T] fun t => U i1 t := by
    filter_upwards [hsection1, hrep i1] with t hs hr
    exact hs.symm.trans hr.symm
  have hrep0 : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((u i0).val t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => U i0 t.val) := by
    have ht := Wiener.Resolutivity.Obstacle.rgu1_ae_to_time hmix0
    filter_upwards [ht] with t ht
    exact ht
  have hrep1 : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((u i1).val t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => U i1 t.val) := by
    have ht := Wiener.Resolutivity.Obstacle.rgu1_ae_to_time hmix1
    filter_upwards [ht] with t ht
    exact ht
  have hw0 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_weak_time_adapter d (u i0) (du i0) (U i0)
    hmix0 (hweak i0)
  have hw1 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_weak_time_adapter d (u i1) (du i1) (U i1)
    hmix1 (hweak i1)
  have hf0 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_time_subtype_memLp (du i0)
  have hf1 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_time_subtype_memLp (du i1)
  have hws := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_weak_path_sub p hD H0 H1
    (fun t => (du i0).val t.val) (fun t => (du i1).val t.val)
    hf0 hf1 hw0 hw1
  intro v φ hφ hc hs
  have hdu : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      (du i0-du i1).val t.val) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      (fun t => (du i0).val t.val - (du i1).val t.val) := by
    have hreal := Lp.coeFn_sub (du i0) (du i1)
    have ht := Wiener.Resolutivity.Obstacle.rgu1_ae_to_time hreal
    filter_upwards [ht] with t ht
    exact ht
  have hleft :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, (du i0 - du i1).val t.val v * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        ((du i0).val t.val - (du i1).val t.val) v * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
    apply integral_congr_ae
    filter_upwards [hdu] with t ht
    exact congrArg (fun g : StrongDual ℝ d.V => g v * φ t.val) ht
  have hpath : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      H0.interior t - H1.interior t) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((u i0-u i1).val t.val)) := by
    have hdiffS : (fun r : ℝ => ((u i0-u i1).val r)) =ᵐ[
        PParabolic.FunctionSpaces.timeMeasure d.T] fun r => (u i0).val r - (u i1).val r :=
      Lp.coeFn_sub (u i0) (u i1)
    have hdiff := Wiener.Resolutivity.Obstacle.rgu1_ae_to_time hdiffS
    filter_upwards [hrep0, hrep1, hdiff] with t ht0 ht1 hdu
    calc
      H0.interior t - H1.interior t = U i0 t.val - U i1 t.val := rfl
      _ = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((u i0).val t.val) -
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((u i1).val t.val) :=
        congrArg₂ (· - ·) ht0.symm ht1.symm
      _ = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((u i0-u i1).val t.val) := by
        have hm := congrArg (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) hdu
        exact (map_sub (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD)
          ((u i0).val t.val) ((u i1).val t.val)).symm.trans hm.symm
  have hright :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        inner ℝ (H0.interior t - H1.interior t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((u i0-u i1).val t.val))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
    apply integral_congr_ae
    filter_upwards [hpath] with t ht
    exact congrArg (fun z : d.H =>
      inner ℝ z (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val) ht
  calc
    _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        ((du i0).val t.val - (du i1).val t.val) v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := hleft
    _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        inner ℝ (H0.interior t - H1.interior t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := hws v φ hφ hc hs
    _ = _ := congrArg Neg.neg hright

end Wiener.Resolutivity.Obstacle
end
