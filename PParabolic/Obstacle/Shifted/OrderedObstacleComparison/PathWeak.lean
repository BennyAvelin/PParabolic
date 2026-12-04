/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Exponent
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Analysis.PositivePartEnergy
import PParabolic.FunctionSpaces.ParabolicSobolev.Graph
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.FunctionSpaces.GelfandTriple.Source.PositivePartEnergyChainRule
import PParabolic.Obstacle.Shifted.SourceGraphLattice.TimePositive
import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergy
import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergyLimit
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
import PParabolic.Obstacle.Shifted.SourceGraphLattice
import PParabolic.Equation.Evolution.Equation
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Wiener.Resolutivity.Obstacle

section C18Step2A4

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18PathWeakGraphNAG {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18PathWeakGraphNS {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18PathWeakGraphCS {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : CompleteSpace (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

private theorem c18_integral_evo {T : ℝ} (g : ℝ → ℝ) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, g t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
      ∫ s, g s ∂PParabolic.FunctionSpaces.timeMeasure T := by
  rw [PParabolic.FunctionSpaces.Evolution.timeMeasure, PParabolic.FunctionSpaces.timeMeasure]
  exact integral_subtype_comap measurableSet_Ioo g

/-- The source continuous representative restricts to the actual closed time interval. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_c14_path {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {T : ℝ} (hT : 0 < T)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T)
    (h : ∃ U : ℝ → PParabolic.FunctionSpaces.ValueLp D,
      ContinuousOn U (Set.Icc 0 T) ∧ U 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T, U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u t)) :
    ∃ U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, PParabolic.FunctionSpaces.ValueLp D),
      ((fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      U (PParabolic.FunctionSpaces.Evolution.initialTime hT) = 0 := by
  obtain ⟨U, hUcont, hU0, hUae⟩ := h
  have hUcont' : Continuous (fun τ : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T => U τ.val) := by
    convert (continuousOn_iff_continuous_domRestrict.mp hUcont) using 1
    rfl
  let Uc : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, PParabolic.FunctionSpaces.ValueLp D) := ⟨fun τ => U τ.val, hUcont'⟩
  have hMap : Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) = PParabolic.FunctionSpaces.timeMeasure T := by
    rw [PParabolic.FunctionSpaces.Evolution.timeMeasure, PParabolic.FunctionSpaces.timeMeasure]
    exact map_comap_subtype_coe measurableSet_Ioo volume
  have hUmap : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      U t.val = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u t.val := by
    have hAE : ∀ᵐ t ∂Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T), U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u t := by
      simpa only [hMap] using hUae
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mp hAE
  have hIncl := PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p hD T u
  have hInclMap : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u : ℝ → PParabolic.FunctionSpaces.ValueLp D) t.val =
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val) := by
    have hIncl' : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
        (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u : ℝ → PParabolic.FunctionSpaces.ValueLp D) t =
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t) := hIncl
    have hAE : ∀ᵐ t ∂Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T),
        (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u : ℝ → PParabolic.FunctionSpaces.ValueLp D) t =
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t) := by
      simpa only [hMap] using hIncl'
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mp hAE
  refine ⟨Uc, ?_, ?_⟩
  · filter_upwards [hUmap, hInclMap] with t h1 h2
    exact h2.symm.trans h1.symm
  · change U 0 = 0
    exact hU0

/-- The source weak time equation transfers to the actual open time carrier. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_c14_weak {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {T : ℝ}
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (du : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (h : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 T →
      (∫ t, du.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure T) =
        -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure T)) :
    ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, du t.val v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  intro v φ hφ hφc hφsupp
  have hsource := h v φ hφ hφc hφsupp
  have hIncl := PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p hD T u
  have hRightAE : (fun t : ℝ => inner ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u t)
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
      (fun t => inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t) := by
    filter_upwards [hIncl] with t ht
    exact congrArg (fun a : PParabolic.FunctionSpaces.ValueLp D => inner ℝ a (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t) ht
  calc
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, du t.val v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        ∫ t, du.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure T :=
      Wiener.Resolutivity.Obstacle.c18_integral_evo (T := T) (fun t : ℝ => du.1 t v * φ t)
    _ = -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u t)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure T) := hsource
    _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
      have hInt : (∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure T) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
        calc
          _ = ∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t))
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure T :=
            integral_congr_ae hRightAE
          _ = _ := (Wiener.Resolutivity.Obstacle.c18_integral_evo (T := T) (fun t : ℝ =>
            inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t))
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t)).symm
      exact congrArg (fun r : ℝ => -r) hInt

end C18Step2A4
end Wiener.Resolutivity.Obstacle
end
