/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.UniqueApproximateRepresentatives
public import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
public import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.CutoffValueAndGradientProducts
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolUniqueWeak
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolUniqueTime
import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergyLimit
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Wiener
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rgu1PathEnergyXAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    AddCommMonoid d.X := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toAddCommMonoid
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rgu1PathEnergyXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

private theorem rgu1g_ae_to_time {T : ℝ} {P : ℝ → Prop}
    (h : ∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure T, P r) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T, P t.val := by
  have hmap : Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) = PParabolic.FunctionSpaces.timeMeasure T := by
    change Measure.map (Subtype.val : Set.Ioo (0 : ℝ) T → ℝ)
      (volume.comap (Subtype.val : Set.Ioo (0 : ℝ) T → ℝ)) =
        volume.restrict (Set.Ioo 0 T)
    exact map_comap_subtype_coe measurableSet_Ioo volume
  have h' : ∀ᵐ r ∂Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T), P r := by rw [hmap]; exact h
  exact ae_of_ae_map measurable_subtype_coe.aemeasurable h'

/-- The two fixed splice time pairings are minus the difference-path energy. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_difference_path_energy {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : Fin 2 → d.X) (du : Fin 2 → d.XStar) (U : Fin 2 → ℝ → d.H)
    (hcont : ∀ i, ContinuousOn (U i) (Set.Icc 0 d.T))
    (hzero : ∀ i, U i 0 = 0)
    (hrep : ∀ i, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U i t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u i) t)
    (hweak : ∀ i, PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d (u i) (du i))
    (s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    (∫ t, (du 1-du 0).val t ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u 1-u 0)
      (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s).val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      (1 / 2 : ℝ) * ‖U 1 s.val-U 0 s.val‖ ^ 2 := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let _rgu1TimePairGraphAdd : NormedAddCommGroup d.V :=
    PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
  let _rgu1TimePairGraphSpace : NormedSpace ℝ d.V :=
    PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD
  let _rgu1TimePairHolder : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  let V : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, PParabolic.FunctionSpaces.ValueLp d.D) :=
    ⟨fun t => U 1 t.val-U 0 t.val, ((hcont 1).sub (hcont 0)).domRestrict⟩
  have hsection (i : Fin 2) :
      (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((u i).val t)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        fun t => U i t := by
    have hsec := (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD).coeFn_compLpL (u i)
    filter_upwards [hsec, hrep i] with t hs hr
    exact hs.symm.trans hr.symm
  have hdiff : (fun t : ℝ => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((u 1-u 0).val t)) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure d.T] fun t => U 1 t-U 0 t := by
    filter_upwards [Lp.coeFn_sub (u 1) (u 0), hsection 1, hsection 0] with t hd h1 h0
    change (u 1-u 0).val t = (u 1).val t-(u 0).val t at hd
    exact (congrArg (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) hd).trans
      ((map_sub (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) ((u 1).val t) ((u 0).val t)).trans
        (congrArg₂ (fun a b : d.H => a-b) h1 h0))
  have hV : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((u 1-u 0).val t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] fun t => V (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
    exact Wiener.Resolutivity.Obstacle.rgu1g_ae_to_time hdiff
  have hV0 : V (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 := by
    change U 1 0-U 0 0 = 0
    rw [hzero 1, hzero 0, sub_self]
  have hw := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_difference_weak d u du U hcont hrep hweak 1 0
  have henergy := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_splice_time_energy d (u 1-u 0) (du 1-du 0)
    V hV hV0 hw s
  exact henergy

end Wiener.Resolutivity.Obstacle
end
