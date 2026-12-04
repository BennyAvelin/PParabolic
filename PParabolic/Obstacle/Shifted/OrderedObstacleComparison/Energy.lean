/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Splicing two fixed solutions in the comparison argument, using the source-cylinder product measure. -/
module
import PParabolic.Analysis.Exponent
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.Analysis.PositivePartEnergy
import PParabolic.FunctionSpaces.ParabolicSobolev.Graph
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
public import PParabolic.FunctionSpaces.ParabolicSobolev.PositivePart
import PParabolic.FunctionSpaces.GelfandTriple.Source.PositivePartEnergyChainRule
import PParabolic.Obstacle.Shifted.OrderedObstacleComparison.WeakPair
import PParabolic.Obstacle.Shifted.SourceGraphLattice.TimePositive
import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergy
import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergyLimit
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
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

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18EnergyGraphNAG {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18EnergyGraphNS {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18EnergyGraphCS {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : CompleteSpace (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

private theorem c18_memLp_evo {X : Type*} [NormedAddCommGroup X]
    {T : ℝ} {q : ℝ≥0∞} {f : ℝ → X}
    (hf : MemLp f q (PParabolic.FunctionSpaces.timeMeasure T)) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val) q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  have h : MemLp f q (Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) := by
    simpa [PParabolic.FunctionSpaces.Evolution.timeMeasure, PParabolic.FunctionSpaces.timeMeasure,
      map_comap_subtype_coe measurableSet_Ioo] using hf
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff.mp h

@[irreducible] private def c18WeakEq {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) {T : ℝ} (w : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T)
    (du : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T) : Prop :=
  ∀ (z : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 T →
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
      (((du : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T) :
        ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD)) t.val) z * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t.val))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)

private def c18PathAE {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) {T : ℝ} (w : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T)
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, PParabolic.FunctionSpaces.ValueLp D)) : Prop :=
  (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t.val)) =ᵐ[
    PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))

private def c18EnergyConclusion {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {T : ℝ} (hT : 0 < T)
    (w : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (du : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, PParabolic.FunctionSpaces.ValueLp D)) : Prop :=
  ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T,
    PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U t) 0 =
      ∫ τ, (((du : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T) :
        ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD)) τ.val)
        (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (w τ.val))
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hT) t

private theorem c18_difference_energy_probe {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {T : ℝ} (hT : 0 < T)
    (w : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (du : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, PParabolic.FunctionSpaces.ValueLp D))
    (hAE : c18PathAE p hD w U)
    (hInit : U (PParabolic.FunctionSpaces.Evolution.initialTime hT) = 0)
    (hweak : c18WeakEq p hD w du) :
    c18EnergyConclusion hn p hD hT w du U := by
  let u : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD :=
    fun t => w t.val
  let f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    fun t => du t.val
  have hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
    exact c18_memLp_evo (Lp.memLp w)
  have hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
    exact c18_memLp_evo (Lp.memLp du)
  have hweak' : ∀ (z : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, f t z * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv φ t.val
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
    unfold c18WeakEq at hweak
    intro z φ hφs hφc hφsupp
    simpa only [u, f] using hweak z φ hφs hφc hφsupp
  obtain ⟨U', hconcl⟩ := PParabolic.FunctionSpaces.Internal.Resolutivity.Obstacle.sourceA4_parent hn p hD hT hu hf hweak'
  rcases hconcl with ⟨hAE', _hmem, henergy⟩
  have hsame : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => U' (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
      (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
    filter_upwards [hAE', hAE] with t h1 h2
    rw [← h1, h2]
  have hpaths := PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq (by linarith [hT]) U' U hsame
  intro t
  have hzero : PParabolic.Analysis.Internal.Analysis.positivePartEnergy
      (U (PParabolic.FunctionSpaces.Evolution.initialTime hT)) 0 = 0 := by
    rw [hInit]
    have hp : Lp.posPart (0 : PParabolic.FunctionSpaces.ValueLp D) = 0 := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D),
        Lp.coeFn_posPart (0 : PParabolic.FunctionSpaces.ValueLp D)] with x hz hpval
      rw [hz]
      rw [hz] at hpval
      simpa using hpval
    simp [PParabolic.Analysis.Internal.Analysis.positivePartEnergy, hp]
  have hi := henergy (PParabolic.FunctionSpaces.Evolution.initialTime hT) t (by
    change 0 ≤ t.val
    exact t.property.1)
  rw [hpaths] at hi
  rw [hzero, sub_zero] at hi
  exact hi

/-- Assuming `hw1` and `hw2` are the weak equations, `hp1` and `hp2` identify the continuous representatives, and `hi1` and `hi2` give zero initial values, the difference satisfies the energy identity. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_difference_energy {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {T : ℝ} (hT : 0 < T)
    (u1 u2 : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (du1 du2 : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (U1 U2 : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, PParabolic.FunctionSpaces.ValueLp D))
    (hp1 :
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u1 t.val)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] (fun t => U1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    (hp2 :
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u2 t.val)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] (fun t => U2 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    (hi1 : U1 (PParabolic.FunctionSpaces.Evolution.initialTime hT) = 0)
    (hi2 : U2 (PParabolic.FunctionSpaces.Evolution.initialTime hT) = 0)
    (hw1 :
      ∀ (z : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 T →
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
            (((du1 : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T) :
              ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD)) t.val) z * φ t.val
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
            -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
              inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u1 t.val))
                (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv φ t.val
                  ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hw2 :
      ∀ (z : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 T →
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
            (((du2 : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T) :
              ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD)) t.val) z * φ t.val
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
            -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
              inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u2 t.val))
                (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv φ t.val
                  ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    (  (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((u1-u2) t.val)) =ᵐ[
    PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] (fun t => (U1-U2) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T,
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U1-U2) t) 0 =
        ∫ τ, (du1-du2) τ.val (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD ((u1-u2).1 τ.val))
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hT) t) := by
  have hd := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_difference_weak p hD u1 u2 du1 du2 U1 U2 hp1 hp2 hw1 hw2
  have hp : Wiener.Resolutivity.Obstacle.c18PathAE p hD (u1-u2) (U1-U2) := by
    unfold Wiener.Resolutivity.Obstacle.c18PathAE
    exact hd.1
  have hw : Wiener.Resolutivity.Obstacle.c18WeakEq p hD (u1-u2) (du1-du2) := by
    unfold Wiener.Resolutivity.Obstacle.c18WeakEq
    exact hd.2
  have hi : (U1-U2) (PParabolic.FunctionSpaces.Evolution.initialTime hT) = 0 := by
    simp only [ContinuousMap.sub_apply, hi1, hi2, sub_self]
  have he := Wiener.Resolutivity.Obstacle.c18_difference_energy_probe hn p hD hT (u1-u2) (du1-du2) (U1-U2) hp hi hw
  unfold Wiener.Resolutivity.Obstacle.c18EnergyConclusion at he
  exact ⟨hd.1, he⟩

end C18Step2A4
end Wiener.Resolutivity.Obstacle
end
