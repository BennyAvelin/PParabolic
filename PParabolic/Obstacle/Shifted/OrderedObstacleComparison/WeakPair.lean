/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- PParabolic/Obstacle/Shifted/C18WeakPair.lean. -/
module
import PParabolic.Analysis.Exponent
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Analysis.PositivePartEnergy
import PParabolic.FunctionSpaces.ParabolicSobolev.Graph
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.FunctionSpaces.GelfandTriple.Source.PositivePartEnergyChainRule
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

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18WeakPairGraphNAG {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18WeakPairGraphNS {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18WeakPairGraphCS {n : ℕ} (p : PParabolic.Exponent)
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

private theorem c18_integrable_continuous_path {T : ℝ}
    (g : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ)) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  have hcont : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
      g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) :=
    g.continuous.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed 0 T)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn g.continuous.continuousOn
  apply Integrable.of_bound hcont.aestronglyMeasurable C
  filter_upwards [] with t
  exact hC _ (Set.mem_univ _)

private theorem c18_time_integrable_test_mul {T : ℝ}
    {g : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ}
    (hg : Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) {φ : ℝ → ℝ}
    (hφ : Continuous φ) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => φ t.val * g t)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn
  have hbound : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time 0 T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      ‖φ t.val‖ ≤ C := by
    filter_upwards [] with t
    exact hC t.val ⟨t.property.1.le, t.property.2.le⟩
  exact hg.bdd_mul (hφ.comp continuous_subtype_val).aestronglyMeasurable hbound

private theorem c18_inner_sub_left {n : ℕ} {D : Set (PParabolic.Space n)}
    (a b z : PParabolic.FunctionSpaces.ValueLp D) :
    inner ℝ (a-b) z = inner ℝ a z - inner ℝ b z := by
  exact inner_sub_left (𝕜 := ℝ) a b z

private theorem c18_difference_weak_from_pair {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {T : ℝ}
    (w1 w2 : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (du1 du2 : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (U1 U2 : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, PParabolic.FunctionSpaces.ValueLp D))
    (hPath1 : c18PathAE p hD w1 U1) (hPath2 : c18PathAE p hD w2 U2)
    (hWeak1 : c18WeakEq p hD w1 du1) (hWeak2 : c18WeakEq p hD w2 du2) :
    c18PathAE p hD (w1-w2) (U1-U2) ∧
      c18WeakEq p hD (w1-w2) (du1-du2) := by
  have hMap : Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) = PParabolic.FunctionSpaces.timeMeasure T := by
    rw [PParabolic.FunctionSpaces.Evolution.timeMeasure, PParabolic.FunctionSpaces.timeMeasure]
    exact map_comap_subtype_coe measurableSet_Ioo volume
  have hsub : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      (w1-w2).1 t.val = w1.1 t.val - w2.1 t.val := by
    have hsubReal : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
        (w1-w2).1 t = w1.1 t - w2.1 t := Lp.coeFn_sub w1 w2
    have hsubMap : ∀ᵐ t ∂Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T), (w1-w2).1 t = w1.1 t - w2.1 t := by
      simpa only [hMap] using hsubReal
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mp hsubMap
  have hPath : c18PathAE p hD (w1-w2) (U1-U2) := by
    filter_upwards [hPath1, hPath2, hsub] with t h1 h2 hsubt
    change PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((w1-w2).1 t.val) =
      (U1-U2) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    calc
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((w1-w2).1 t.val) =
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w1.1 t.val - w2.1 t.val) :=
        congrArg (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) hsubt
      _ = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w1.1 t.val) -
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w2.1 t.val) :=
        map_sub (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) (w1.1 t.val) (w2.1 t.val)
      _ = U1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) - U2 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) :=
        congrArg₂ (fun a b : PParabolic.FunctionSpaces.ValueLp D => a - b) h1 h2
  have hWeak : c18WeakEq p hD (w1-w2) (du1-du2) := by
    unfold c18WeakEq at hWeak1 hWeak2 ⊢
    intro z φ hφ hφc hφsupp
    let du1Time : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
      fun t => du1 t.val
    let du2Time : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
      fun t => du2 t.val
    have hdu1 : MemLp du1Time p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
      c18_memLp_evo (Lp.memLp du1)
    have hdu2 : MemLp du2Time p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
      c18_memLp_evo (Lp.memLp du2)
    have hz : MemLp (fun _ : PParabolic.FunctionSpaces.Evolution.Time 0 T => z) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := memLp_const z
    have hbase1 := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hdu1 hz
    have hbase2 := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hdu2 hz
    have hleft1 : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => du1Time t z * φ t.val)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
      have hmul := c18_time_integrable_test_mul hbase1 hφ.continuous
      have hswap : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => φ t.val * du1Time t z) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] (fun t => du1Time t z * φ t.val) := by
        filter_upwards [] with t
        dsimp [du1Time]
        ring
      exact hmul.congr hswap
    have hleft2 : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => du2Time t z * φ t.val)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
      have hmul := c18_time_integrable_test_mul hbase2 hφ.continuous
      have hswap : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => φ t.val * du2Time t z) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] (fun t => du2Time t z * φ t.val) := by
        filter_upwards [] with t
        dsimp [du2Time]
        ring
      exact hmul.congr hswap
    let R1 : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ) :=
      ⟨fun τ => inner ℝ (U1 τ) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv φ τ.val,
        (U1.continuous.inner continuous_const).mul
          ((hφ.continuous_deriv (by norm_num)).comp continuous_subtype_val)⟩
    let R2 : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ) :=
      ⟨fun τ => inner ℝ (U2 τ) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv φ τ.val,
        (U2.continuous.inner continuous_const).mul
          ((hφ.continuous_deriv (by norm_num)).comp continuous_subtype_val)⟩
    have hright1 : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w1.1 t.val))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv φ t.val)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
      have hcont := c18_integrable_continuous_path R1
      have hEq : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w1.1 t.val))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv φ t.val) =ᵐ[
              PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
          (fun t => R1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
        filter_upwards [hPath1] with t ht
        exact congrArg (fun a : PParabolic.FunctionSpaces.ValueLp D =>
          inner ℝ a (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv φ t.val) ht
      exact hcont.congr hEq.symm
    have hright2 : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w2.1 t.val))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv φ t.val)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
      have hcont := c18_integrable_continuous_path R2
      have hEq : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w2.1 t.val))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv φ t.val) =ᵐ[
              PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
          (fun t => R2 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
        filter_upwards [hPath2] with t ht
        exact congrArg (fun a : PParabolic.FunctionSpaces.ValueLp D =>
          inner ℝ a (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv φ t.val) ht
      exact hcont.congr hEq.symm
    have hduAE : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
        (du1-du2) t.val = du1 t.val - du2 t.val := by
      have hduReal : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
          (du1-du2) t = du1 t - du2 t := Lp.coeFn_sub du1 du2
      have hduMap : ∀ᵐ t ∂Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
          (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T), (du1-du2) t = du1 t - du2 t := by
        simpa only [hMap] using hduReal
      exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mp hduMap
    have hleftEq : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
        ((du1-du2 : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T) t.val) z * φ t.val) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
        (fun t => du1Time t z * φ t.val - du2Time t z * φ t.val) := by
      filter_upwards [hduAE] with t ht
      have heval := congrArg
        (fun g : StrongDual ℝ (PParabolic.MixedGraph p hD) => g z) ht
      calc
        _ = ((du1 t.val) z - (du2 t.val) z) * φ t.val := by
          exact congrArg (fun r : ℝ => r * φ t.val) heval
        _ = (du1Time t z) * φ t.val - (du2Time t z) * φ t.val := by
          dsimp [du1Time, du2Time]
          exact sub_mul ((du1 t.val) z) ((du2 t.val) z) (φ t.val)
    have hRightDiff : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((w1-w2).1 t.val))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv φ t.val) =ᵐ[
            PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
        (fun t => R1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) - R2 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
      filter_upwards [hPath] with t ht
      have hinner := c18_inner_sub_left (U1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
        (U2 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z)
      calc
        _ = inner ℝ ((U1 - U2) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv φ t.val := by
          exact congrArg (fun a : PParabolic.FunctionSpaces.ValueLp D =>
            inner ℝ a (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv φ t.val) ht
        _ = (inner ℝ (U1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) -
            inner ℝ (U2 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z)) * deriv φ t.val :=
              congrArg (fun q : ℝ => q * deriv φ t.val) hinner
        _ = R1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) - R2 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
          calc
            _ = ((inner ℝ (U1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
                (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv φ t.val) -
                (inner ℝ (U2 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
                (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv φ t.val)) :=
                  sub_mul _ _ _
            _ = R1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) - R2 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := rfl
    have hleft := hWeak1 z φ hφ hφc hφsupp
    have hright := hWeak2 z φ hφ hφc hφsupp
    have hRightEq1 : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w1.1 t.val))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv φ t.val) =ᵐ[
            PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
        (fun t => R1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
      filter_upwards [hPath1] with t ht
      exact congrArg (fun a : PParabolic.FunctionSpaces.ValueLp D =>
        inner ℝ a (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv φ t.val) ht
    have hRightEq2 : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w2.1 t.val))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv φ t.val) =ᵐ[
            PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
        (fun t => R2 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
      filter_upwards [hPath2] with t ht
      exact congrArg (fun a : PParabolic.FunctionSpaces.ValueLp D =>
        inner ℝ a (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv φ t.val) ht
    have hRightSum : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
        (inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w1.1 t.val))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv φ t.val) -
        (inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w2.1 t.val))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv φ t.val)) =ᵐ[
            PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
        (fun t => R1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) - R2 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
      filter_upwards [hRightEq1, hRightEq2] with t h1 h2
      exact congrArg₂ (fun a b : ℝ => a-b) h1 h2
    calc
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        ((du1-du2 : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T) t.val) z * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, du1Time t z * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) -
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, du2Time t z * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
          calc
            _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
                du1Time t z * φ t.val - du2Time t z * φ t.val
                  ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := integral_congr_ae hleftEq
            _ = _ := integral_sub hleft1 hleft2
      _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w1.1 t.val))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) -
        (-(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w2.1 t.val))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :=
          congrArg₂ (fun a b : ℝ => a-b) hleft hright
      _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          (inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w1.1 t.val))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv φ t.val) -
          (inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w2.1 t.val))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv φ t.val)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
          calc
            _ = -( (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
                inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w1.1 t.val))
                  (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv φ t.val
                  ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) -
              (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
                inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w2.1 t.val))
                  (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv φ t.val
                  ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) := by
                    ring
            _ = _ := congrArg (fun q : ℝ => -q)
              (integral_sub hright1 hright2).symm
      _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          R1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) - R2 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
          congrArg (fun q : ℝ => -q) (integral_congr_ae hRightSum)
      _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((w1-w2).1 t.val))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
          exact congrArg (fun q : ℝ => -q)
            (integral_congr_ae hRightDiff.symm)
  exact ⟨hPath, hWeak⟩

/-- Difference of two weak time equations along their identified paths. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_difference_weak {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {T : ℝ}
    (u1 u2 : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (du1 du2 : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (U1 U2 : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, PParabolic.FunctionSpaces.ValueLp D))
    (hp1 :
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u1 t.val)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] (fun t => U1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    (hp2 :
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u2 t.val)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] (fun t => U2 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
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
    (  ∀ (z : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 T →
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
      ((((du1-du2) : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T) :
        ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD)) t.val) z * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((u1-u2) t.val))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) := by
  have hp1' : Wiener.Resolutivity.Obstacle.c18PathAE p hD u1 U1 := by
    unfold Wiener.Resolutivity.Obstacle.c18PathAE
    exact hp1
  have hp2' : Wiener.Resolutivity.Obstacle.c18PathAE p hD u2 U2 := by
    unfold Wiener.Resolutivity.Obstacle.c18PathAE
    exact hp2
  have hw1' : Wiener.Resolutivity.Obstacle.c18WeakEq p hD u1 du1 := by
    unfold Wiener.Resolutivity.Obstacle.c18WeakEq
    exact hw1
  have hw2' : Wiener.Resolutivity.Obstacle.c18WeakEq p hD u2 du2 := by
    unfold Wiener.Resolutivity.Obstacle.c18WeakEq
    exact hw2
  have hpair := Wiener.Resolutivity.Obstacle.c18_difference_weak_from_pair p hD u1 u2 du1 du2 U1 U2 hp1' hp2' hw1' hw2'
  unfold Wiener.Resolutivity.Obstacle.c18PathAE Wiener.Resolutivity.Obstacle.c18WeakEq at hpair
  exact hpair

end C18Step2A4
end Wiener.Resolutivity.Obstacle
end
