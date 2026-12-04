/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Existence.Rothe.Legacy.RotheTracesBase
import PParabolic.FunctionSpaces.GelfandTriple.Source.LionsMagenesEnergyPath
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.Helpers
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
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

private instance proveRC11TcGraphDualNormedAddCommGroup
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedAddCommGroup p hD

private instance proveRC11TcGraphDualNormedSpace
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedSpace p hD

private instance proveRC11TcQFact (p : PParabolic.Exponent) : Fact (1 ≤ p.q) :=
  ⟨p.q_one_lt.le⟩

private instance proveRC11TcDualQFact (p : PParabolic.Exponent) : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩

private def c11TraceClamp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (x : ℝ) : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T :=
  ⟨min d.T (max 0 x), le_min d.T_pos.le (le_max_left 0 x), min_le_left _ _⟩

private theorem c11TraceClamp_continuous {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Continuous (c11TraceClamp d) :=
  (continuous_const.min (continuous_const.max continuous_id)).subtype_mk
    (fun x => ⟨le_min d.T_pos.le (le_max_left 0 x), min_le_left _ _⟩)

private theorem c11TraceClamp_time {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T) :
    c11TraceClamp d t.val = PParabolic.FunctionSpaces.Evolution.Time.toClosed t := by
  apply Subtype.ext
  simp [c11TraceClamp, min_eq_right t.property.2.le,
    max_eq_right t.property.1.le]

private theorem c11TraceClamp_closed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    c11TraceClamp d t.val = t := by
  apply Subtype.ext
  simp [c11TraceClamp, min_eq_right t.property.2,
    max_eq_right t.property.1]

private theorem c11TraceRestrictionRep {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {q : ℝ≥0∞} [Fact (1 ≤ q)] (T : ℝ)
    (f : Lp E q (PParabolic.FunctionSpaces.timeMeasure T)) :
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp q T f : PParabolic.FunctionSpaces.Evolution.Time 0 T → E) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] (fun t => f t.val) := by
  change (MeasureTheory.Lp.compMeasurePreserving
    (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving T) f :
      PParabolic.FunctionSpaces.Evolution.Time 0 T → E) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
      (fun t => f t.val)
  exact MeasureTheory.Lp.coeFn_compMeasurePreserving f
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving T)

private theorem c11TraceContinuousEqOfAe {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (f g : ℝ → d.H) (hf : Continuous f) (hg : Continuous g)
    (hae : f =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] g) :
    ∀ t ∈ Set.Icc (0 : ℝ) d.T, f t = g t := by
  have hEqOn : Set.EqOn f g (Set.Ioo 0 d.T) :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq hae isOpen_Ioo
      hf.continuousOn hg.continuousOn
  have hEqOnClosed : Set.EqOn f g (Set.Icc 0 d.T) :=
    hEqOn.of_subset_closure hf.continuousOn hg.continuousOn
      (by intro x hx; exact ⟨hx.1.le, hx.2.le⟩)
      (by rw [closure_Ioo (a := (0 : ℝ)) (b := d.T) (ne_of_lt d.T_pos)])
  intro t ht
  exact hEqOnClosed ht

private noncomputable def c11TraceRestrictedV {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) :
    Lp (PParabolic.MixedGraph p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
  @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (PParabolic.MixedGraph p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) p.q ⟨p.q_one_lt.le⟩ d.T u

private noncomputable def c11TraceRestrictedDual {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (du : PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) :
    Lp (StrongDual ℝ (PParabolic.MixedGraph p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
  @PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (StrongDual ℝ (PParabolic.MixedGraph p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedAddCommGroup p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedSpace p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) p.dual.q
    ⟨p.dual.q_one_lt.le⟩ d.T du

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_v_restriction_rep {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) :
    (@PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (PParabolic.MixedGraph p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) p.q
      ⟨p.q_one_lt.le⟩ d.T u : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → d.V) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => u.1 t.val) := by
  exact @Wiener.Resolutivity.Obstacle.c11TraceRestrictionRep (PParabolic.MixedGraph p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) p.q
    ⟨p.q_one_lt.le⟩ d.T u

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_dual_restriction_rep {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (du : PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) :
    (@PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp (StrongDual ℝ (PParabolic.MixedGraph p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedAddCommGroup p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedSpace p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) p.dual.q
      ⟨p.dual.q_one_lt.le⟩ d.T du :
      PParabolic.FunctionSpaces.Evolution.Time 0 d.T → StrongDual ℝ d.V) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => du.1 t.val) := by
  exact @Wiener.Resolutivity.Obstacle.c11TraceRestrictionRep (StrongDual ℝ (PParabolic.MixedGraph p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedAddCommGroup p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedSpace p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) p.dual.q
    ⟨p.dual.q_one_lt.le⟩ d.T du

private theorem c11TraceDerivativeToTime {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (du : PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (hderiv : ∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, du.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) :
    ∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          (c11TraceRestrictedDual d du :
            PParabolic.FunctionSpaces.Evolution.Time 0 d.T → StrongDual ℝ d.V) t v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            ((c11TraceRestrictedV d u : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → d.V) t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) * deriv φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  let J : d.V →L[ℝ] d.H :=
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let us := c11TraceRestrictedV d u
  let fs := c11TraceRestrictedDual d du
  have husRep : (us : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → d.V) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => u.1 t.val) :=
    @c11TraceRestrictionRep (PParabolic.MixedGraph p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) p.q
      ⟨p.q_one_lt.le⟩ d.T u
  have hfsRep : (fs : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → StrongDual ℝ d.V) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => du.1 t.val) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_dual_restriction_rep d du
  have hsourceAE := PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u
  have hsourceTime : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t.val) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      (fun t => J (u.1 t.val)) :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving d.T).quasiMeasurePreserving.ae hsourceAE
  intro v φ hφ hc hs
  have hleft := (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving d.T).integral_comp
    (MeasurableEmbedding.subtype_coe measurableSet_Ioo)
    (fun t : ℝ => du.1 t v * φ t)
  have hright := (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving d.T).integral_comp
    (MeasurableEmbedding.subtype_coe measurableSet_Ioo)
    (fun t : ℝ => inner ℝ
      (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) * deriv φ t)
  have hLeftTime : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      (fs : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → StrongDual ℝ d.V) t v * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
      ∫ t, du.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          du.1 t.val v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
            apply integral_congr_ae
            filter_upwards [hfsRep] with t ht
            exact congrArg (fun F : StrongDual ℝ d.V => F v * φ t.val) ht
      _ = _ := hleft
  have hRightTime : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      inner ℝ (J ((us : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → d.V) t)) (J v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
      ∫ t, inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
        (J v) * deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t.val) (J v) *
            deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
              apply integral_congr_ae
              filter_upwards [husRep, hsourceTime] with t hu hs
              have hJus : J ((us : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → d.V) t) =
                  PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
                    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t.val :=
                (congrArg J hu).trans hs.symm
              exact congrArg (fun z => inner ℝ z (J v) * deriv φ t.val) hJus
      _ = _ := hright
  calc
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      (fs : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → StrongDual ℝ d.V) t v * φ t.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
      ∫ t, du.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T := hLeftTime
    _ = -(∫ t, inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
        (J v) * deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) := hderiv v φ hφ hc hs
    _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        inner ℝ (J ((us : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → d.V) t)) (J v) *
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
        congrArg Neg.neg hRightTime.symm

private theorem c11TraceA3EvalIntegral
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (J : V →L[ℝ] H) (f : α → StrongDual ℝ V)
    (hfi : Integrable f μ) (x y : H) (v : V)
    (h : PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual J x -
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual J y = ∫ τ, f τ ∂μ) :
    inner ℝ x (J v) - inner ℝ y (J v) = ∫ τ, f τ v ∂μ := by
  have hEval := congrArg (fun F : StrongDual ℝ V => F v) h
  calc
    inner ℝ x (J v) - inner ℝ y (J v) =
        (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual J x -
          PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual J y) v := by
            simp only [sub_apply, PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply]
    _ = (∫ τ, f τ ∂μ) v := hEval
    _ = ∫ τ, f τ v ∂μ := ContinuousLinearMap.integral_apply hfi v

private theorem c11TraceA3Core {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (du : PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (hderiv : ∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, du.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) :
    ∃ A : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H),
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t.val)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
        (fun t => A (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      (∀ (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T), s.val ≤ t.val →
        ∀ v : d.V,
          inner ℝ (A t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) -
          inner ℝ (A s) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) =
            ∫ τ, du.1 τ.val v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  let J : d.V →L[ℝ] d.H :=
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let us := c11TraceRestrictedV d u
  let fs := c11TraceRestrictedDual d du
  have hderivTime := c11TraceDerivativeToTime d u du hderiv
  have hA3source :=
    @PParabolic.FunctionSpaces.Internal.Resolutivity.Obstacle.sourceA3_parent
      d.V d.H
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (by
        change CompleteSpace (PParabolic.MixedGraph p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
        infer_instance)
      inferInstance inferInstance inferInstance
      (0 : ℝ) d.T p J d.T_pos
      (us : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → d.V)
      (fs : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → StrongDual ℝ d.V)
      (Lp.memLp us) (Lp.memLp fs) hderivTime
  let A : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H) :=
    Classical.choose hA3source
  have hA3 := Classical.choose_spec hA3source
  have husRep : (us : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → d.V) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => u.1 t.val) :=
    @c11TraceRestrictionRep (PParabolic.MixedGraph p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) p.q
      ⟨p.q_one_lt.le⟩ d.T u
  have hAae : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => J (u.1 t.val)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      (fun t => A (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
    filter_upwards [husRep, hA3.1.1] with t hu hA
    calc
      J (u.1 t.val) = J ((us : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → d.V) t) :=
        congrArg J hu.symm
      _ = A (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := hA
  have hfsInt : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      (fs : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → StrongDual ℝ d.V) t)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
    (Lp.memLp fs).integrable p.dual.q_one_lt.le
  have hFormula : ∀ (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T), s.val ≤ t.val →
      ∀ v : d.V,
        inner ℝ (A t) (J v) - inner ℝ (A s) (J v) =
          ∫ τ, du.1 τ.val v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
    intro s t hst v
    have hPair : inner ℝ (A t) (J v) - inner ℝ (A s) (J v) =
        ∫ τ, (fs : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → StrongDual ℝ d.V) τ v
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
      exact @c11TraceA3EvalIntegral d.V d.H
        (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
        (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
        inferInstance inferInstance
        (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) inferInstance
        (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
        J fs (hfsInt.mono_measure Measure.restrict_le_self)
        (A t) (A s) v (by simpa only [A] using hA3.1.2.1 s t hst)
    have hInt : (∫ τ, (fs : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → StrongDual ℝ d.V) τ v
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
        ∫ τ, du.1 τ.val v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
      have hfsSlice : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t,
          (c11TraceRestrictedDual d du :
            PParabolic.FunctionSpaces.Evolution.Time 0 d.T → StrongDual ℝ d.V) τ = du.1 τ.val := by
        change ∀ᵐ τ ∂(PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T).restrict
            (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t),
          (c11TraceRestrictedDual d du :
            PParabolic.FunctionSpaces.Evolution.Time 0 d.T → StrongDual ℝ d.V) τ = du.1 τ.val
        exact ae_restrict_of_ae (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_dual_restriction_rep d du)
      apply integral_congr_ae
      filter_upwards [hfsSlice] with τ hτ
      exact congrArg (fun F : StrongDual ℝ d.V => F v) hτ
    calc
      _ = ∫ τ, (fs : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → StrongDual ℝ d.V) τ v
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := hPair
      _ = _ := hInt
  exact ⟨A, hAae, hFormula⟩

private theorem c11TracePathEq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (U : ℝ → d.H) (hUcont : ContinuousOn U (Set.Icc 0 d.T))
    (hUae : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
    (A : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H))
    (hAae : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      (fun t => A (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, U t.val = A t := by
  let J : d.V →L[ℝ] d.H :=
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let Uc : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H) :=
    ⟨fun t => U t.val, (continuousOn_iff_continuous_domRestrict).mp hUcont⟩
  let f : ℝ → d.H := fun x => Uc (c11TraceClamp d x)
  let g : ℝ → d.H := fun x => A (c11TraceClamp d x)
  have hf : Continuous f := Uc.continuous.comp (c11TraceClamp_continuous d)
  have hg : Continuous g := A.continuous.comp (c11TraceClamp_continuous d)
  have hsourceAE := PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u
  have hsourceTime : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t.val) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      (fun t => J (u.1 t.val)) :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving d.T).quasiMeasurePreserving.ae hsourceAE
  have hUkEvo := (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving d.T).quasiMeasurePreserving.ae hUae
  have hUevo : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      Uc (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      (fun t => A (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
    filter_upwards [hUkEvo, hsourceTime, hAae] with t hU hsrc hA
    change U t.val = A (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    exact (hU.trans hsrc).trans hA
  have hEqSet : MeasurableSet {x : ℝ | f x = g x} :=
    (isClosed_eq hf hg).measurableSet
  have hMapAE : ∀ᵐ x ∂Measure.map (Subtype.val :
      PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T),
      f x = g x := by
    rw [MeasureTheory.ae_map_iff measurable_subtype_coe.aemeasurable hEqSet]
    filter_upwards [hUevo] with t ht
    have hκ := c11TraceClamp_time d t
    have ht' : Uc (c11TraceClamp d t.val) = A (c11TraceClamp d t.val) := by
      rw [hκ]
      simpa only [Uc] using ht
    simpa only [f, g] using ht'
  have hmap : Measure.map (Subtype.val :
      PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
      PParabolic.FunctionSpaces.timeMeasure d.T := (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving d.T).map_eq
  have hae : f =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] g := by
    rw [← hmap]
    exact hMapAE
  have hEqOnClosed := c11TraceContinuousEqOfAe d f g hf hg hae
  intro t
  have ht := hEqOnClosed t.val t.property
  have hκ := c11TraceClamp_closed d t
  change Uc (c11TraceClamp d t.val) = A (c11TraceClamp d t.val) at ht
  rw [hκ] at ht
  change U t.val = A t at ht
  exact ht

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_a3_path_bundle {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (du : PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (U : ℝ → d.H)
    (hUcont : ContinuousOn U (Set.Icc 0 d.T))
    (hUae : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
    (hderiv : ∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, du.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) :
    ∃ A : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H),
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t.val)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
        (fun t => A (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      (∀ (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T), s.val ≤ t.val →
        ∀ v : d.V,
          inner ℝ (A t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) -
          inner ℝ (A s) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) =
            ∫ τ, du.1 τ.val v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, U t.val = A t) := by
  have hCore : ∃ A : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H),
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t.val)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
        (fun t => A (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      (∀ (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T), s.val ≤ t.val →
        ∀ v : d.V,
          inner ℝ (A t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) -
          inner ℝ (A s) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) =
            ∫ τ, du.1 τ.val v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) :=
    Wiener.Resolutivity.Obstacle.c11TraceA3Core d u du hderiv
  obtain ⟨A, hAae, hFormula⟩ := hCore
  exact ⟨A, hAae, hFormula, Wiener.Resolutivity.Obstacle.c11TracePathEq d u U hUcont hUae A hAae⟩

private theorem c11TraceInteriorRepAt {H : Type*} [Zero H] {T : ℝ}
    (A : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T → H) (t : PParabolic.FunctionSpaces.Evolution.Time 0 T) :
    (if ht : t.val ∈ Set.Ioo (0 : ℝ) T then
      A (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t.val, ht⟩) else 0) =
      A (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := dif_pos t.property

private theorem c11TraceSourceAeOfTime {H : Type*} {T : ℝ} {f g : ℝ → H}
    (h : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] (fun t => g t.val)) :
    f =ᵐ[PParabolic.FunctionSpaces.timeMeasure T] g := by
  rw [← (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving T).map_eq]
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mpr h

/-- Assuming `hderiv`, there is a continuous representative path on the closed source
time interval with the corresponding source-time identification. -/
private theorem c11_trace_a3_path_construction {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (du : PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (hderiv : ∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, du.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) :
    ∃ A : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H),
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t.val)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
        (fun t => A (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      (∀ (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T), s.val ≤ t.val →
        ∀ v : d.V,
          inner ℝ (A t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) -
          inner ℝ (A s) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) =
            ∫ τ, du.1 τ.val v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      ((PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u :
        ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        fun r => if hr : r ∈ Set.Ioo (0 : ℝ) d.T then
          A (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨r, hr⟩) else 0) := by
  have hCore : ∃ A : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H),
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t.val)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
        (fun t => A (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      (∀ (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T), s.val ≤ t.val →
        ∀ v : d.V,
          inner ℝ (A t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) -
          inner ℝ (A s) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) =
            ∫ τ, du.1 τ.val v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) :=
    c11TraceA3Core d u du hderiv
  obtain ⟨A, hAae, hFormula⟩ := hCore
  have hsourceTime : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t.val) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t.val)) :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeSubtypeMeasurePreserving d.T).quasiMeasurePreserving.ae
      (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u)
  have htime : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T,
      PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t.val =
        (if hr : t.val ∈ Set.Ioo (0 : ℝ) d.T then
          A (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t.val, hr⟩) else 0) := by
    filter_upwards [hsourceTime, hAae] with t hsrc hA
    exact (hsrc.trans hA).trans (c11TraceInteriorRepAt A t).symm
  have hSource : (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (fun r => if hr : r ∈ Set.Ioo (0 : ℝ) d.T then
        A (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨r, hr⟩) else 0) := by
    exact c11TraceSourceAeOfTime htime
  exact ⟨A, hAae, hFormula, hSource⟩

end Wiener.Resolutivity.Obstacle
end
