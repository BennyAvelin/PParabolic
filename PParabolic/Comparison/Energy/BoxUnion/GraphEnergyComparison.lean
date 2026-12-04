/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.FunctionSpaces.ParabolicSobolev.SourceGraph
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.Equation.Operator.Euler.Equation
public import PParabolic.FunctionSpaces.Sobolev.CompactSobolevZeroTrace
public import PParabolic.FunctionSpaces.Sobolev.LipschitzSobolevComposition
public import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.FullTruncation
public import PParabolic.Analysis.PositivePartEnergy
public import PParabolic.FunctionSpaces.ParabolicSobolev.PositivePart
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.Trace
import PParabolic.Equation.Operator.Euler.FluxCalculus
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates.Convex
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates.Lift
import PParabolic.Existence.CauchyDirichlet.GraphSpacePoincareAndShiftedFlux
import PParabolic.FunctionSpaces.Sobolev.SobolevFoundations.Banach
import PParabolic.FunctionSpaces.Sobolev.BochnerFoundations.SobolevApplications
import PParabolic.Equation.Operator.Euler.FluxPairing
import PParabolic.FunctionSpaces.TimeDependent.TimeBoundaryIdentity
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.Normed.Operator.NormedSpace
import PParabolic.FunctionSpaces.GelfandTriple.Source.LionsMagenesEnergyPath
import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.ZeroTraceIdeal
import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


/-! Graph-energy inequalities for the bounded-open comparison. The definition
uses the graph-space testing convention. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
open Wiener.Evolution

namespace Wiener.Resolutivity.Dirichlet
open Wiener.Reception.TimeTranslation

section SourceMixedTimeDerivative

variable {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)

local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sourceGraphGroup : NormedAddCommGroup (PParabolic.MixedGraph p hD) := inferInstance
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sourceGraphSpace : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sourceDualGroup : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance
    (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sourceDualSpace : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance
    (RingHom.id ℝ) inferInstance
    ℝ inferInstance inferInstance inferInstance

/-- The source distributional time derivative identity for a continuous
`L²` path and the bounded-open graph `V*`. -/
private def HasSourceMixedDistributionalTimeDerivative {a b : ℝ}
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)) : Prop :=
  ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)

/-- A weak graph derivative determines the literal `V*` increment of the
original continuous `L²` path at every pair of closed endpoints. -/
private theorem sourceMixed_dual_increment {a b : ℝ} (hab : a < b)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    {d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweak : (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (d) t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ ((U) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)))
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) (hst : s.val ≤ t.val) :
    ∀ v : PParabolic.MixedGraph p hD,
      inner ℝ (U t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) -
          inner ℝ (U s) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) =
        ∫ τ, d τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hdInt : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := hd.integrable p.dual.q_one_lt.le
  intro v
  have hdv : Integrable (fun τ : PParabolic.FunctionSpaces.Evolution.Time a b => d τ v) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    @ContinuousLinearMap.integrable_comp (PParabolic.FunctionSpaces.Evolution.Time a b) _ (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ℝ
      (StrongDual ℝ (PParabolic.MixedGraph p hD))
      (inferInstance : NormedAddCommGroup ℝ) (PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sourceDualGroup p hD)
      ℝ ℝ inferInstance inferInstance inferInstance (PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sourceDualSpace p hD)
      (RingHom.id ℝ) inferInstance d
      (@ContinuousLinearMap.apply ℝ (PParabolic.MixedGraph p hD) ℝ
        (PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sourceGraphGroup p hD).toSeminormedAddCommGroup
        inferInstance inferInstance
        (PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sourceGraphSpace p hD) inferInstance v) hdInt
  let u : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ℝ) :=
    ⟨fun τ => inner ℝ (U τ) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v),
      U.continuous.inner continuous_const⟩
  have hscalar : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b →
      (∫ τ : PParabolic.FunctionSpaces.Evolution.Time a b, u (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ) * deriv φ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ τ : PParabolic.FunctionSpaces.Evolution.Time a b, d τ v * φ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    intro φ hφ hc hs
    have h := hweak v φ hφ hc hs
    have hneg := congrArg (fun x : ℝ => -x) h
    have hflip : -(∫ τ : PParabolic.FunctionSpaces.Evolution.Time a b, d τ v * φ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        (∫ τ : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
      simpa only [neg_neg] using hneg
    change (∫ τ : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ))
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ τ : PParabolic.FunctionSpaces.Evolution.Time a b, d τ v * φ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
    exact hflip.symm
  let dScalar : PParabolic.FunctionSpaces.Evolution.Time a b → ℝ := fun τ => d τ v
  have hpath := PParabolic.FunctionSpaces.Internal.Evolution.scalar_path_eq_add_bochnerPrimitive
    hab u hdv hscalar
  have hpt := hpath t
  have hps := hpath s
  have hinc : u t - u s = ∫ τ, d τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
    calc
      u t - u s =
          (u (PParabolic.FunctionSpaces.Evolution.initialTime hab) + PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hab dScalar t) -
            (u (PParabolic.FunctionSpaces.Evolution.initialTime hab) + PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hab dScalar s) := by
              rw [hpt, hps]
      _ = PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hab dScalar t -
          PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hab dScalar s := by ring
      _ = ∫ τ, d τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t :=
        PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_sub hab hdv s t hst
  change inner ℝ (U t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) -
      inner ℝ (U s) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) =
    ∫ τ, d τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t
  exact hinc



end SourceMixedTimeDerivative

/-- The graph-energy subsolution inequality. The two time-derivative
fields are paired with the same nonnegative `Lᵖ(a,b;V)` test, and the spatial
flux is evaluated on the Sobolev gradient of the source function. -/
def _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySubsolution {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (a b : ℝ)
    (wPrime FPrime : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (gradU : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Space n → PParabolic.HilbertVec n) : Prop :=
  ∀ v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
    MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ (v t).val.snd x) →
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (wPrime t) (v t) + (FPrime t) (v t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (∫ x,
        inner ℝ (PParabolic.Equation.pFlux p (gradU t x)) ((v t).val.fst.val.snd x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b ≤ 0

/-- The matching graph-energy supersolution inequality. -/
def _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySupersolution {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (a b : ℝ)
    (wPrime FPrime : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (gradU : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Space n → PParabolic.HilbertVec n) : Prop :=
  ∀ v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
    MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ (v t).val.snd x) →
    0 ≤ (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (wPrime t) (v t) + (FPrime t) (v t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (∫ x,
        inner ℝ (PParabolic.Equation.pFlux p (gradU t x)) ((v t).val.fst.val.snd x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b

/-- Pointwise flux monotonicity, the integrand used when testing the two
graph-energy inequalities by the positive part of their difference. -/
private theorem pFlux_difference_pairing_nonneg {n : ℕ} (p : PParabolic.Exponent)
    (ξ η : PParabolic.HilbertVec n) :
    0 ≤ inner ℝ (PParabolic.Equation.pFlux p ξ - PParabolic.Equation.pFlux p η) (ξ - η) :=
  PParabolic.Equation.Internal.pFlux_monotone p ξ η

/-- Monotonicity of the source flux pairs nonnegatively with the literal
Sobolev gradient of the positive part of a difference. -/
private theorem source_flux_positivePart_gradient_nonneg {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (z : PParabolic.Sobolev p hD)
    (ξ η : PParabolic.Space n → PParabolic.HilbertVec n)
    (hgrad : (z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => ξ x - η x) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ inner ℝ (PParabolic.Equation.pFlux p (ξ x) - PParabolic.Equation.pFlux p (η x))
        ((PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass z).val.snd x) := by
  filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_ae z,
    hgrad] with x htrunc hgradx
  have hmask : ((PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass z).val.snd :
      PParabolic.Space n → PParabolic.HilbertVec n) x =
      if 0 < z.val.fst x then ξ x - η x else 0 := by
    rw [htrunc]
    simp only [PParabolic.FunctionSpaces.SobolevTruncation.levelGradient, Set.indicator_apply,
      Set.mem_ofPred_eq]
    rw [hgradx]
  by_cases hx : 0 < z.val.fst x
  · rw [hmask, if_pos hx]
    exact pFlux_difference_pairing_nonneg p (ξ x) (η x)
  · rw [hmask, if_neg hx]
    simp only [inner_zero_right]
    exact le_rfl

/-- The time truncations of a nonnegative source graph path are admissible
nonnegative tests for the graph-energy inequalities. The interval is the
literal source slice `(a,t]` inside `(a,b)`. -/
private theorem source_graph_timeCutoff_admissible {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ} (hab : a < b)
    (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hvnonneg : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ (v τ).val.snd x)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) :
    MemLp ((PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hab) t).indicator v) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ (((PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hab) t).indicator v) τ).val.snd x) := by
  have hslice : MeasurableSet (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) :=
    PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _
  refine ⟨hv.indicator hslice, ?_⟩
  filter_upwards [hvnonneg] with τ hτ
  by_cases hs : τ ∈ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hab) t
  · simpa only [Set.indicator_of_mem hs] using hτ
  · rw [Set.indicator_of_notMem hs]
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
    change (0 : ℝ) ≤ ((0 : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) x
    rw [hx]
    exact le_rfl

open Wiener.Replacement.Order

/-- The convex difference-quotient chain for an L²-continuous path whose
distributional derivative is a source-graph dual field. No smoothness of a
lift is needed; the positive-part graph representative is the original one. -/
private theorem source_continuousLift_endpoint_chain_zero
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {T : ℝ} (hT : 0 < T) (U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    {d : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hweak : (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, (d) t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, inner ℝ ((U) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)))
    {w : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD}
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) = Lp.posPart (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) :
    Integrable (fun t => d t (w t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ∧
    Continuous (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T => PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U t) 0) ∧
    (∀ {φ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0 *
        deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, d t (w t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) ∧
    (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U t) 0 -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U s) 0 =
          ∫ τ, d τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  have hinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U s)) v =
          ∫ τ, d τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
    intro s t hst v
    have h := sourceMixed_dual_increment p hD hT U hd hweak s t hst v
    simpa only [PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint, PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply,
      sub_apply] using h
  have hparts := PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceOrderedLift_timechain_energy_distribution_parts_zero
    hD hT U hd hinc hw hshared
  exact ⟨hparts.1, hparts.2.1, hparts.2.2,
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceOrderedLift_endpoint_identity_zero hD hT U hd hinc hw hshared⟩

/-- Matching zero-trace Sobolev and L² paths form the same source mixed-graph
path, with no temporal smoothness assumption on either path. -/
private theorem source_matching_paths_graph
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a b : ℝ}
    (P : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD) (Q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.ValueLp D)
    (hP : MemLp P p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (hQ : MemLp Q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hzero : ∀ t, P t ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD)
    (hvalue : ∀ t, ((P t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] Q t) :
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      AEStronglyMeasurable w (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ t, (w t).val.fst.val = (P t).val) ∧
      (∀ t, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) = Q t) ∧
      (∀ t, ‖w t‖ = ‖P t‖ + ‖Q t‖) := by
  classical
  let _ : MeasurableSpace (PParabolic.FunctionSpaces.SobolevLpPair p D) := borel _
  let _ : BorelSpace (PParabolic.FunctionSpaces.SobolevLpPair p D) := ⟨rfl⟩
  let _ : MeasurableSpace (PParabolic.Sobolev p hD) := borel _
  let _ : BorelSpace (PParabolic.Sobolev p hD) := ⟨rfl⟩
  let _ : MeasurableSpace (WithLp 1 (PParabolic.FunctionSpaces.ZeroTraceClass p hD × PParabolic.FunctionSpaces.ValueLp D)) := borel _
  let _ : BorelSpace (WithLp 1 (PParabolic.FunctionSpaces.ZeroTraceClass p hD × PParabolic.FunctionSpaces.ValueLp D)) := ⟨rfl⟩
  let _ : BorelSpace (PParabolic.FunctionSpaces.ZeroTraceClass p hD) :=
    (MeasurableEmbedding.subtype_coe
      (PParabolic.FunctionSpaces.Internal.isClosed_zeroTraceGraph p hD).measurableSet).borelSpace
        (show Topology.IsInducing (Subtype.val : PParabolic.FunctionSpaces.ZeroTraceClass p hD → PParabolic.FunctionSpaces.SobolevLpPair p D) from ⟨rfl⟩)
  let _ : BorelSpace (PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD) :=
    (MeasurableEmbedding.subtype_coe
      (PParabolic.FunctionSpaces.Internal.isClosed_zeroTraceSubspace p hD).measurableSet).borelSpace
        (show Topology.IsInducing (Subtype.val : PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD → PParabolic.Sobolev p hD) from ⟨rfl⟩)
  let _ : Fact (p.q ≠ ⊤) := ⟨p.q_lt_top.ne⟩
  let _ : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let _ : TopologicalSpace.SeparableSpace (PParabolic.FunctionSpaces.ZeroTraceClass p hD) := inferInstance
  let _ : TopologicalSpace.SeparableSpace (PParabolic.FunctionSpaces.ValueLp D) := PParabolic.FunctionSpaces.Internal.separableSpace_valueLp D
  let _ : TopologicalSpace.SeparableSpace (PParabolic.FunctionSpaces.ZeroTraceClass p hD × PParabolic.FunctionSpaces.ValueLp D) := inferInstance
  let _ : TopologicalSpace.SeparableSpace
      (WithLp 1 (PParabolic.FunctionSpaces.ZeroTraceClass p hD × PParabolic.FunctionSpaces.ValueLp D)) := inferInstance
  let _ : NormedSpace ℝ (PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD) := Submodule.normedSpace _
  let e : PParabolic.FunctionSpaces.ZeroTraceClass p hD ≃ₗᵢ[ℝ] PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD :=
    { toFun := fun z => ⟨PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD z, z.property⟩
      invFun := fun z => ⟨z.val.val,z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := fun _ => rfl }
  let _ : SecondCountableTopology (PParabolic.FunctionSpaces.ZeroTraceClass p hD) :=
    Homeomorph.secondCountableTopology e.toHomeomorph
  let _ : SecondCountableTopology (PParabolic.FunctionSpaces.ZeroTraceClass p hD × PParabolic.FunctionSpaces.ValueLp D) := inferInstance
  let _ : SecondCountableTopology
      (WithLp 1 (PParabolic.FunctionSpaces.ZeroTraceClass p hD × PParabolic.FunctionSpaces.ValueLp D)) := inferInstance
  let _ : BorelSpace (PParabolic.MixedGraph p hD) :=
    (MeasurableEmbedding.subtype_coe
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_isClosed p hD).measurableSet).borelSpace
        (show Topology.IsInducing (Subtype.val : PParabolic.MixedGraph p hD →
          WithLp 1 (PParabolic.FunctionSpaces.ZeroTraceClass p hD × PParabolic.FunctionSpaces.ValueLp D)) from ⟨rfl⟩)
  let _ : TopologicalSpace.SeparableSpace (PParabolic.MixedGraph p hD) :=
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd11_graph_space hn p hD hDb).2.1
  let _ : SecondCountableTopology (PParabolic.MixedGraph p hD) := inferInstance
  let zsub : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.ZeroTraceClass p hD := fun t => e.symm ⟨P t, hzero t⟩
  have hzsubA : AEMeasurable zsub (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    have hcod : AEMeasurable
        (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => ⟨P t, hzero t⟩ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := hP.1.aemeasurable.subtype_mk (hfs := fun t => hzero t)
    exact e.symm.continuous.measurable.comp_aemeasurable hcod
  have hzsubSm : AEStronglyMeasurable zsub (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    hzsubA.aestronglyMeasurable
  have hgraph (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      (WithLp.toLp 1 (zsub t, Q t) :
        WithLp 1 (PParabolic.FunctionSpaces.ZeroTraceClass p hD × PParabolic.FunctionSpaces.ValueLp D)) ∈ PParabolic.MixedGraph p hD := by
    change ((zsub t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (Q t : PParabolic.Space n → ℝ)
    exact hvalue t
  let raw : PParabolic.FunctionSpaces.Evolution.Time a b → WithLp 1 (PParabolic.FunctionSpaces.ZeroTraceClass p hD × PParabolic.FunctionSpaces.ValueLp D) :=
    fun t => WithLp.toLp 1 (zsub t, Q t)
  let w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD :=
    Set.codRestrict raw (PParabolic.MixedGraph p hD) hgraph
  have hrawsm : AEStronglyMeasurable raw (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    have hpair := hzsubSm.prodMk hQ.1
    have hcont : Continuous (fun z : PParabolic.FunctionSpaces.ZeroTraceClass p hD × PParabolic.FunctionSpaces.ValueLp D => WithLp.toLp 1 z) := by
      fun_prop
    exact hcont.comp_aestronglyMeasurable hpair
  have hwsm : AEStronglyMeasurable w (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    have hcod : AEMeasurable w (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
      hrawsm.aemeasurable.subtype_mk (hfs := hgraph)
    exact hcod.aestronglyMeasurable
  have hnorm (t : PParabolic.FunctionSpaces.Evolution.Time a b) : ‖w t‖ = ‖P t‖ + ‖Q t‖ := by
    rw [PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm p hD]
    change ‖e.symm ⟨P t, hzero t⟩‖ + ‖Q t‖ = ‖P t‖ + ‖Q t‖
    rw [e.symm.norm_map]
    rfl
  have hmajor : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => ‖P t‖ + ‖Q t‖) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    hP.norm.add hQ.norm
  have hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := hmajor.of_le hwsm
    (Filter.Eventually.of_forall fun t => by rw [hnorm]; exact le_abs_self _)
  exact ⟨w, hw, hwsm, (fun _ => rfl), (fun _ => rfl), hnorm⟩

/-- Almost-everywhere matching source classes have a mixed-graph representative
with the same Sobolev and L² values on the original time measure. -/
private theorem source_matching_ae_paths_graph
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a b : ℝ}
    (P : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD) (Q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.ValueLp D)
    (hP : MemLp P p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (hQ : MemLp Q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hzero : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, P t ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD)
    (hvalue : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((P t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] Q t) :
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      AEStronglyMeasurable w (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (w t).val.fst.val = (P t).val ∧ PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) = Q t) := by
  classical
  let good : Set (PParabolic.FunctionSpaces.Evolution.Time a b) := {t | P t ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD ∧
    ((P t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] Q t}
  have hgood : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, t ∈ good := hzero.and hvalue
  let P' : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD := good.indicator P
  let Q' : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.ValueLp D := good.indicator Q
  have hPae : P' =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] P := by
    filter_upwards [hgood] with t ht
    exact Set.indicator_of_mem ht _
  have hQae : Q' =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] Q := by
    filter_upwards [hgood] with t ht
    exact Set.indicator_of_mem ht _
  have hP' : MemLp P' p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := (memLp_congr_ae hPae).mpr hP
  have hQ' : MemLp Q' p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := (memLp_congr_ae hQae).mpr hQ
  have hz' (t : PParabolic.FunctionSpaces.Evolution.Time a b) : P' t ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD := by
    by_cases ht : t ∈ good
    · rw [show P' t = P t from Set.indicator_of_mem ht _]
      exact ht.1
    · rw [show P' t = 0 from Set.indicator_of_notMem ht _]
      exact (PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD).zero_mem
  have hv' (t : PParabolic.FunctionSpaces.Evolution.Time a b) : ((P' t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] Q' t := by
    by_cases ht : t ∈ good
    · rw [show P' t = P t from Set.indicator_of_mem ht _,
        show Q' t = Q t from Set.indicator_of_mem ht _]
      exact ht.2
    · rw [show P' t = 0 from Set.indicator_of_notMem ht _,
        show Q' t = 0 from Set.indicator_of_notMem ht _]
      filter_upwards [Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D),
        Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hy
      change ((0 : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) : PParabolic.Space n → ℝ) x =
        ((0 : Lp ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)) : PParabolic.Space n → ℝ) x
      rw [hx, hy]
  obtain ⟨w,hw,hwsm,hwp,hwq,_⟩ :=
    source_matching_paths_graph hn p hD hDb P' Q' hP' hQ' hz' hv'
  refine ⟨w,hw,hwsm,?_⟩
  filter_upwards [hPae,hQae] with t htP htQ
  exact ⟨(hwp t).trans (congrArg Subtype.val htP), (hwq t).trans htQ⟩

private theorem source_positivePartSobolev_norm_le
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (z : PParabolic.Sobolev p hD) :
    ‖PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass z‖ ≤ ‖z‖ := by
  have hv : ‖(PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass z).val.fst‖ ≤ ‖z.val.fst‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae z] with x hx
    rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  rw [PParabolic.Sobolev.norm_eq, PParabolic.Sobolev.norm_eq]
  exact Real.rpow_le_rpow
    (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _))
    (add_le_add (Real.rpow_le_rpow (norm_nonneg _) hv p.pos.le)
      (Real.rpow_le_rpow (norm_nonneg _)
        (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_norm_le z) p.pos.le))
    (one_div_pos.mpr p.pos).le

/-- The positive part of matching Sobolev and continuous L² source paths is
strongly measurable in the mixed graph and belongs to source time Lᵖ. -/
private theorem source_positivePart_ae_graph
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a b : ℝ}
    (Z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD) (hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hvalue : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((Z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (U.interior t : PParabolic.Space n → ℝ))
    (hzero : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (Z t) ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD) :
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      AEStronglyMeasurable w (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (w t).val.fst.val = (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (Z t)).val ∧
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) = Lp.posPart (U.interior t)) := by
  let P : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD := fun t =>
    PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (Z t)
  let Q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.ValueLp D := fun t => Lp.posPart (U.interior t)
  have hPsm : AEStronglyMeasurable P (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    PParabolic.FunctionSpaces.Internal.Replacement.Order.continuous_positivePartClass.comp_aestronglyMeasurable hZ.1
  have hP : MemLp P p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := hZ.of_le hPsm
    (Filter.Eventually.of_forall fun t => source_positivePartSobolev_norm_le p hD (Z t))
  have hUsm : AEStronglyMeasurable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => U.interior t) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    U.continuous_interior.aestronglyMeasurable
  have hUbound : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a b ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ‖U.interior t‖ ≤ ‖U‖ := by
    filter_upwards with t
    exact ContinuousMap.norm_coe_le_norm U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hU : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => U.interior t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    MemLp.of_bound hUsm ‖U‖ hUbound
  have hQsm : AEStronglyMeasurable Q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    Lp.continuous_posPart.comp_aestronglyMeasurable hUsm
  have hQ : MemLp Q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := hU.of_le hQsm
    (Filter.Eventually.of_forall fun t => by
      change ‖LipschitzWith.compLp MeasureTheory.Lp.lipschitzWith_pos_part
        (max_eq_right le_rfl) (U.interior t)‖ ≤ ‖U.interior t‖
      simpa using LipschitzWith.norm_compLp_le
        MeasureTheory.Lp.lipschitzWith_pos_part (max_eq_right le_rfl) (U.interior t))
  have hPQ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((P t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] Q t := by
    filter_upwards [hvalue] with t ht
    filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (Z t),
      Lp.coeFn_posPart (U.interior t), ht] with x hp hq hz
    rw [hp, hq, hz]
  exact source_matching_ae_paths_graph hn p hD hDb P Q hP hQ hzero hPQ

/-- A continuous boundary-nonpositive Sobolev lift has a zero-trace positive
part after addition to the original zero-trace graph path, for almost every
source time. This includes the empty bounded-open set. -/
private theorem source_continuousLift_positivePart_zeroTrace_ae
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a b : ℝ}
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (ℓ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD) (F : PParabolic.Space n × ℝ → ℝ)
    (hFcont : ContinuousOn F (closure D ×ˢ Icc a b))
    (hFval : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((ℓ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F (x,t.val)))
    (hboundary : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ∀ x ∈ frontier D, F (x,t.val) ≤ 0) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) + ℓ t) ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD := by
  by_cases hne : D.Nonempty
  · have hfront := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_frontier_nonempty_of_bounded_open hn hDb hne
    filter_upwards [hFval] with t ht
    have hslice : ContinuousOn (fun x : PParabolic.Space n => F (x,t.val)) (closure D) := by
      apply hFcont.comp (continuous_id.prodMk continuous_const).continuousOn
      intro x hx
      exact ⟨hx, t.property.1.le, t.property.2.le⟩
    have hv : PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD := by
      change (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t)).val ∈ PParabolic.FunctionSpaces.zeroTraceGraph p hD
      exact (u t).val.fst.property
    obtain ⟨_vₘ,_,_,_,_,_,hzero⟩ := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_lateralPositivePart_admissible
      p hD hDb hfront (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t)) (ℓ t) hv
      (fun x => F (x,t.val)) hslice ht.symm
      (fun x hx => hboundary (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x hx)
    exact hzero
  · have hDempty : D = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    filter_upwards with t
    have hz : PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) + ℓ t) = 0 := by
      apply PParabolic.Sobolev.value_injective p hD
      apply Lp.ext
      simp [PParabolic.FunctionSpaces.spatialMeasure, hDempty]
      exact Filter.eventually_bot
    rw [hz]
    exact (PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD).zero_mem

/-- The source difference with a continuous ordered lift has a strongly
measurable positive-part mixed-graph path with its actual Sobolev gradient
and its actual L² positive part. -/
private theorem source_continuousLift_positivePart_graph
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a b : ℝ}
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (ℓ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD) (hℓ : MemLp ℓ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (F : PParabolic.Space n × ℝ → ℝ) (hFcont : ContinuousOn F (closure D ×ˢ Icc a b))
    (hFval : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((ℓ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F (x,t.val)))
    (hboundary : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ∀ x ∈ frontier D, F (x,t.val) ≤ 0)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hsource : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) + ℓ t).val.fst : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (U.interior t : PParabolic.Space n → ℝ)) :
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      AEStronglyMeasurable w (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (w t).val.fst.val =
          (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
            (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) + ℓ t)).val ∧
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) = Lp.posPart (U.interior t)) := by
  let Z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD := fun t =>
    PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) + ℓ t
  have hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD).comp_memLp' hu).add hℓ
  have hzero : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (Z t) ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD :=
    source_continuousLift_positivePart_zeroTrace_ae hn p hD hDb u ℓ F hFcont hFval hboundary
  exact source_positivePart_ae_graph hn p hD hDb Z hZ U hsource hzero

private def source_unshiftClosedPath {n : ℕ} {D : Set (PParabolic.Space n)}
    (a : ℝ) {H : ℝ} (U : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H)) : PParabolic.FunctionSpaces.Evolution.HPath D 0 H :=
  ⟨fun t => U (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a t),
    U.continuous.comp ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩

private theorem source_shiftTime_memLp {X : Type*} [NormedAddCommGroup X]
    (a : ℝ) {H : ℝ} {q : ℝ≥0∞} {f : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → X}
    (hf : MemLp f q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H))) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 H => f (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)) q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H) := by
  have hmp : MeasurePreserving (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime (H := H) a)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H) (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) :=
    ⟨(PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_shiftTime a).measurable, PParabolic.Equation.Internal.Reception.TimeTranslation.map_shiftTime a⟩
  change MemLp (f ∘ PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a) q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H)
  exact hf.comp_measurePreserving hmp

private theorem source_shiftTime_positivePart
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (a : ℝ) {H : ℝ} (U : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H))
    (w : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.MixedGraph p hD)
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) = Lp.posPart (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H,
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)) =
        Lp.posPart (source_unshiftClosedPath a U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
  have hmp : MeasurePreserving (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime (H := H) a)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H) (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) :=
    ⟨(PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_shiftTime a).measurable, PParabolic.Equation.Internal.Reception.TimeTranslation.map_shiftTime a⟩
  filter_upwards [hmp.quasiMeasurePreserving.ae hshared] with t ht
  have htime : PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t) = PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
    apply Subtype.ext
    rfl
  change PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)) =
    Lp.posPart (U (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
  rw [← htime]
  exact ht

private theorem source_shiftTime_dualIncrement
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (a : ℝ) {H : ℝ} (hH : 0 < H) (U : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H))
    {d : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)))
    (hweak : HasSourceMixedDistributionalTimeDerivative p hD U d) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 H, s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (source_unshiftClosedPath a U t) -
          PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (source_unshiftClosedPath a U s)) v =
          ∫ τ, d (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a τ) v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  intro s t hst v
  have hst' : (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a s).val ≤ (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a t).val := by
    change a + s.val ≤ a + t.val
    simpa only [add_comm] using add_le_add_left hst a
  have hi := sourceMixed_dual_increment p hD (lt_add_of_pos_right a hH)
    U hd hweak (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a s) (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a t) hst' v
  have hshift := PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_orderedLift_shiftSliceIntegral (fun τ => d τ v) s t hst
  change inner ℝ (U (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a t)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) -
    inner ℝ (U (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a s)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) = _
  exact hi.trans hshift

private theorem source_shiftTime_scalarEndpoint_back
    (a : ℝ) {H : ℝ} (E : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H) → ℝ)
    (g : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → ℝ)
    (hchain : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 H, s.val ≤ t.val →
      E (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a t) - E (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a s) =
        ∫ τ, g (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H), s.val ≤ t.val →
      E t - E s = ∫ τ, g τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  intro s t hst
  let s0 : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 H := PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftClosedTime a s
  let t0 : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 H := PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftClosedTime a t
  have hst0 : s0.val ≤ t0.val := sub_le_sub_right hst a
  have hs : PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a s0 = s := by
    apply Subtype.ext
    change a + (s.val - a) = s.val
    ring
  have ht : PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a t0 = t := by
    apply Subtype.ext
    change a + (t.val - a) = t.val
    ring
  have hshift := PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_orderedLift_shiftSliceIntegral g s0 t0 hst0
  rw [hs, ht] at hshift
  have h := hchain s0 t0 hst0
  rw [hs, ht, ← hshift] at h
  exact h

/-- The convex endpoint chain on a translated source interval for a continuous
lift with its actual source-graph dual derivative. -/
private theorem source_continuousLift_endpoint_chain_shifted
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (a : ℝ) {H : ℝ} (hH : 0 < H) (U : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H))
    {d : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)))
    (hweak : (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a (a+H) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), (d) t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), inner ℝ ((U) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H))))
    {w : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.MixedGraph p hD}
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)))
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) = Lp.posPart (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H), s.val ≤ t.val →
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U t) 0 -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U s) 0 =
          ∫ τ, d τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hd0 := source_shiftTime_memLp a hd
  have hw0 := source_shiftTime_memLp a hw
  have hshared0 := source_shiftTime_positivePart p hD a U w hshared
  have hinc0 := source_shiftTime_dualIncrement p hD a hH U hd hweak
  have hchain := PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceOrderedLift_endpoint_identity_zero hD hH
    (source_unshiftClosedPath a U) hd0 hinc0 hw0 hshared0
  apply source_shiftTime_scalarEndpoint_back a
    (fun t => PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U t) 0) (fun t => d t (w t))
  intro s t hst
  exact hchain s t hst

/-- The continuous-lift chain on the original arbitrary bounded time interval. -/
private theorem source_continuousLift_endpoint_chain
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} (hab : a < b) (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    {d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweak : (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (d) t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ ((U) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)))
    {w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD} (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) = Lp.posPart (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U t) 0 -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U s) 0 =
          ∫ τ, d τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hH : 0 < b-a := sub_pos.mpr hab
  have heq : a + (b-a) = b := by ring
  revert U d w
  rw [← heq]
  intro U d hd hweak w hw hshared
  exact source_continuousLift_endpoint_chain_shifted p hD a hH U hd hweak hw hshared

/-- A continuous ordered Sobolev lift gives one source positive-part graph
path and the endpoint chain for that same path. -/
private theorem source_continuousLift_graph_chain
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a b : ℝ} (hab : a < b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (ℓ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD) (hℓ : MemLp ℓ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (F : PParabolic.Space n × ℝ → ℝ) (hFcont : ContinuousOn F (closure D ×ˢ Icc a b))
    (hFval : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((ℓ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F (x,t.val)))
    (hboundary : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ∀ x ∈ frontier D, F (x,t.val) ≤ 0)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hsource : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) + ℓ t).val.fst : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (U.interior t : PParabolic.Space n → ℝ))
    {d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweak : (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (d) t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ ((U) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))) :
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      AEStronglyMeasurable w (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (w t).val.fst.val =
          (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
            (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) + ℓ t)).val ∧
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) = Lp.posPart (U.interior t)) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U t) 0 -
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U s) 0 =
            ∫ τ, d τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  have hresult := @source_continuousLift_positivePart_graph
    n hn p D hD hDb a b u hu ℓ hℓ F hFcont hFval hboundary U hsource
  obtain ⟨w,hw,hsm,hrep⟩ := hresult
  have hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) = Lp.posPart (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) :=
    hrep.mono (fun _ ht => ht.2)
  exact ⟨w, hw, hsm, hrep, source_continuousLift_endpoint_chain p hD hab U hd hweak hw hshared⟩

private theorem source_timeSlice_indicator_integral {a b : ℝ}
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) (g : PParabolic.FunctionSpaces.Evolution.Time a b → ℝ) :
    (∫ τ : PParabolic.FunctionSpaces.Evolution.Time a b, (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator g τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ τ, g τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  change (∫ τ : PParabolic.FunctionSpaces.Evolution.Time a b, (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator g τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
    ∫ τ in PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t, g τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b
  exact integral_indicator (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice s t)

private theorem source_cutoff_dualSum_integral
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b)
    (d e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) :
    (∫ τ : PParabolic.FunctionSpaces.Evolution.Time a b, d τ ((PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator w τ) +
        e τ ((PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator w τ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ τ, d τ (w τ) + e τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  calc
    _ = ∫ τ : PParabolic.FunctionSpaces.Evolution.Time a b, (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator
        (fun τ => d τ (w τ) + e τ (w τ)) τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
      apply integral_congr_ae
      filter_upwards with τ
      by_cases hτ : τ ∈ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t
      · simp only [Set.indicator_of_mem hτ]
      · simp only [Set.indicator_of_notMem hτ, map_zero, add_zero]
    _ = _ := source_timeSlice_indicator_integral s t _

private theorem source_cutoff_flux_integral
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b)
    (G : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Space n → PParabolic.HilbertVec n)
    (w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) :
    (∫ τ : PParabolic.FunctionSpaces.Evolution.Time a b, (∫ x, inner ℝ (G τ x)
      (((PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator w τ).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ τ, (∫ x, inner ℝ (G τ x) ((w τ).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  calc
    _ = ∫ τ : PParabolic.FunctionSpaces.Evolution.Time a b, (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator
        (fun τ => ∫ x, inner ℝ (G τ x) ((w τ).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
          τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
      apply integral_congr_ae
      filter_upwards with τ
      by_cases hτ : τ ∈ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t
      · simp only [Set.indicator_of_mem hτ]
      · rw [Set.indicator_of_notMem hτ, Set.indicator_of_notMem hτ]
        apply integral_eq_zero_of_ae
        filter_upwards [Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
        change inner ℝ (G τ x) ((0 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) x) = 0
        rw [hx]
        exact inner_zero_right _
    _ = _ := source_timeSlice_indicator_integral s t _

/-- Testing the two source graph-energy inequalities by the same nonnegative
path cut off at each source time gives the two literal slice inequalities. -/
private theorem source_graphEnergy_cutoff_inequalities
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} (hab : a < b)
    (d₁ e₁ d₂ e₂ : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (G₁ G₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Space n → PParabolic.HilbertVec n)
    (hsub : PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySubsolution p hD a b d₁ e₁ G₁)
    (hsuper : PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySupersolution p hD a b d₂ e₂ G₂)
    (w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hnonneg : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ (w τ).val.snd x) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      ((∫ τ, d₁ τ (w τ) + e₁ τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) +
        (∫ τ, ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G₁ τ x)) ((w τ).val.fst.val.snd x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) ≤ 0) ∧
      (0 ≤ (∫ τ, d₂ τ (w τ) + e₂ τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) +
        (∫ τ, ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G₂ τ x)) ((w τ).val.fst.val.snd x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t)) := by
  intro t
  let cut := (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hab) t).indicator w
  have hc := source_graph_timeCutoff_admissible p hD hab w hw hnonneg t
  have h₁ := hsub cut hc.1 hc.2
  have h₂ := hsuper cut hc.1 hc.2
  change (∫ τ : PParabolic.FunctionSpaces.Evolution.Time a b, d₁ τ (cut τ) + e₁ τ (cut τ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
    (∫ τ : PParabolic.FunctionSpaces.Evolution.Time a b, ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G₁ τ x))
      ((cut τ).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ 0 at h₁
  change 0 ≤ (∫ τ : PParabolic.FunctionSpaces.Evolution.Time a b, d₂ τ (cut τ) + e₂ τ (cut τ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
    (∫ τ : PParabolic.FunctionSpaces.Evolution.Time a b, ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G₂ τ x))
      ((cut τ).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) at h₂
  dsimp only [cut] at h₁ h₂
  rw [source_cutoff_dualSum_integral, source_cutoff_flux_integral] at h₁ h₂
  exact ⟨h₁,h₂⟩

private theorem source_integrable_time_mul_continuous {a b : ℝ}
    {f : PParabolic.FunctionSpaces.Evolution.Time a b → ℝ} (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable (fun t => f t * φ t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn
  exact hf.mul_bdd (hφ.comp continuous_subtype_val).aestronglyMeasurable
    (Eventually.of_forall fun t => hC t.val ⟨t.property.1.le, t.property.2.le⟩)

private theorem source_mixed_dual_test_integrable
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (v : PParabolic.MixedGraph p hD)
    (φ : ℝ → ℝ) (hφ : Continuous φ) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => d t v * φ t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
  source_integrable_time_mul_continuous
    (PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hd (memLp_const v)) hφ

private theorem source_mixed_path_test_integrable
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a b) (v : PParabolic.MixedGraph p hD)
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => inner ℝ (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * ψ t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
  PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeMeasure_of_continuous_closed
    (fun t => inner ℝ (U t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * ψ t.val)
    ((U.continuous.inner continuous_const).mul (hψ.comp continuous_subtype_val))

private theorem source_scalar_integral_add {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g h k : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) (hk : Integrable k μ)
    (h₁ : ∫ x, f x ∂μ = -(∫ x, h x ∂μ))
    (h₂ : ∫ x, g x ∂μ = -(∫ x, k x ∂μ)) :
    (∫ x, f x + g x ∂μ) = -(∫ x, h x + k x ∂μ) := by
  rw [integral_add hf hg, integral_add hh hk, h₁, h₂]
  ring

private theorem source_scalar_integral_sub {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g h k : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) (hk : Integrable k μ)
    (h₁ : ∫ x, f x ∂μ = -(∫ x, h x ∂μ))
    (h₂ : ∫ x, g x ∂μ = -(∫ x, k x ∂μ)) :
    (∫ x, f x - g x ∂μ) = -(∫ x, h x - k x ∂μ) := by
  rw [integral_sub hf hg, integral_sub hh hk, h₁, h₂]
  ring

/-- The mixed-graph derivative of a sum is the sum of the original dual
derivatives, with both original L² paths retained. -/
private theorem sourceMixed_derivative_add
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (U V : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (d e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (he : MemLp e p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hU : (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (d) t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ ((U) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)))
    (hV : (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (e) t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ ((V) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))) :
    (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ((fun t => d t + e t)) t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (((U+V)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) := by
  intro v φ hφ hc hs
  have hjd := source_mixed_dual_test_integrable p hD d hd v φ hφ.continuous
  have hje := source_mixed_dual_test_integrable p hD e he v φ hφ.continuous
  have hiU := source_mixed_path_test_integrable p hD U v (deriv φ)
    (hφ.continuous_deriv (by norm_num))
  have hiV := source_mixed_path_test_integrable p hD V v (deriv φ)
    (hφ.continuous_deriv (by norm_num))
  have hsum := source_scalar_integral_add hjd hje hiU hiV
    (hU v φ hφ hc hs) (hV v φ hφ hc hs)
  simpa only [ContinuousMap.add_apply, add_apply, inner_add_left, add_mul] using hsum

/-- The mixed-graph derivative of a difference is the difference of the
original dual derivatives. -/
private theorem sourceMixed_derivative_sub
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (U V : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (d e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (he : MemLp e p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hU : (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (d) t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ ((U) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)))
    (hV : (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (e) t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ ((V) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))) :
    (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ((fun t => d t - e t)) t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (((U-V)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) := by
  intro v φ hφ hc hs
  have hjd := source_mixed_dual_test_integrable p hD d hd v φ hφ.continuous
  have hje := source_mixed_dual_test_integrable p hD e he v φ hφ.continuous
  have hiU := source_mixed_path_test_integrable p hD U v (deriv φ)
    (hφ.continuous_deriv (by norm_num))
  have hiV := source_mixed_path_test_integrable p hD V v (deriv φ)
    (hφ.continuous_deriv (by norm_num))
  have hdiff := source_scalar_integral_sub hjd hje hiU hiV
    (hU v φ hφ hc hs) (hV v φ hφ hc hs)
  simpa only [ContinuousMap.sub_apply, sub_apply, inner_sub_left, sub_mul] using hdiff

/-- The source Sobolev gradient and any source-graph test have an integrable
time profile of spatial p-flux pairings. -/
private theorem source_graph_fluxPairing_integrable
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD) (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => ∫ x,
      inner ℝ (PParabolic.Equation.pFlux p ((u t).val.snd x)) ((w t).val.fst.val.snd x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  let W : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD := fun t => PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (w t)
  have hW : MemLp W p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD).comp_memLp' hw
  obtain ⟨_U,Gu,_hU,_hGu,hUsec,hUmom⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_fullSobolev_joint_representatives p hD a b u hu.1
  obtain ⟨_V,Gw,_hV,_hGw,hWsec,hWmom⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_fullSobolev_joint_representatives p hD a b W hW.1
  obtain ⟨_,hGu,_,_⟩ := (hUmom p.q p.q_lt_top.ne hu).2.2 rfl
  obtain ⟨_,hGw,_,_⟩ := (hWmom p.q p.q_lt_top.ne hW).2.2 rfl
  have hprod := PParabolic.Equation.Internal.integrable_pFlux_inner p hGu hGw
  have htime : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => ∫ x,
      inner ℝ (PParabolic.Equation.pFlux p (Gu (x,t))) (Gw (x,t)) ∂PParabolic.FunctionSpaces.spatialMeasure D)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := hprod.integral_prod_right
  have heq : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => ∫ x,
      inner ℝ (PParabolic.Equation.pFlux p ((u t).val.snd x)) ((w t).val.fst.val.snd x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b]
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => ∫ x,
        inner ℝ (PParabolic.Equation.pFlux p (Gu (x,t))) (Gw (x,t)) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [hUsec,hWsec] with t htU htW
    apply integral_congr_ae
    filter_upwards [htU.2.1,htW.2.1] with x hux hwx
    change (W t).val.snd x = Gw (x,t) at hwx
    change inner ℝ (PParabolic.Equation.pFlux p ((u t).val.snd x)) ((W t).val.snd x) = _
    rw [hux,hwx]
  exact htime.congr heq.symm

/-- The literal positive-part gradient makes the source flux difference
nonnegative, both pointwise in time and after integration on every slice. -/
private theorem source_graph_positivePart_flux_order
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (u v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hgrad : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (w τ).val.fst.val = (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (u τ-v τ)).val) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (∫ τ, ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((v τ).val.snd x)) ((w τ).val.fst.val.snd x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ≤
      (∫ τ, ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((u τ).val.snd x)) ((w τ).val.fst.val.snd x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      (∫ τ, ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((u τ).val.snd x) - PParabolic.Equation.pFlux p ((v τ).val.snd x))
          ((w τ).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
        (∫ τ, ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((u τ).val.snd x)) ((w τ).val.fst.val.snd x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) -
        (∫ τ, ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((v τ).val.snd x)) ((w τ).val.fst.val.snd x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      0 ≤ ∫ τ, ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((u τ).val.snd x) - PParabolic.Equation.pFlux p ((v τ).val.snd x))
          ((w τ).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hiu := source_graph_fluxPairing_integrable p hD u hu w hw
  have hiv := source_graph_fluxPairing_integrable p hD v hv w hw
  have hpoint : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((v τ).val.snd x)) ((w τ).val.fst.val.snd x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((u τ).val.snd x)) ((w τ).val.fst.val.snd x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [hgrad] with τ hτ
    have hg : (((u τ-v τ).val.snd : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
        PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => (u τ).val.snd x - (v τ).val.snd x := by
      exact Lp.coeFn_sub (u τ).val.snd (v τ).val.snd
    have hp := source_flux_positivePart_gradient_nonneg p hD (u τ-v τ)
      (fun x => (u τ).val.snd x) (fun x => (v τ).val.snd x) hg
    have heq : (w τ).val.fst.val.snd =
        (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (u τ-v τ)).val.snd :=
      congrArg (fun z : PParabolic.FunctionSpaces.SobolevLpPair p D => z.snd) hτ
    have hiu' := PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (u τ).val.snd)
      (Lp.memLp (w τ).val.fst.val.snd)
    have hiv' := PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (v τ).val.snd)
      (Lp.memLp (w τ).val.fst.val.snd)
    apply integral_mono_ae hiv' hiu'
    filter_upwards [hp] with x hx
    rw [← heq, inner_sub_left] at hx
    linarith
  intro s t
  have hrestrict : PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure a b := Measure.restrict_le_self
  have horder : (∫ τ, ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((v τ).val.snd x))
      ((w τ).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ≤
      (∫ τ, ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((u τ).val.snd x))
        ((w τ).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) :=
    integral_mono_ae (hiv.mono_measure hrestrict) (hiu.mono_measure hrestrict)
      (hpoint.filter_mono (ae_mono hrestrict))
  have hdiff : (∫ τ, ∫ x,
      inner ℝ (PParabolic.Equation.pFlux p ((u τ).val.snd x) - PParabolic.Equation.pFlux p ((v τ).val.snd x))
        ((w τ).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
      (∫ τ, ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((u τ).val.snd x)) ((w τ).val.fst.val.snd x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) -
      (∫ τ, ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((v τ).val.snd x)) ((w τ).val.fst.val.snd x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
    rw [← integral_sub (hiu.mono_measure hrestrict) (hiv.mono_measure hrestrict)]
    apply integral_congr_ae
    filter_upwards with τ
    have hiu' := PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (u τ).val.snd)
      (Lp.memLp (w τ).val.fst.val.snd)
    have hiv' := PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (v τ).val.snd)
      (Lp.memLp (w τ).val.fst.val.snd)
    rw [← integral_sub hiu' hiv']
    apply integral_congr_ae
    filter_upwards with x
    exact inner_sub_left _ _ _
  refine ⟨horder, hdiff, ?_⟩
  rw [hdiff]
  exact sub_nonneg.mpr horder

private theorem source_positivePart_graph_nonnegative
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a b) (w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) = Lp.posPart (U.interior t)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (w t).val.snd x := by
  filter_upwards [hshared] with t ht
  filter_upwards [Lp.coeFn_posPart (U.interior t)] with x hx
  change 0 ≤ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) : PParabolic.FunctionSpaces.ValueLp D) x
  rw [ht,hx]
  exact le_max_right _ _

private theorem source_dualSum_slice_sub
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (d₁ e₁ d₂ e₂ : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hd₁ : MemLp d₁ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (he₁ : MemLp e₁ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd₂ : MemLp d₂ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (he₂ : MemLp e₂ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) :
    (∫ τ, ((d₁ τ + e₁ τ) - (d₂ τ + e₂ τ)) (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
      (∫ τ, d₁ τ (w τ) + e₁ τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) -
      (∫ τ, d₂ τ (w τ) + e₂ τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  have h₁ : Integrable (fun τ => d₁ τ (w τ) + e₁ τ (w τ)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    (PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hd₁ hw).add
      (PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p he₁ hw)
  have h₂ : Integrable (fun τ => d₂ τ (w τ) + e₂ τ (w τ)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    (PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hd₂ hw).add
      (PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p he₂ hw)
  have hrestrict : PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure a b := Measure.restrict_le_self
  change (∫ τ, (d₁ τ (w τ) + e₁ τ (w τ)) - (d₂ τ (w τ) + e₂ τ (w τ))
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) = _
  exact integral_sub (h₁.mono_measure hrestrict) (h₂.mono_measure hrestrict)

private theorem source_positivePart_energy_zero_of_order
    {n : ℕ} {D : Set (PParabolic.Space n)} (U V : PParabolic.FunctionSpaces.ValueLp D)
    (horder : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, U x ≤ V x) :
    PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U-V) 0 = 0 := by
  apply (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mpr
  filter_upwards [horder,Lp.coeFn_sub U V,Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hs hz
  rw [hs,Pi.sub_apply,hz]
  exact sub_nonpos.mpr hx

private theorem source_positivePart_energy_zero_consequences
    {n : ℕ} {D : Set (PParabolic.Space n)} (U V : PParabolic.FunctionSpaces.ValueLp D)
    (hzero : PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U-V) 0 = 0) :
    ‖Lp.posPart (U-V)‖ = 0 ∧ ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, U x ≤ V x := by
  have hn : ‖Lp.posPart (U-V)‖ = 0 := by
    have he := hzero
    rw [PParabolic.Analysis.Internal.Analysis.positivePartEnergy,sub_zero] at he
    exact (sq_eq_zero_iff).mp ((mul_eq_zero.mp he).resolve_left (by norm_num))
  refine ⟨hn,?_⟩
  have ho := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mp hzero
  filter_upwards [ho,Lp.coeFn_sub U V,Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hs hz
  rw [hs,Pi.sub_apply,hz] at hx
  exact sub_nonpos.mp hx

private theorem source_energy_sandwich_zero (E A₁ A₂ B₁ B₂ : ℝ)
    (hE : 0 ≤ E) (hchain : E = A₁-A₂) (hsub : A₁+B₁ ≤ 0)
    (hsuper : 0 ≤ A₂+B₂) (hflux : B₂ ≤ B₁) : E = 0 := by
  linarith only [hE,hchain,hsub,hsuper,hflux]

private theorem source_scalar_chain_from_initial {a b : ℝ} (hab : a < b)
    (E : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → ℝ) (g : PParabolic.FunctionSpaces.Evolution.Time a b → ℝ)
    (hzero : E (PParabolic.FunctionSpaces.Evolution.initialTime hab) = 0)
    (hchain : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
      E t - E s = ∫ τ, g τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) : E t = ∫ τ, g τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t := by
  have h := hchain (PParabolic.FunctionSpaces.Evolution.initialTime hab) t t.property.1
  simpa only [hzero,sub_zero] using h

private theorem source_graphEnergy_order_of_chain
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ} (hab : a < b)
    (U V : PParabolic.FunctionSpaces.Evolution.HPath D a b) (u v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (d₁ e₁ d₂ e₂ : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hd₁ : MemLp d₁ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (he₁ : MemLp e₁ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd₂ : MemLp d₂ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (he₂ : MemLp e₂ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hsub : PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySubsolution p hD a b d₁ e₁ (fun t x => (u t).val.snd x))
    (hsuper : PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySupersolution p hD a b d₂ e₂ (fun t x => (v t).val.snd x))
    (w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) = Lp.posPart ((U-V).interior t))
    (hgrad : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (w t).val.fst.val = (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (u t-v t)).val)
    (hchain : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U-V) t) 0 -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U-V) s) 0 =
          ∫ τ, ((d₁ τ+e₁ τ)-(d₂ τ+e₂ τ)) (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    (hinit : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, U (PParabolic.FunctionSpaces.Evolution.initialTime hab) x ≤ V (PParabolic.FunctionSpaces.Evolution.initialTime hab) x) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U-V) t) 0 = 0 ∧
      ‖Lp.posPart ((U-V) t)‖ = 0 ∧ ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, U t x ≤ V t x := by
  have hnonneg := source_positivePart_graph_nonnegative p hD (U-V) w hshared
  have hcut := source_graphEnergy_cutoff_inequalities p hD hab d₁ e₁ d₂ e₂
    (fun t x => (u t).val.snd x) (fun t x => (v t).val.snd x)
    hsub hsuper w hw hnonneg
  have hflux := source_graph_positivePart_flux_order p hD u v hu hv w hw hgrad
  have hzero : PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U-V) (PParabolic.FunctionSpaces.Evolution.initialTime hab)) 0 = 0 := by
    change PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U (PParabolic.FunctionSpaces.Evolution.initialTime hab)-V (PParabolic.FunctionSpaces.Evolution.initialTime hab)) 0 = 0
    exact source_positivePart_energy_zero_of_order _ _ hinit
  intro t
  let A₁ : ℝ := ∫ τ, d₁ τ (w τ) + e₁ τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t
  let A₂ : ℝ := ∫ τ, d₂ τ (w τ) + e₂ τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t
  let B₁ : ℝ := ∫ τ, ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((u τ).val.snd x))
    ((w τ).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t
  let B₂ : ℝ := ∫ τ, ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((v τ).val.snd x))
    ((w τ).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t
  have henergy : PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U-V) t) 0 = A₁-A₂ := by
    have hc := source_scalar_chain_from_initial hab
      (fun t => PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U-V) t) 0)
      (fun τ => ((d₁ τ+e₁ τ)-(d₂ τ+e₂ τ)) (w τ)) hzero hchain t
    have hs := source_dualSum_slice_sub p hD d₁ e₁ d₂ e₂ hd₁ he₁ hd₂ he₂ w hw
      (PParabolic.FunctionSpaces.Evolution.initialTime hab) t
    exact hc.trans hs
  have hEzero : PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U-V) t) 0 = 0 :=
    source_energy_sandwich_zero _ A₁ A₂ B₁ B₂
      (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_nonneg _ _) henergy (hcut t).1 (hcut t).2
      (hflux (PParabolic.FunctionSpaces.Evolution.initialTime hab) t).1
  have hEzero' : PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U t-V t) 0 = 0 := by
    simpa only [ContinuousMap.sub_apply] using hEzero
  obtain ⟨hn,ho⟩ := source_positivePart_energy_zero_consequences (U t) (V t) hEzero'
  refine ⟨hEzero, ?_, ho⟩
  simpa only [ContinuousMap.sub_apply] using hn

private theorem source_lifted_value_match
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (ℓ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD)
    (W L : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hW : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) = W.interior t)
    (hL : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((ℓ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (L.interior t : PParabolic.Space n → ℝ)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) + ℓ t).val.fst : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((W+L).interior t : PParabolic.Space n → ℝ) := by
  filter_upwards [hW,hL] with t htW htL
  have hu : ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t)).val.fst : PParabolic.Space n → ℝ)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (W.interior t : PParabolic.Space n → ℝ) := by
    have hp := (u t).property
    change ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t)).val.fst : PParabolic.Space n → ℝ)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) : PParabolic.Space n → ℝ) at hp
    rw [htW] at hp
    exact hp
  filter_upwards [hu,htL,
    Lp.coeFn_add (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t)).val.fst (ℓ t).val.fst,
    Lp.coeFn_add (W.interior t) (L.interior t)] with x hux hlx hs hH
  change ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t)).val.fst + (ℓ t).val.fst) x =
    (W.interior t + L.interior t : PParabolic.FunctionSpaces.ValueLp D) x
  rw [hs,hH,Pi.add_apply,Pi.add_apply,hux,hlx]

private theorem source_difference_value_match
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (u v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD) (U V : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((u t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (U.interior t : PParabolic.Space n → ℝ))
    (hV : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((v t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (V.interior t : PParabolic.Space n → ℝ)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (((u t-v t).val.fst : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((U-V).interior t : PParabolic.Space n → ℝ) := by
  filter_upwards [hU,hV] with t htU htV
  filter_upwards [htU,htV,Lp.coeFn_sub (u t).val.fst (v t).val.fst,
    Lp.coeFn_sub (U.interior t) (V.interior t)] with x hux hvx hs hH
  change ((u t).val.fst - (v t).val.fst) x = (U.interior t - V.interior t : PParabolic.FunctionSpaces.ValueLp D) x
  rw [hs,hH,Pi.sub_apply,Pi.sub_apply,hux,hvx]

private theorem source_liftDifference_value
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (ℓ₁ ℓ₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD) (F₁ F₂ : PParabolic.Space n × ℝ → ℝ)
    (h₁ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((ℓ₁ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₁ (x,t.val)))
    (h₂ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((ℓ₂ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₂ (x,t.val))) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (((ℓ₁ t-ℓ₂ t).val.fst : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₁ (x,t.val)-F₂ (x,t.val)) := by
  filter_upwards [h₁,h₂] with t ht₁ ht₂
  filter_upwards [ht₁,ht₂,Lp.coeFn_sub (ℓ₁ t).val.fst (ℓ₂ t).val.fst] with x hx₁ hx₂ hs
  change ((ℓ₁ t).val.fst - (ℓ₂ t).val.fst) x = _
  rw [hs,Pi.sub_apply,hx₁,hx₂]

private theorem source_lift_H_value
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (ℓ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD) (F : PParabolic.Space n × ℝ → ℝ) (L : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hF : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((ℓ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F (x,t.val)))
    (hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F (x,t.val))) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((ℓ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (L.interior t : PParabolic.Space n → ℝ) := by
  filter_upwards [hF] with t ht
  exact ht.trans (hL (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).symm

private theorem source_lifted_difference_class
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (w₁ w₂ : PParabolic.MixedGraph p hD) (ℓ₁ ℓ₂ : PParabolic.Sobolev p hD) :
    PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (w₁-w₂) + (ℓ₁-ℓ₂) =
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD w₁ + ℓ₁) -
        (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD w₂ + ℓ₂) := by
  rw [map_sub]
  abel

private theorem source_original_lifts_value_data
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (w₁ w₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (ℓ₁ ℓ₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD)
    (F₁ F₂ : PParabolic.Space n × ℝ → ℝ) (W₁ W₂ L₁ L₂ : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hFv₁ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((ℓ₁ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₁ (x,t.val)))
    (hFv₂ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((ℓ₂ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₂ (x,t.val)))
    (hWv₁ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w₁ t) = W₁.interior t)
    (hWv₂ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w₂ t) = W₂.interior t)
    (hLv₁ : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L₁ t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₁ (x,t.val)))
    (hLv₂ : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L₂ t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₂ (x,t.val)))
    (hboundary : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ∀ x ∈ frontier D, F₁ (x,t.val) ≤ F₂ (x,t.val)) :
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (w₁ t-w₂ t) + (ℓ₁ t-ℓ₂ t)).val.fst : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (((W₁+L₁)-(W₂+L₂)).interior t : PParabolic.Space n → ℝ)) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (((ℓ₁ t-ℓ₂ t).val.fst : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₁ (x,t.val)-F₂ (x,t.val))) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ∀ x ∈ frontier D, F₁ (x,t.val)-F₂ (x,t.val) ≤ 0) := by
  have hℓL₁ := source_lift_H_value p hD ℓ₁ F₁ L₁ hFv₁ hLv₁
  have hℓL₂ := source_lift_H_value p hD ℓ₂ F₂ L₂ hFv₂ hLv₂
  have hS₁ := source_lifted_value_match p hD w₁ ℓ₁ W₁ L₁ hWv₁ hℓL₁
  have hS₂ := source_lifted_value_match p hD w₂ ℓ₂ W₂ L₂ hWv₂ hℓL₂
  have hdiff := source_difference_value_match p hD
    (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (w₁ t)+ℓ₁ t)
    (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (w₂ t)+ℓ₂ t)
    (W₁+L₁) (W₂+L₂) hS₁ hS₂
  refine ⟨?_,source_liftDifference_value p hD ℓ₁ ℓ₂ F₁ F₂ hFv₁ hFv₂,?_⟩
  · filter_upwards [hdiff] with t ht
    rw [source_lifted_difference_class]
    exact ht
  · intro t x hx
    exact sub_nonpos.mpr (hboundary t x hx)

private theorem source_original_lifts_derivative_data
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (W₁ W₂ L₁ L₂ : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (d₁ e₁ d₂ e₂ : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hd₁ : MemLp d₁ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (he₁ : MemLp e₁ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd₂ : MemLp d₂ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (he₂ : MemLp e₂ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hWd₁ : HasSourceMixedDistributionalTimeDerivative p hD W₁ d₁)
    (hLd₁ : HasSourceMixedDistributionalTimeDerivative p hD L₁ e₁)
    (hWd₂ : HasSourceMixedDistributionalTimeDerivative p hD W₂ d₂)
    (hLd₂ : HasSourceMixedDistributionalTimeDerivative p hD L₂ e₂) :
    MemLp (fun t => (d₁ t+e₁ t)-(d₂ t+e₂ t)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
    HasSourceMixedDistributionalTimeDerivative p hD ((W₁+L₁)-(W₂+L₂))
      (fun t => (d₁ t+e₁ t)-(d₂ t+e₂ t)) := by
  let _ : NormedAddCommGroup (PParabolic.MixedGraph p hD) := inferInstance
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  let _ : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
    exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
      (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
      inferInstance inferInstance inferInstance
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
  let _ : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
    exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
      (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
      inferInstance inferInstance inferInstance
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
      ℝ inferInstance inferInstance inferInstance
  have hsum₁ : MemLp (fun t => d₁ t+e₁ t) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := hd₁.add he₁
  have hsum₂ : MemLp (fun t => d₂ t+e₂ t) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := hd₂.add he₂
  have hweak₁ : HasSourceMixedDistributionalTimeDerivative p hD (W₁+L₁)
      (fun t => d₁ t+e₁ t) := sourceMixed_derivative_add p hD W₁ L₁ d₁ e₁ hd₁ he₁ hWd₁ hLd₁
  have hweak₂ : HasSourceMixedDistributionalTimeDerivative p hD (W₂+L₂)
      (fun t => d₂ t+e₂ t) := sourceMixed_derivative_add p hD W₂ L₂ d₂ e₂ hd₂ he₂ hWd₂ hLd₂
  constructor
  · exact hsum₁.sub hsum₂
  · exact sourceMixed_derivative_sub p hD (W₁+L₁) (W₂+L₂)
      (fun t => d₁ t+e₁ t) (fun t => d₂ t+e₂ t) hsum₁ hsum₂ hweak₁ hweak₂

private theorem source_lifted_positivePart_rep
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (w₁ w₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (ℓ₁ ℓ₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a b) (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (q t).val.fst.val = (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (w₁ t-w₂ t)+(ℓ₁ t-ℓ₂ t))).val ∧
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (q t) = Lp.posPart (U.interior t)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (q t).val.fst.val = (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (w₁ t)+ℓ₁ t)-
          (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (w₂ t)+ℓ₂ t))).val ∧
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (q t) = Lp.posPart (U.interior t) := by
  filter_upwards [hrep] with t ht
  rw [source_lifted_difference_class] at ht
  exact ht

section OriginalComposition
variable {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.comparisonGraphAdd : NormedAddCommGroup (PParabolic.MixedGraph p hD) := inferInstance
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.comparisonGraphSpace : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.comparisonDualAdd : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.comparisonDualSpace : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
    ℝ inferInstance inferInstance inferInstance

private theorem source_original_lifts_graph_chain
    (hn : 1 ≤ n) (hDb : Bornology.IsBounded D) {a b : ℝ} (hab : a < b)
    (w₁ w₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hw₁ : MemLp w₁ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (hw₂ : MemLp w₂ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (ℓ₁ ℓ₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD)
    (hℓ₁ : MemLp ℓ₁ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (hℓ₂ : MemLp ℓ₂ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (F₁ F₂ : PParabolic.Space n × ℝ → ℝ)
    (hFc₁ : ContinuousOn F₁ (closure D ×ˢ Icc a b))
    (hFc₂ : ContinuousOn F₂ (closure D ×ˢ Icc a b))
    (hFv₁ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((ℓ₁ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₁ (x,t.val)))
    (hFv₂ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((ℓ₂ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₂ (x,t.val)))
    (W₁ W₂ L₁ L₂ : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hWv₁ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w₁ t) = W₁.interior t)
    (hWv₂ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w₂ t) = W₂.interior t)
    (hLv₁ : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L₁ t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₁ (x,t.val)))
    (hLv₂ : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L₂ t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₂ (x,t.val)))
    (d₁ e₁ d₂ e₂ : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hd₁ : MemLp d₁ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (he₁ : MemLp e₁ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd₂ : MemLp d₂ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (he₂ : MemLp e₂ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hWd₁ : (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (d₁) t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ ((W₁) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)))
    (hLd₁ : (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (e₁) t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ ((L₁) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)))
    (hWd₂ : (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (d₂) t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ ((W₂) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)))
    (hLd₂ : (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (e₂) t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ ((L₂) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)))
    (hboundary : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ∀ x ∈ frontier D, F₁ (x,t.val) ≤ F₂ (x,t.val)) :
    ∃ q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
      MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧ AEStronglyMeasurable q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (q t).val.fst.val = (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (w₁ t)+ℓ₁ t) -
            (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (w₂ t)+ℓ₂ t))).val ∧
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (q t) = Lp.posPart (((W₁+L₁)-(W₂+L₂)).interior t)) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (((W₁+L₁)-(W₂+L₂)) t) 0 -
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy (((W₁+L₁)-(W₂+L₂)) s) 0 =
          ∫ τ, ((d₁ τ+e₁ τ)-(d₂ τ+e₂ τ)) (q τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  have hv := source_original_lifts_value_data p hD w₁ w₂ ℓ₁ ℓ₂ F₁ F₂ W₁ W₂ L₁ L₂
    hFv₁ hFv₂ hWv₁ hWv₂ hLv₁ hLv₂ hboundary
  have hd := source_original_lifts_derivative_data p hD W₁ W₂ L₁ L₂ d₁ e₁ d₂ e₂
    hd₁ he₁ hd₂ he₂ hWd₁ hLd₁ hWd₂ hLd₂
  have hg := source_continuousLift_graph_chain hn p hD hDb hab
    (fun t => w₁ t-w₂ t) (hw₁.sub hw₂) (fun t => ℓ₁ t-ℓ₂ t) (hℓ₁.sub hℓ₂)
    (fun z => F₁ z-F₂ z) (hFc₁.sub hFc₂) hv.2.1 hv.2.2
    ((W₁+L₁)-(W₂+L₂)) hv.1 hd.1 hd.2
  obtain ⟨q,hq,hqsm,hrep,hchain⟩ := hg
  exact ⟨q,hq,hqsm,source_lifted_positivePart_rep p hD w₁ w₂ ℓ₁ ℓ₂
    ((W₁+L₁)-(W₂+L₂)) q hrep,hchain⟩

private theorem source_original_lifts_order
    (hn : 1 ≤ n) (hDb : Bornology.IsBounded D) {a b : ℝ} (hab : a < b)
    (w₁ w₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hw₁ : MemLp w₁ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (hw₂ : MemLp w₂ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (ℓ₁ ℓ₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD)
    (hℓ₁ : MemLp ℓ₁ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (hℓ₂ : MemLp ℓ₂ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (F₁ F₂ : PParabolic.Space n × ℝ → ℝ)
    (hFc₁ : ContinuousOn F₁ (closure D ×ˢ Icc a b))
    (hFc₂ : ContinuousOn F₂ (closure D ×ˢ Icc a b))
    (hFv₁ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((ℓ₁ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₁ (x,t.val)))
    (hFv₂ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((ℓ₂ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₂ (x,t.val)))
    (W₁ W₂ L₁ L₂ : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hWv₁ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w₁ t) = W₁.interior t)
    (hWv₂ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w₂ t) = W₂.interior t)
    (hLv₁ : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L₁ t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₁ (x,t.val)))
    (hLv₂ : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L₂ t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₂ (x,t.val)))
    (d₁ e₁ d₂ e₂ : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hd₁ : MemLp d₁ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (he₁ : MemLp e₁ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd₂ : MemLp d₂ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (he₂ : MemLp e₂ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hWd₁ : (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (d₁) t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ ((W₁) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)))
    (hLd₁ : (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (e₁) t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ ((L₁) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)))
    (hWd₂ : (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (d₂) t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ ((W₂) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)))
    (hLd₂ : (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (e₂) t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ ((L₂) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)))
    (hboundary : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ∀ x ∈ frontier D, F₁ (x,t.val) ≤ F₂ (x,t.val))
    (hsub : PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySubsolution p hD a b d₁ e₁
      (fun t x => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (w₁ t)+ℓ₁ t).val.snd x))
    (hsuper : PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySupersolution p hD a b d₂ e₂
      (fun t x => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (w₂ t)+ℓ₂ t).val.snd x))
    (hinit : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      (W₁+L₁) (PParabolic.FunctionSpaces.Evolution.initialTime hab) x ≤ (W₂+L₂) (PParabolic.FunctionSpaces.Evolution.initialTime hab) x) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      ‖Lp.posPart (((W₁+L₁)-(W₂+L₂)) t)‖ = 0 ∧
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, (W₁+L₁) t x ≤ (W₂+L₂) t x := by
  have hS₁ : MemLp (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (w₁ t)+ℓ₁ t)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD).comp_memLp' hw₁).add hℓ₁
  have hS₂ : MemLp (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (w₂ t)+ℓ₂ t)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD).comp_memLp' hw₂).add hℓ₂
  obtain ⟨q,hq,_hqsm,hrep,hchain⟩ := source_original_lifts_graph_chain p hD
    hn hDb hab w₁ w₂ hw₁ hw₂ ℓ₁ ℓ₂ hℓ₁ hℓ₂ F₁ F₂ hFc₁ hFc₂ hFv₁ hFv₂
    W₁ W₂ L₁ L₂ hWv₁ hWv₂ hLv₁ hLv₂ d₁ e₁ d₂ e₂ hd₁ he₁ hd₂ he₂
    hWd₁ hLd₁ hWd₂ hLd₂ hboundary
  have hshared := hrep.mono (fun _ ht => ht.2)
  have hgrad := hrep.mono (fun _ ht => ht.1)
  have ho := source_graphEnergy_order_of_chain p hD hab (W₁+L₁) (W₂+L₂)
    (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (w₁ t)+ℓ₁ t)
    (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (w₂ t)+ℓ₂ t)
    hS₁ hS₂ d₁ e₁ d₂ e₂ hd₁ he₁ hd₂ he₂ hsub hsuper q hq hshared hgrad hchain hinit
  intro t
  exact ⟨(ho t).2.1, (ho t).2.2⟩

private theorem source_ordered_comparison_first
    (hn : 1 ≤ n) (hDb : Bornology.IsBounded D) {a b : ℝ} (hab : a < b)
    (w₁ w₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hw₁ : MemLp w₁ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (hw₂ : MemLp w₂ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (ℓ₁ ℓ₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD)
    (hℓ₁ : MemLp ℓ₁ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (hℓ₂ : MemLp ℓ₂ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (F₁ F₂ : PParabolic.Space n × ℝ → ℝ)
    (hFc₁ : ContinuousOn F₁ (closure D ×ˢ Icc a b))
    (hFc₂ : ContinuousOn F₂ (closure D ×ˢ Icc a b))
    (hFv₁ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((ℓ₁ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₁ (x,t.val)))
    (hFv₂ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((ℓ₂ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₂ (x,t.val)))
    (W₁ W₂ L₁ L₂ : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hWv₁ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w₁ t) = W₁.interior t)
    (hWv₂ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w₂ t) = W₂.interior t)
    (hLv₁ : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L₁ t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₁ (x,t.val)))
    (hLv₂ : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L₂ t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₂ (x,t.val)))
    (d₁ e₁ d₂ e₂ : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hd₁ : MemLp d₁ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (he₁ : MemLp e₁ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd₂ : MemLp d₂ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (he₂ : MemLp e₂ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hWd₁ : HasSourceMixedDistributionalTimeDerivative p hD W₁ d₁)
    (hLd₁ : HasSourceMixedDistributionalTimeDerivative p hD L₁ e₁)
    (hWd₂ : HasSourceMixedDistributionalTimeDerivative p hD W₂ d₂)
    (hLd₂ : HasSourceMixedDistributionalTimeDerivative p hD L₂ e₂)
    (hboundary : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ∀ x ∈ frontier D, F₁ (x,t.val) ≤ F₂ (x,t.val))
    (hsub : PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySubsolution p hD a b d₁ e₁
      (fun t x => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (w₁ t)+ℓ₁ t).val.snd x))
    (hsuper : PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySupersolution p hD a b d₂ e₂
      (fun t x => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (w₂ t)+ℓ₂ t).val.snd x))
    (hinit : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      (W₁+L₁) (PParabolic.FunctionSpaces.Evolution.initialTime hab) x ≤ (W₂+L₂) (PParabolic.FunctionSpaces.Evolution.initialTime hab) x)
    :
    let u := fun t => w₁ t-w₂ t
    let ℓ := fun t => ℓ₁ t-ℓ₂ t
    let F := fun z => F₁ z-F₂ z
    let U := (W₁+L₁)-(W₂+L₂)
    let d := fun t => (d₁ t+e₁ t)-(d₂ t+e₂ t)
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ closure D, ∀ t ∈ Icc a b,
        Metric.infDist x (frontier D) < δ → F (x,t) < ε) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∃ vₘ : ℕ → PParabolic.Sobolev p hD,
      (∀ m, (vₘ m).val ∈ PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p D) ∧
      Tendsto vₘ atTop (𝓝 (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t))) ∧
      (∀ ε : ℝ, Tendsto (fun m => PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (vₘ m + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb (ℓ t) ε)) atTop
        (𝓝 (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb (ℓ t) ε)))) ∧
      (∀ m (ε : ℝ), 0 < ε → ∃ K : Set (PParabolic.Space n), IsCompact K ∧ K ⊆ D ∧
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          (vₘ m + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb (ℓ t) ε)).val.fst x = 0) ∧
        ∃ w : PParabolic.FunctionSpaces.ZeroTraceClass p hD,
          w.val = (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
            (vₘ m + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb (ℓ t) ε)).val) ∧
      Tendsto (fun ε : ℝ => PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb (ℓ t) ε))
        (nhdsWithin 0 (Ioi 0))
        (𝓝 (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) + ℓ t))) ∧
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) + ℓ t)
        ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD) ∧
    (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val → ∀ v : PParabolic.MixedGraph p hD,
      inner ℝ (U t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) -
        inner ℝ (U s) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) = ∫ τ, d τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
    (PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U (PParabolic.FunctionSpaces.Evolution.initialTime hab)) 0 = 0)
 := by
  have hv := source_original_lifts_value_data p hD w₁ w₂ ℓ₁ ℓ₂ F₁ F₂ W₁ W₂ L₁ L₂
    hFv₁ hFv₂ hWv₁ hWv₂ hLv₁ hLv₂ hboundary
  have hd := source_original_lifts_derivative_data p hD W₁ W₂ L₁ L₂ d₁ e₁ d₂ e₂
    hd₁ he₁ hd₂ he₂ hWd₁ hLd₁ hWd₂ hLd₂
  have hbc : ∀ x ∈ frontier D, ∀ t ∈ Icc a b, F₁ (x,t)-F₂ (x,t) ≤ 0 := by
    intro x hx t ht
    exact sub_nonpos.mpr (hboundary ⟨t,ht⟩ x hx)
  have hcollar := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_uniform_lateral_collar_full hn hDb a b
    (fun z => F₁ z-F₂ z) (hFc₁.sub hFc₂) hbc
  have happ := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_continuousLift_approximation_ae hn p hD hDb
    (fun t => w₁ t-w₂ t) (fun t => ℓ₁ t-ℓ₂ t) (fun z => F₁ z-F₂ z)
    (hFc₁.sub hFc₂) hv.2.1 hv.2.2
  have hinc := sourceMixed_dual_increment p hD hab ((W₁+L₁)-(W₂+L₂)) hd.1 hd.2
  have hzero : PParabolic.Analysis.Internal.Analysis.positivePartEnergy (((W₁+L₁)-(W₂+L₂)) (PParabolic.FunctionSpaces.Evolution.initialTime hab)) 0 = 0 := by
    change PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((W₁+L₁) (PParabolic.FunctionSpaces.Evolution.initialTime hab)-(W₂+L₂) (PParabolic.FunctionSpaces.Evolution.initialTime hab)) 0 = 0
    exact source_positivePart_energy_zero_of_order _ _ hinit
  have _ := hw₁
  have _ := hw₂
  have _ := hℓ₁
  have _ := hℓ₂
  have _ := hsub
  have _ := hsuper
  exact ⟨hcollar,happ,hinc,hzero⟩

private theorem source_comparison_test_q
    {a b : ℝ} (hab : a < b) (U V : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (u v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (d₁ e₁ d₂ e₂ : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hd₁ : MemLp d₁ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (he₁ : MemLp e₁ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd₂ : MemLp d₂ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (he₂ : MemLp e₂ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hsub : PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySubsolution p hD a b d₁ e₁ (fun t x => (u t).val.snd x))
    (hsuper : PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySupersolution p hD a b d₂ e₂ (fun t x => (v t).val.snd x))
    (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (q t) = Lp.posPart ((U-V).interior t))
    (hgrad : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (q t).val.fst.val = (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (u t-v t)).val)
    (hchain : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U-V) t) 0 - PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U-V) s) 0 =
        ∫ τ, ((d₁ τ+e₁ τ)-(d₂ τ+e₂ τ)) (q τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    (hinit : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, U (PParabolic.FunctionSpaces.Evolution.initialTime hab) x ≤ V (PParabolic.FunctionSpaces.Evolution.initialTime hab) x) :
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      ((∫ τ, d₁ τ (q τ) + e₁ τ (q τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) +
        (∫ τ, ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((u τ).val.snd x)) ((q τ).val.fst.val.snd x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) ≤ 0) ∧
      (0 ≤ (∫ τ, d₂ τ (q τ) + e₂ τ (q τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) +
        (∫ τ, ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((v τ).val.snd x)) ((q τ).val.fst.val.snd x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t))) ∧
    (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, 0 ≤ ∫ τ, ∫ x,
      inner ℝ (PParabolic.Equation.pFlux p ((u τ).val.snd x) - PParabolic.Equation.pFlux p ((v τ).val.snd x))
        ((q τ).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ‖Lp.posPart ((U-V) t)‖ = 0 ∧
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, U t x ≤ V t x) := by
  have hn := source_positivePart_graph_nonnegative p hD (U-V) q hshared
  have hc := source_graphEnergy_cutoff_inequalities p hD hab d₁ e₁ d₂ e₂ _ _ hsub hsuper q hq hn
  have hf := source_graph_positivePart_flux_order p hD u v hu hv q hq hgrad
  have ho := source_graphEnergy_order_of_chain p hD hab U V u v hu hv d₁ e₁ d₂ e₂
    hd₁ he₁ hd₂ he₂ hsub hsuper q hq hshared hgrad hchain hinit
  refine ⟨hc, ?_, ?_⟩
  · intro s t
    exact (hf s t).2.2
  · intro t
    exact ⟨(ho t).2.1,(ho t).2.2⟩

private theorem source_comparison_package_q
    {a b : ℝ} (hab : a < b) (U V : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (u v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (d₁ e₁ d₂ e₂ : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hd₁ : MemLp d₁ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (he₁ : MemLp e₁ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd₂ : MemLp d₂ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (he₂ : MemLp e₂ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hsub : PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySubsolution p hD a b d₁ e₁ (fun t x => (u t).val.snd x))
    (hsuper : PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySupersolution p hD a b d₂ e₂ (fun t x => (v t).val.snd x))
    (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hqsm : AEStronglyMeasurable q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (q t).val.fst.val = (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (u t-v t)).val ∧
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (q t) = Lp.posPart ((U-V).interior t))
    (hchain : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U-V) t) 0 - PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U-V) s) 0 =
        ∫ τ, ((d₁ τ+e₁ τ)-(d₂ τ+e₂ τ)) (q τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    (hinit : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, U (PParabolic.FunctionSpaces.Evolution.initialTime hab) x ≤ V (PParabolic.FunctionSpaces.Evolution.initialTime hab) x) :
    MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧ AEStronglyMeasurable q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (q t).val.fst.val = (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (u t-v t)).val ∧
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (q t) = Lp.posPart ((U-V).interior t)) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((q t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 ((u t-v t).val.fst : PParabolic.Space n → ℝ)
          ((u t-v t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) ∧
    (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
      (1/2 : ℝ)*‖Lp.posPart ((U-V) t)‖^2 - (1/2 : ℝ)*‖Lp.posPart ((U-V) s)‖^2 =
        ∫ τ, ((d₁ τ+e₁ τ)-(d₂ τ+e₂ τ)) (q τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      ((∫ τ, d₁ τ (q τ) + e₁ τ (q τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) +
        (∫ τ, ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((u τ).val.snd x)) ((q τ).val.fst.val.snd x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) ≤ 0) ∧
      (0 ≤ (∫ τ, d₂ τ (q τ) + e₂ τ (q τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) +
        (∫ τ, ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((v τ).val.snd x)) ((q τ).val.fst.val.snd x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t))) ∧
    (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, 0 ≤ ∫ τ, ∫ x,
      inner ℝ (PParabolic.Equation.pFlux p ((u τ).val.snd x) - PParabolic.Equation.pFlux p ((v τ).val.snd x))
        ((q τ).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ‖Lp.posPart ((U-V) t)‖ ≤ ‖(U-V) t‖ ∧
      ‖Lp.posPart ((U-V) t)‖ = 0 ∧
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, U t x ≤ V t x) := by
  have hshared := hrep.mono (fun _ ht => ht.2)
  have hgrad := hrep.mono (fun _ ht => ht.1)
  have ht := source_comparison_test_q p hD hab U V u v hu hv d₁ e₁ d₂ e₂
    hd₁ he₁ hd₂ he₂ hsub hsuper q hq hshared hgrad hchain hinit
  have hmask : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((q t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 ((u t-v t).val.fst : PParabolic.Space n → ℝ)
          ((u t-v t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
    filter_upwards [hgrad] with t ht
    have hg := congrArg (fun z : PParabolic.FunctionSpaces.SobolevLpPair p D => z.snd) ht
    rw [hg]
    exact PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_ae (u t-v t)
  refine ⟨hq,hqsm,hrep,hmask,?_,ht.1,ht.2.1,?_⟩
  · intro s t hst
    simpa only [PParabolic.Analysis.Internal.Analysis.positivePartEnergy, sub_zero] using hchain s t hst
  · intro t
    refine ⟨?_,(ht.2.2 t).1,(ht.2.2 t).2⟩
    rw [(ht.2.2 t).1]
    exact norm_nonneg _

private theorem source_ordered_comparison_second
    (hn : 1 ≤ n) (hDb : Bornology.IsBounded D) {a b : ℝ} (hab : a < b)
    (w₁ w₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hw₁ : MemLp w₁ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (hw₂ : MemLp w₂ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (ℓ₁ ℓ₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD)
    (hℓ₁ : MemLp ℓ₁ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (hℓ₂ : MemLp ℓ₂ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (F₁ F₂ : PParabolic.Space n × ℝ → ℝ)
    (hFc₁ : ContinuousOn F₁ (closure D ×ˢ Icc a b))
    (hFc₂ : ContinuousOn F₂ (closure D ×ˢ Icc a b))
    (hFv₁ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((ℓ₁ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₁ (x,t.val)))
    (hFv₂ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((ℓ₂ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₂ (x,t.val)))
    (W₁ W₂ L₁ L₂ : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hWv₁ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w₁ t) = W₁.interior t)
    (hWv₂ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w₂ t) = W₂.interior t)
    (hLv₁ : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L₁ t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₁ (x,t.val)))
    (hLv₂ : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L₂ t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₂ (x,t.val)))
    (d₁ e₁ d₂ e₂ : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hd₁ : MemLp d₁ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (he₁ : MemLp e₁ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd₂ : MemLp d₂ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (he₂ : MemLp e₂ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hWd₁ : HasSourceMixedDistributionalTimeDerivative p hD W₁ d₁)
    (hLd₁ : HasSourceMixedDistributionalTimeDerivative p hD L₁ e₁)
    (hWd₂ : HasSourceMixedDistributionalTimeDerivative p hD W₂ d₂)
    (hLd₂ : HasSourceMixedDistributionalTimeDerivative p hD L₂ e₂)
    (hboundary : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ∀ x ∈ frontier D, F₁ (x,t.val) ≤ F₂ (x,t.val))
    (hsub : PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySubsolution p hD a b d₁ e₁
      (fun t x => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (w₁ t)+ℓ₁ t).val.snd x))
    (hsuper : PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySupersolution p hD a b d₂ e₂
      (fun t x => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (w₂ t)+ℓ₂ t).val.snd x))
    (hinit : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      (W₁+L₁) (PParabolic.FunctionSpaces.Evolution.initialTime hab) x ≤ (W₂+L₂) (PParabolic.FunctionSpaces.Evolution.initialTime hab) x)
    :
    let U := (W₁+L₁)-(W₂+L₂)
    let S₁ := fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (w₁ t)+ℓ₁ t
    let S₂ := fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (w₂ t)+ℓ₂ t
    let d := fun t => (d₁ t+e₁ t)-(d₂ t+e₂ t)
    ∃ q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
      MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧ AEStronglyMeasurable q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (q t).val.fst.val = (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          ((S₁ t) -
            (S₂ t))).val ∧
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (q t) = Lp.posPart (U.interior t)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        ((q t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 ((S₁ t-S₂ t).val.fst : PParabolic.Space n → ℝ)
            ((S₁ t-S₂ t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
        (1/2 : ℝ)*‖Lp.posPart (U t)‖^2 - (1/2 : ℝ)*‖Lp.posPart (U s)‖^2 =
          ∫ τ, d τ (q τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
        ((∫ τ, d₁ τ (q τ) + e₁ τ (q τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) +
          (∫ τ, ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((S₁ τ).val.snd x))
            ((q τ).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) ≤ 0) ∧
        (0 ≤ (∫ τ, d₂ τ (q τ) + e₂ τ (q τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) +
          (∫ τ, ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((S₂ τ).val.snd x))
            ((q τ).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t))) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, 0 ≤ ∫ τ, ∫ x,
        inner ℝ (PParabolic.Equation.pFlux p ((S₁ τ).val.snd x) -
          PParabolic.Equation.pFlux p ((S₂ τ).val.snd x))
          ((q τ).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ‖Lp.posPart (U t)‖ ≤ ‖U t‖ ∧
        ‖Lp.posPart (U t)‖ = 0 ∧ ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, (W₁+L₁) t x ≤ (W₂+L₂) t x) := by
  have hcore := source_original_lifts_graph_chain p hD
    hn hDb hab w₁ w₂ hw₁ hw₂ ℓ₁ ℓ₂ hℓ₁ hℓ₂ F₁ F₂ hFc₁ hFc₂ hFv₁ hFv₂
    W₁ W₂ L₁ L₂ hWv₁ hWv₂ hLv₁ hLv₂ d₁ e₁ d₂ e₂ hd₁ he₁ hd₂ he₂
    hWd₁ hLd₁ hWd₂ hLd₂ hboundary
  let q := Classical.choose hcore
  have hqall := Classical.choose_spec hcore
  have hS₁ : MemLp (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (w₁ t)+ℓ₁ t)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD).comp_memLp' hw₁).add hℓ₁
  have hS₂ : MemLp (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (w₂ t)+ℓ₂ t)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD).comp_memLp' hw₂).add hℓ₂
  have hp := source_comparison_package_q p hD hab (W₁+L₁) (W₂+L₂)
    (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (w₁ t)+ℓ₁ t)
    (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (w₂ t)+ℓ₂ t) hS₁ hS₂
    d₁ e₁ d₂ e₂ hd₁ he₁ hd₂ he₂ hsub hsuper q hqall.1 hqall.2.1 hqall.2.2.1 hqall.2.2.2 hinit
  exact Exists.intro q hp

theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_ordered_comparison
    (hn : 1 ≤ n) (hDb : Bornology.IsBounded D) {a b : ℝ} (hab : a < b)
    (w₁ w₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hw₁ : MemLp w₁ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (hw₂ : MemLp w₂ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (ℓ₁ ℓ₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD)
    (hℓ₁ : MemLp ℓ₁ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (hℓ₂ : MemLp ℓ₂ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (F₁ F₂ : PParabolic.Space n × ℝ → ℝ)
    (hFc₁ : ContinuousOn F₁ (closure D ×ˢ Icc a b))
    (hFc₂ : ContinuousOn F₂ (closure D ×ˢ Icc a b))
    (hFv₁ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((ℓ₁ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₁ (x,t.val)))
    (hFv₂ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((ℓ₂ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₂ (x,t.val)))
    (W₁ W₂ L₁ L₂ : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hWv₁ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w₁ t) = W₁.interior t)
    (hWv₂ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w₂ t) = W₂.interior t)
    (hLv₁ : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L₁ t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₁ (x,t.val)))
    (hLv₂ : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L₂ t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₂ (x,t.val)))
    (d₁ e₁ d₂ e₂ : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hd₁ : MemLp d₁ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (he₁ : MemLp e₁ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd₂ : MemLp d₂ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (he₂ : MemLp e₂ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hWd₁ : (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (d₁) t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ ((W₁) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)))
    (hLd₁ : (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (e₁) t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ ((L₁) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)))
    (hWd₂ : (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (d₂) t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ ((W₂) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)))
    (hLd₂ : (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (e₂) t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ ((L₂) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)))
    (hboundary : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ∀ x ∈ frontier D, F₁ (x,t.val) ≤ F₂ (x,t.val))
    (hsub : PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySubsolution p hD a b d₁ e₁
      (fun t x => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (w₁ t)+ℓ₁ t).val.snd x))
    (hsuper : PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySupersolution p hD a b d₂ e₂
      (fun t x => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (w₂ t)+ℓ₂ t).val.snd x))
    (hinit : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      (W₁+L₁) (PParabolic.FunctionSpaces.Evolution.initialTime hab) x ≤ (W₂+L₂) (PParabolic.FunctionSpaces.Evolution.initialTime hab) x)
    :
    let u := fun t => w₁ t-w₂ t
    let ℓ := fun t => ℓ₁ t-ℓ₂ t
    let F := fun z => F₁ z-F₂ z
    let U := (W₁+L₁)-(W₂+L₂)
    let S₁ := fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (w₁ t)+ℓ₁ t
    let S₂ := fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (w₂ t)+ℓ₂ t
    let d := fun t => (d₁ t+e₁ t)-(d₂ t+e₂ t)
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ closure D, ∀ t ∈ Icc a b,
        Metric.infDist x (frontier D) < δ → F (x,t) < ε) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∃ vₘ : ℕ → PParabolic.Sobolev p hD,
      (∀ m, (vₘ m).val ∈ PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p D) ∧
      Tendsto vₘ atTop (𝓝 (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t))) ∧
      (∀ ε : ℝ, Tendsto (fun m => PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (vₘ m + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb (ℓ t) ε)) atTop
        (𝓝 (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb (ℓ t) ε)))) ∧
      (∀ m (ε : ℝ), 0 < ε → ∃ K : Set (PParabolic.Space n), IsCompact K ∧ K ⊆ D ∧
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          (vₘ m + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb (ℓ t) ε)).val.fst x = 0) ∧
        ∃ w : PParabolic.FunctionSpaces.ZeroTraceClass p hD,
          w.val = (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
            (vₘ m + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb (ℓ t) ε)).val) ∧
      Tendsto (fun ε : ℝ => PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb (ℓ t) ε))
        (nhdsWithin 0 (Ioi 0))
        (𝓝 (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) + ℓ t))) ∧
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) + ℓ t)
        ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD) ∧
    (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val → ∀ v : PParabolic.MixedGraph p hD,
      inner ℝ (U t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) -
        inner ℝ (U s) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) = ∫ τ, d τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
    (PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U (PParabolic.FunctionSpaces.Evolution.initialTime hab)) 0 = 0) ∧
    ∃ q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
      MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧ AEStronglyMeasurable q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (q t).val.fst.val = (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          ((S₁ t) -
            (S₂ t))).val ∧
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (q t) = Lp.posPart (U.interior t)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        ((q t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 ((S₁ t-S₂ t).val.fst : PParabolic.Space n → ℝ)
            ((S₁ t-S₂ t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
        (1/2 : ℝ)*‖Lp.posPart (U t)‖^2 - (1/2 : ℝ)*‖Lp.posPart (U s)‖^2 =
          ∫ τ, d τ (q τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
        ((∫ τ, d₁ τ (q τ) + e₁ τ (q τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) +
          (∫ τ, ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((S₁ τ).val.snd x))
            ((q τ).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) ≤ 0) ∧
        (0 ≤ (∫ τ, d₂ τ (q τ) + e₂ τ (q τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) +
          (∫ τ, ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((S₂ τ).val.snd x))
            ((q τ).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t))) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, 0 ≤ ∫ τ, ∫ x,
        inner ℝ (PParabolic.Equation.pFlux p ((S₁ τ).val.snd x) -
          PParabolic.Equation.pFlux p ((S₂ τ).val.snd x))
          ((q τ).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ‖Lp.posPart (U t)‖ ≤ ‖U t‖ ∧
        ‖Lp.posPart (U t)‖ = 0 ∧ ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, (W₁+L₁) t x ≤ (W₂+L₂) t x) := by
  have h₁ := Wiener.Resolutivity.Dirichlet.source_ordered_comparison_first p hD hn hDb hab w₁ w₂ hw₁ hw₂ ℓ₁ ℓ₂ hℓ₁ hℓ₂ F₁ F₂ hFc₁ hFc₂ hFv₁ hFv₂ W₁ W₂ L₁ L₂ hWv₁ hWv₂ hLv₁ hLv₂ d₁ e₁ d₂ e₂ hd₁ he₁ hd₂ he₂ hWd₁ hLd₁ hWd₂ hLd₂ hboundary hsub hsuper hinit
  have h₂ := Wiener.Resolutivity.Dirichlet.source_ordered_comparison_second p hD hn hDb hab w₁ w₂ hw₁ hw₂ ℓ₁ ℓ₂ hℓ₁ hℓ₂ F₁ F₂ hFc₁ hFc₂ hFv₁ hFv₂ W₁ W₂ L₁ L₂ hWv₁ hWv₂ hLv₁ hLv₂ d₁ e₁ d₂ e₂ hd₁ he₁ hd₂ he₂ hWd₁ hLd₁ hWd₂ hLd₂ hboundary hsub hsuper hinit
  exact ⟨h₁.1,h₁.2.1,h₁.2.2.1,h₁.2.2.2,h₂⟩
end OriginalComposition
end Wiener.Resolutivity.Dirichlet
end
