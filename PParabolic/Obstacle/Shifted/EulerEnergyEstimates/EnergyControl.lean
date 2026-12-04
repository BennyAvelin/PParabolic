/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Exponent
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualDifferenceLinearity
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.Existence.Rothe.Legacy.EulerOperator
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxDual
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.PathRepresentative
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.GradientRepresentative
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.EquationFamilyTransport
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.PenaltyProductIntegrability
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxAndDualIntegrability
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.ControlBoundsFromEnergy
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2ControlHolder {p : PParabolic.Exponent} :
    ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2ControlDualFact {p : PParabolic.Exponent} : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2ControlDualAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2ControlDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD).toSeminormedAddCommGroup
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2ControlXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2ControlXTopology {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    TopologicalSpace d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2ControlTimeFinite (T : ℝ) : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure T) :=
  isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2ControlSpatialFinite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
  isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2ControlProductFinite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance

private theorem cDataC10_step2_control_coefficient {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    (Classical.choose (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d) : PParabolic.Space n × ℝ → ℝ) =ᵐ[
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d := by
  let h : PParabolic.Space n × ℝ → ℝ := Classical.choose (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)
  have hs := Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)
  have hres : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      h y = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)),
      h y = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact hs.2.2.1
  filter_upwards [hres] with y hy
  change h y = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 at hy ⊢
  exact hy

private abbrev C10Step2EnergyLaw {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (Vmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (c C A1 A2 : ℝ) : Prop :=
  ∀ (epsilon : ℝ), 0 < epsilon →
    ∀ (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
      (f : d.XStar) (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, PParabolic.FunctionSpaces.ValueLp d.D)),
    ((fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) →
    U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 →
    (∀ (v : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f.1 t.val v * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t.val))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
            deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) →
    (∀ v : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
      (∫ t : ℝ, f.1 t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y)) (Gmap v y) +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vmap u y - d.psiExtension y) * Vmap v y
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ y, d.q y * Vmap v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) →
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
      ∃ v : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
        (fun r : ℝ => v.1 r) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
          (Set.Ioc 0 t.val).indicator (fun r : ℝ => u.1 r) ∧
        (Gmap v : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
          (fun y => if y.2 ∈ Set.Ioc 0 t.val then Gmap u y else 0) ∧
        (Vmap v : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
          (fun y => if y.2 ∈ Set.Ioc 0 t.val then Vmap u y else 0) ∧
        (1 / 2 : ℝ) * ‖U t‖ ^ 2 +
          (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y)) (Gmap v y) +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vmap u y - d.psiExtension y) * Vmap v y
            ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
          (∫ y, d.q y * Vmap v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
        (1 / 2 : ℝ) * ‖U t‖ ^ 2 +
          (c / 2) * (∫ y, ‖Gmap v y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤ C) ∧
    ((1 / 2 : ℝ) * ‖U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)‖ ^ 2 +
      (c / 2) * (∫ y, ‖Gmap u y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤ C) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖U t‖ ≤ Real.sqrt (2 * C)) ∧
    ((∫ y, ‖Gmap u y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤ 2 * C / c) ∧
    Integrable (fun y => ‖Gmap u y‖ ^ p.val) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (p.val ≤ 2 → ‖u‖ ≤ A1 * (1 + 2 * C / c) + Real.sqrt (2 * C) *
      (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / p.val)) ∧
    (2 < p.val → ‖u‖ ≤ A2 * (1 + 2 * C / c))

private abbrev cDataC10Step2EnergyWitnessStatement {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (Vmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : Prop :=
  ∃ c C A1 A2 : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 < A1 ∧ 0 ≤ A2 ∧
    (2 < p.val → ∃ L : ℝ, 0 ≤ L ∧ ∀ v : d.V,
      ‖v.val.snd‖ ≤ (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ ^ (1 / 2 - 1 / p.val) *
        ‖v.val.fst.val.fst‖ ∧
      (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ ^ (1 / 2 - 1 / p.val) *
        ‖v.val.fst.val.fst‖ ≤ L * ‖v.val.fst.val.snd‖) ∧
    C10Step2EnergyLaw d Vmap Gmap c C A1 A2

private theorem cDataC10_step2_control_inputs {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    ∃ (Vmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
        Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (Gmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
        Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      (∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        Gmap u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x) ∧
      (∀ W : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
          Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        (∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
          W u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t) x) → W = Vmap) ∧
      cDataC10Step2EnergyWitnessStatement d Vmap Gmap ∧
      Classical.choose (Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)).2.2.2 = Vmap ∧
      (Classical.choose (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d) : PParabolic.Space n × ℝ → ℝ) =ᵐ[
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d ∧
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d : PParabolic.Space n × ℝ → ℝ) =ᵐ[
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] (d.q : PParabolic.Space n × ℝ → ℝ) ∧
      ∀ w : d.X, Gmap w = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d w := by
  let step1Proof := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_step1_estimates d
  let Vmap := Classical.choose step1Proof
  let step1Second := Classical.choose_spec step1Proof
  let Gmap := Classical.choose step1Second
  let step1Properties := Classical.choose_spec step1Second
  let hEnergyWitness := step1Properties.2.2.2.2.2
  have hFSpec := Classical.choose_spec
    (Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)).2.2.2
  have hF := hFSpec.1
  have hFV : Classical.choose
      (Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)).2.2.2 = Vmap :=
    step1Properties.2.2.1
      (Classical.choose (Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)).2.2.2) hF
  have hCoeff : (Classical.choose (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d) : PParabolic.Space n × ℝ → ℝ) =ᵐ[
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d :=
    cDataC10_step2_control_coefficient d
  have hQ : (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d : PParabolic.Space n × ℝ → ℝ) =ᵐ[
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] (d.q : PParabolic.Space n × ℝ → ℝ) := by
    change (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d : PParabolic.Space n × ℝ → ℝ) =ᵐ[
      (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)]
        (d.q : PParabolic.Space n × ℝ → ℝ)
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct_ae d
  have hGradEq : ∀ w : d.X, Gmap w = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d w :=
    fun w => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2_gradient_eq d Gmap step1Properties.2.1 w
  exact ⟨Vmap, Gmap, step1Properties.2.1, step1Properties.2.2.1,
    hEnergyWitness, hFV, hCoeff, hQ, hGradEq⟩

private theorem cDataC10_step2_equation_for_energy
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (h : PParabolic.Space n × ℝ → ℝ)
    (F : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Vmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hSourceObstacle : h = Classical.choose (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d))
    (hSourceReaction : F =
      Classical.choose (Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)).2.2.2)
    (epsilon : ℝ) (he : 0 < epsilon) (u : d.X) (du : d.XStar)
    (hFV : F = Vmap)
    (hCoeff : h =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)
    (hQ : (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d : PParabolic.Space n × ℝ → ℝ) =ᵐ[
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] (d.q : PParabolic.Space n × ℝ → ℝ))
    (hGradEq : ∀ w : d.X, Gmap w = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d w)
    (hEquation : ∀ v : d.X,
      (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d +
        ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :
    ∀ v : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
      (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y))
          (Gmap v y) +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vmap u y - d.psiExtension y) * Vmap v y
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ y, d.q y * Vmap v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  have hBetaMem : MemLp
      (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y))
      ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    by
      rw [hSourceObstacle, hSourceReaction]
      exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2_cappedPenalty_memLp d epsilon he u
  have hGradAEForEquation := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2_gradient_ae d Gmap hGradEq
  have hFVAEForEquation : ∀ w : d.X,
      (F w : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        (Vmap w : PParabolic.Space n × ℝ → ℝ) := fun w =>
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2_value_ae d F Vmap w hFV
  have hPenaltyAEForEquation := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2_penalty_ae d h F Vmap epsilon u hCoeff hFV
  have hFluxAEForEquation := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2_flux_ae d u
    (fun w y => Gmap w y) hGradAEForEquation
  have hQAEForEquation := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2_q_ae d
    (fun w y => F w y) (fun w y => Vmap w y) hQ hFVAEForEquation
  have hFMemForEquation : ∀ w : d.X,
      MemLp (fun y => F w y) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    intro w
    exact Lp.memLp (F w)
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2_equation_family_transport d h epsilon u du
    (fun w y => F w y) (fun w y => Vmap w y) (fun w y => Gmap w y)
    hFMemForEquation hBetaMem hFluxAEForEquation hPenaltyAEForEquation
    hQAEForEquation hEquation

private theorem cDataC10_step2_derivative_test_identity
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (du : d.XStar)
    (hDerivative : PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d u du) :
    ∀ (v : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, du.val t v * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t.val))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
            deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  intro v φ hφ hcφ hφsupport
  have hSource := hDerivative v φ hφ hcφ hφsupport
  let fL : ℝ → ℝ := fun t => du.val t v * φ t
  let fR : ℝ → ℝ := fun t =>
    inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t))
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) * deriv φ t
  have hL : (∫ t : ℝ, fL t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, fL t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
    simpa only [fL, PParabolic.FunctionSpaces.timeMeasure] using
      (PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (b := 0) (T := d.T) fL).symm
  have hR : (∫ t : ℝ, fR t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, fR t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
    simpa only [fR, PParabolic.FunctionSpaces.timeMeasure] using
      (PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (b := 0) (T := d.T) fR).symm
  change (∫ t : ℝ, fL t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
    -(∫ t : ℝ, fR t ∂PParabolic.FunctionSpaces.timeMeasure d.T) at hSource
  change (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, fL t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
    -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, fR t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)
  calc
    _ = ∫ t : ℝ, fL t ∂PParabolic.FunctionSpaces.timeMeasure d.T := hL.symm
    _ = -(∫ t : ℝ, fR t ∂PParabolic.FunctionSpaces.timeMeasure d.T) := hSource
    _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, fR t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
      congrArg Neg.neg hR

private theorem cDataC10_step2_energy_case
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Vmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (c C A1 A2 M bPath bGrad bLow bHigh : ℝ)
    (hEnergy : C10Step2EnergyLaw d Vmap Gmap c C A1 A2)
    (hGradEq : ∀ w : d.X, Gmap w = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d w)
    (hPathValue : Real.sqrt (2 * C) ≤ bPath)
    (hBPathNonneg : 0 ≤ bPath)
    (hGradValue : 2 * C / c ≤ bGrad)
    (hLowValue : A1 * (1 + 2 * C / c) + Real.sqrt (2 * C) *
      (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / p.val) ≤ bLow)
    (hHighValue : A2 * (1 + 2 * C / c) ≤ bHigh)
    (hPathM : bPath ≤ M) (hGradM : bGrad ≤ M)
    (hValueM : max bLow bHigh ≤ M)
    (epsilon : ℝ) (he : 0 < epsilon) (u : d.X) (du : d.XStar)
    (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (hU0 : U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0)
    (hUrep : (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u :
        ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        (fun t => if ht : t ∈ Set.Ioo (0 : ℝ) d.T then
          U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0))
    (hDerivative : PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d u du)
    (hEquation : ∀ v : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
      (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y))
          (Gmap v y) +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Vmap u y - d.psiExtension y) * Vmap v y
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ y, d.q y * Vmap v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :
    ‖U‖ ≤ M ∧ ‖u‖ ≤ M ∧
      ∫ y, ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u y‖ ^ p.val
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d ≤ M := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  have hUsub :
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.val t.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
          (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2_path_representative d u U hUrep
  have hDerivative' := cDataC10_step2_derivative_test_identity d u du hDerivative
  have hEnergyResult := hEnergy epsilon he u du U hUsub hU0 hDerivative' hEquation
  rcases hEnergyResult with
    ⟨_, _, hPathPointwise, hGradIntegralBound, hGradIntegrable, hULow, hUHigh⟩
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  have hGradAE (w : d.X) :
      (Gmap w : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d w : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) :=
    Lp.ext_iff.mp (hGradEq w)
  have hGradBound :
      ∫ y, ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d ≤ bGrad := by
    calc
      _ = ∫ y, ‖Gmap u y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
        apply integral_congr_ae
        filter_upwards [hGradAE u] with y hy
        rw [hy]
      _ ≤ 2 * C / c := hGradIntegralBound
      _ ≤ bGrad := hGradValue
  have hUNorm : ‖u‖ ≤ max bLow bHigh := by
    by_cases hp2 : p.val ≤ 2
    · exact le_trans (hULow hp2) (le_trans hLowValue (le_max_left _ _))
    · exact le_trans (hUHigh (lt_of_not_ge hp2))
        (le_trans hHighValue (le_max_right _ _))
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2_control_bounds_of_energy d u U M bPath bGrad bLow bHigh
    (fun t => le_trans (hPathPointwise t) hPathValue)
    hBPathNonneg hGradBound hUNorm hPathM hGradM hValueM

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2_energy_control
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    let h : PParabolic.Space n × ℝ → ℝ := Classical.choose (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)
    let F : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
      Classical.choose (Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)).2.2.2
    ∃ M : ℝ, 0 ≤ M ∧
    ∀ epsilon : ℝ, 0 < epsilon → ∀ u : d.X, ∀ du : d.XStar,
      ∀ U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T,
      U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 →
      (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u :
        ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        (fun t => if ht : t ∈ Set.Ioo (0 : ℝ) d.T then
          U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0) →
      PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d u du →
      (∀ v : d.X,
        (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          ∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
            (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d +
          ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y
            ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
          ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) →
      ‖U‖ ≤ M ∧ ‖u‖ ≤ M ∧
        ∫ y, ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d u y‖ ^ p.val
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d ≤ M := by
  classical
  let h : PParabolic.Space n × ℝ → ℝ := Classical.choose (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)
  let F : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    Classical.choose (Classical.choose_spec (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerC5Parent d)).2.2.2
  let controlInputs := Wiener.Resolutivity.Obstacle.cDataC10_step2_control_inputs d
  let Vmap := Classical.choose controlInputs
  let controlInputsSecond := Classical.choose_spec controlInputs
  let Gmap := Classical.choose controlInputsSecond
  let controlInputProperties := Classical.choose_spec controlInputsSecond
  have hGmap := controlInputProperties.1
  have hVunique := controlInputProperties.2.1
  let hEnergyWitness := controlInputProperties.2.2.1
  have hFV := controlInputProperties.2.2.2.1
  have hCoeff := controlInputProperties.2.2.2.2.1
  have hQ := controlInputProperties.2.2.2.2.2.1
  have hGradEq := controlInputProperties.2.2.2.2.2.2
  let c := Classical.choose hEnergyWitness
  let hEnergyWitnessC := Classical.choose_spec hEnergyWitness
  let C := Classical.choose hEnergyWitnessC
  let hEnergyWitnessA1 := Classical.choose_spec hEnergyWitnessC
  let A1 := Classical.choose hEnergyWitnessA1
  let hEnergyWitnessA2 := Classical.choose_spec hEnergyWitnessA1
  let A2 := Classical.choose hEnergyWitnessA2
  let hEnergyWitnessProps := Classical.choose_spec hEnergyWitnessA2
  have hEnergy := hEnergyWitnessProps.2.2.2.2.2
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let bPath : ℝ := Real.sqrt (2 * C)
  let bGrad : ℝ := 2 * C / c
  let bLow : ℝ := A1 * (1 + 2 * C / c) +
    Real.sqrt (2 * C) * ν.real Set.univ ^ (1 / p.val)
  let bHigh : ℝ := A2 * (1 + 2 * C / c)
  let M : ℝ := max (max bPath bGrad) (max bLow bHigh)
  have hPathValue : Real.sqrt (2 * C) ≤ bPath := le_rfl
  have hGradValue : 2 * C / c ≤ bGrad := le_rfl
  have hLowValue : A1 * (1 + 2 * C / c) + Real.sqrt (2 * C) *
      (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / p.val) ≤ bLow := by
    rfl
  have hHighValue : A2 * (1 + 2 * C / c) ≤ bHigh := le_rfl
  have hM : 0 ≤ M := by
    calc
      0 ≤ bPath := Real.sqrt_nonneg _
      _ ≤ max bPath bGrad := le_max_left _ _
      _ ≤ M := le_max_left _ _
  have hPathM : bPath ≤ M := by
    calc
      bPath ≤ max bPath bGrad := le_max_left _ _
      _ ≤ M := le_max_left _ _
  have hGradM : bGrad ≤ M := by
    calc
      bGrad ≤ max bPath bGrad := le_max_right _ _
      _ ≤ M := le_max_left _ _
  have hValueM : max bLow bHigh ≤ M := le_max_right _ _
  refine ⟨M, hM, ?_⟩
  intro epsilon he u du U hU0 hUrep hDerivative hEquation
  have hEquation' := Wiener.Resolutivity.Obstacle.cDataC10_step2_equation_for_energy d h F Vmap Gmap
    rfl rfl epsilon he u du hFV hCoeff hQ hGradEq hEquation
  exact Wiener.Resolutivity.Obstacle.cDataC10_step2_energy_case d Vmap Gmap c C A1 A2 M bPath bGrad bLow bHigh
    hEnergy hGradEq hPathValue (Real.sqrt_nonneg _) hGradValue hLowValue hHighValue
    hPathM hGradM hValueM
    epsilon he u du U hU0 hUrep hDerivative
    hEquation'


end Wiener.Resolutivity.Obstacle
end
