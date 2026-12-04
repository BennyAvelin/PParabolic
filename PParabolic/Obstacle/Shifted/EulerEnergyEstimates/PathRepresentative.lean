/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Exponent
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
public import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletFiniteProjections
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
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

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2PathDMeasurableSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : MeasurableSpace d.H := borel d.H

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2PathDBorelSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : BorelSpace d.H := ⟨rfl⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2PathDValueSeparable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : TopologicalSpace.SeparableSpace d.H :=
  PParabolic.FunctionSpaces.Internal.separableSpace_valueLp d.D

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2PathDSecondCountable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : SecondCountableTopology d.H := inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2PathDMeasurableEq {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : MeasurableEq d.H := inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2PathHMeasurableSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : MeasurableSpace (PParabolic.FunctionSpaces.ValueLp (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)) :=
  borel (PParabolic.FunctionSpaces.ValueLp (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius))

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2PathHBorelSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : BorelSpace (PParabolic.FunctionSpaces.ValueLp (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)) := ⟨rfl⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2PathSpatialFinite {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
  isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2PathSpatialSeparable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : IsSeparable (PParabolic.FunctionSpaces.spatialMeasure d.D) := inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2PathValueSeparable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : TopologicalSpace.SeparableSpace
      (PParabolic.FunctionSpaces.ValueLp (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)) :=
  PParabolic.FunctionSpaces.Internal.separableSpace_valueLp (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2PathHSecondCountable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : SecondCountableTopology
      (PParabolic.FunctionSpaces.ValueLp (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)) := inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Step2PathHMeasurableEq {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : MeasurableEq (PParabolic.FunctionSpaces.ValueLp (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)) := inferInstance

private def c10Step2PathClamp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (t : ℝ) : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T :=
  ⟨min d.T (max 0 t), le_min d.T_pos.le (le_max_left 0 t), min_le_left _ _⟩

private theorem c10Step2PathClamp_continuous {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : Continuous (c10Step2PathClamp d) :=
  (continuous_const.min (continuous_const.max continuous_id)).subtype_mk
    (fun x => ⟨le_min d.T_pos.le (le_max_left 0 x), min_le_left _ _⟩)

private theorem c10Step2PathClamp_eq {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T) :
    c10Step2PathClamp d t.val = PParabolic.FunctionSpaces.Evolution.Time.toClosed t := by
  apply Subtype.ext
  simp [c10Step2PathClamp, min_eq_right t.property.2.le,
    max_eq_right t.property.1.le]

private def c10Step2PathClampExtension {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) : ℝ → d.H := fun t =>
  if t ∈ Set.Ioo (0 : ℝ) d.T then U (c10Step2PathClamp d t) else 0

private def c10Step2PathSourceExtension {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) : ℝ → d.H := fun t =>
  if ht : t ∈ Set.Ioo (0 : ℝ) d.T then
    U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0

private theorem c10Step2PathExtensions_eq {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) :
    c10Step2PathSourceExtension d U = c10Step2PathClampExtension d U := by
  funext t
  by_cases ht : t ∈ Set.Ioo (0 : ℝ) d.T
  · have hk : c10Step2PathClamp d t = PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩ := by
      apply Subtype.ext
      simp [c10Step2PathClamp, min_eq_right ht.2.le, max_eq_right ht.1.le]
    simp only [c10Step2PathSourceExtension, dif_pos ht,
      c10Step2PathClampExtension, if_pos ht]
    exact congrArg U hk.symm
  · simp only [c10Step2PathSourceExtension, dif_neg ht,
      c10Step2PathClampExtension, if_neg ht]

private theorem c10Step2PathClampExtension_measurable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) :
    Measurable (c10Step2PathClampExtension d U) := by
  exact Measurable.piecewise measurableSet_Ioo
    ((U.continuous.comp (c10Step2PathClamp_continuous d)).measurable)
    measurable_const

private def c10Step2PathLeft {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : d.X) : ℝ → d.H := fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t)

private def c10Step2PathRight {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) : ℝ → d.H := c10Step2PathSourceExtension d U

private theorem c10Step2PathRealEquality {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (hUrep : (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u : ℝ → d.H) =ᵐ[
        PParabolic.FunctionSpaces.timeMeasure d.T] (c10Step2PathSourceExtension d U)) :
    c10Step2PathLeft d u =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      c10Step2PathRight d U := by
  have hsource := PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u
  have h0 := hsource.symm.trans hUrep
  exact h0

private theorem c10Step2PathMeasureMap {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) = PParabolic.FunctionSpaces.timeMeasure d.T := by
  change Measure.map (Subtype.val : Set.Ioo (0 : ℝ) d.T → ℝ)
    (volume.comap (Subtype.val : Set.Ioo (0 : ℝ) d.T → ℝ)) =
      volume.restrict (Set.Ioo 0 d.T)
  exact map_comap_subtype_coe measurableSet_Ioo volume

private theorem c10Step2AEMapEquality {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace E]
    {μ : Measure α} {ν : Measure β} (φ : α → β)
    (hφ : AEMeasurable φ μ) (f g : β → E)
    (hset : MeasurableSet {y | f y = g y})
    (hmap : Measure.map φ μ = ν) (hfg : f =ᵐ[ν] g) :
    (fun x => f (φ x)) =ᵐ[μ] (fun x => g (φ x)) := by
  have hevent : ∀ᵐ y ∂ν, f y = g y := hfg
  rw [← hmap] at hevent
  rw [MeasureTheory.ae_map_iff hφ hset] at hevent
  change (fun x => f (φ x)) =ᵐ[μ] (fun x => g (φ x))
  exact hevent

private theorem c10Step2PathLeftMeasurable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) : Measurable (c10Step2PathLeft d u) := by
  exact ((PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)).continuous.comp_stronglyMeasurable
    (Lp.stronglyMeasurable u)).measurable

private theorem c10Step2PathRightMeasurable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) :
    Measurable (c10Step2PathRight d U) := by
  change Measurable (c10Step2PathSourceExtension d U)
  rw [c10Step2PathExtensions_eq d U]
  exact c10Step2PathClampExtension_measurable d U

private theorem c10Step2PathEqualitySetMeasurable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) :
    MeasurableSet {t : ℝ | c10Step2PathLeft d u t = c10Step2PathRight d U t} := by
  exact measurableSet_eq_fun (c10Step2PathLeftMeasurable d u)
    (c10Step2PathRightMeasurable d U)

private theorem cDataC10_step2_path_subtypeEquality {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (hreal : c10Step2PathLeft d u =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      c10Step2PathRight d U) :
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => c10Step2PathLeft d u t.val) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      (fun t => c10Step2PathRight d U t.val) := by
  exact c10Step2AEMapEquality
    (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ)
    measurable_subtype_coe.aemeasurable
    (c10Step2PathLeft d u) (c10Step2PathRight d U)
    (c10Step2PathEqualitySetMeasurable d u U)
    (c10Step2PathMeasureMap d) hreal

private theorem c10Step2PathRight_pointwise {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T) :
    c10Step2PathRight d U t.val = U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
  change c10Step2PathSourceExtension d U t.val = _
  rw [c10Step2PathSourceExtension, dif_pos t.property]

private theorem cDataC10_step2_path_from_subtype {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (hsub : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => c10Step2PathLeft d u t.val) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      (fun t => c10Step2PathRight d U t.val)) :
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
  have hright : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => c10Step2PathRight d U t.val) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) :=
    Filter.Eventually.of_forall (c10Step2PathRight_pointwise d U)
  change (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => c10Step2PathLeft d u t.val) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
  exact hsub.trans hright

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC10_step2_path_representative {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (hUrep : (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u : ℝ → d.H) =ᵐ[
        PParabolic.FunctionSpaces.timeMeasure d.T]
      (fun t => if ht : t ∈ Set.Ioo (0 : ℝ) d.T then
        U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0)) :
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
  apply Wiener.Resolutivity.Obstacle.cDataC10_step2_path_from_subtype d u U
  exact Wiener.Resolutivity.Obstacle.cDataC10_step2_path_subtypeEquality d u U
    (Wiener.Resolutivity.Obstacle.c10Step2PathRealEquality d u U hUrep)

end Wiener.Resolutivity.Obstacle
end
