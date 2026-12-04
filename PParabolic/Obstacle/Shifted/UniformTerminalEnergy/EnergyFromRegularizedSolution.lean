/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.UniformTerminalEnergy
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSol
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.SourceAdapters
public import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.RegularizedSolutionBarrier
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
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

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gCoreXAddCommMonoid {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    AddCommMonoid d.X := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toAddCommMonoid

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gCoreXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gCoreDualAdd {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  letI : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
  letI : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  exact inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gCoreDualSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  letI : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
  letI : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  letI : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gCoreDualAdd p hD
  exact inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gCoreDualExponent (p : PParabolic.Exponent) : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gCoreXStarAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.XStar := by
  letI : NormedAddCommGroup (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gCoreDualAdd p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  exact @Lp.instNormedAddCommGroup ℝ
    (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
    inferInstance p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gCoreDualAdd p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gCoreXStarSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.XStar := by
  letI : NormedAddCommGroup (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gCoreDualAdd p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  letI : NormedSpace ℝ (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gCoreDualSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  exact @Lp.instNormedSpace ℝ
    (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
    inferInstance p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gCoreDualAdd p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ℝ inferInstance
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gCoreDualSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gCoreXStarModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.XStar :=
  @NormedSpace.toModule ℝ d.XStar (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gCoreXStarAdd d).toSeminormedAddCommGroup (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gCoreXStarSpace d)


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1_energy_core_from_C14 (p : PParabolic.Exponent) :
    ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
      (_sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps)
      (w : d.X) (f : d.XStar) (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (U : ℝ → d.H)
      (_hC14 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness d maps w f mu U),
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        d.psiExtension y ≤ maps.P w y ∧ maps.P w y ≤ 0 ∧
          -y.2 * ‖d.q‖ ≤ maps.P w y) ∧
      (∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
        (1 / 2 : ℝ) * ‖U s.val‖ ^ 2 +
          ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then
            inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G w y)) (maps.G w y)
            else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
          ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then
            (d.q y + mu y) * maps.P w y else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, mu y * maps.P w y ≤ 0) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        d.q y * maps.P w y ≤ y.2 * ‖d.q‖ ^ 2) := by
  intro n d maps _sections w f mu U _hC14
  have hP := _sections.value_sections.holds
  have hG := _sections.gradient_sections.holds
  have hUcont : ContinuousOn U (Set.Icc 0 d.T) := _hC14.1
  have hUzero : U 0 = 0 := _hC14.2.1
  have hUae : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T w t :=
    _hC14.2.2.1
  have hweak := _hC14.2.2.2.1
  have hObstacle := _hC14.2.2.2.2.1
  have hmu := _hC14.2.2.2.2.2.1
  have hEquation := _hC14.2.2.2.2.2.2.1
  have hcontact := _hC14.2.2.2.2.2.2.2
  let UPath := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_pathOfC14 d U hUcont
  have hUPathAt (r : ℝ) (hr : r ∈ Set.Ioo 0 d.T) :
      UPath (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨r, hr.1, hr.2⟩) = U r := rfl
  have hUPathClosed (s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) : UPath s = U s.val := rfl
  have hPath : (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      d.T w : ℝ → PParabolic.FunctionSpaces.ValueLp d.D) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      fun r => if hr : r ∈ Set.Ioo 0 d.T then
        UPath (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨r, hr.1, hr.2⟩) else 0 := by
    filter_upwards [hUae, ae_restrict_mem measurableSet_Ioo] with r hru hr
    have hcond :
        (if h : r ∈ Set.Ioo 0 d.T then
          UPath (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨r, h.1, h.2⟩) else 0) =
          UPath (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨r, hr.1, hr.2⟩) := dif_pos hr
    exact (hru.symm.trans (hUPathAt r hr).symm).trans hcond.symm
  have hU0Path : UPath (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 := by
    change U 0 = 0
    exact hUzero
  have hbarrier := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_barrier_from_C14Witness d maps _sections w f mu U _hC14
  have hU : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      fun t => UPath (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_source_path_to_evolution p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      d.T_pos w UPath hPath
  have hweakE : ∀ (v : PParabolic.MixedGraph p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f.1 t.val v * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (w.1 t.val)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_source_weak_to_evolution p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w f hweak
  have hbase := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step1 d maps.P maps.G hP hG w f UPath mu hU hU0Path
    hweakE hObstacle hmu hEquation hcontact hbarrier
  have hEnergy : ∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
      (1 / 2 : ℝ) * ‖U s.val‖ ^ 2 +
        ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G w y)) (maps.G w y)
          else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then
          (d.q y + mu y) * maps.P w y else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    intro s
    simpa only [hUPathClosed s] using hbase.1 s
  exact ⟨hbarrier, hEnergy, hbase.2.1, hbase.2.2⟩

end Wiener.Resolutivity.Obstacle
end
