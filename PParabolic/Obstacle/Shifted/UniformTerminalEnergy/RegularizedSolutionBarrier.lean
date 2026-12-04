/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.UniformTerminalEnergy
public import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSol
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.Obstacle.Shifted.MovingEndpointTruncation.LowerHelpers
import PParabolic.Obstacle.Shifted.MovingEndpointTruncation.UpperHelpers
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

/-- The continuous representative of the solution, viewed on the closed time interval. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_pathOfC14 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (U : ℝ → PParabolic.FunctionSpaces.ValueLp d.D) (hU : ContinuousOn U (Set.Icc 0 d.T)) :
    PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T :=
  { toFun := fun t => U t.val
    continuous_toFun := (continuousOn_iff_continuous_domRestrict).mp hU }

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gBarrierXAddCommMonoid {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : AddCommMonoid d.X := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toAddCommMonoid

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gBarrierXModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gBarrierDualAdd {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  letI : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
  letI : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  exact inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gBarrierDualSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  letI : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
  letI : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  letI : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gBarrierDualAdd p hD
  exact inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gBarrierDualExponent (p : PParabolic.Exponent) : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gBarrierXStarAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.XStar := by
  letI : NormedAddCommGroup (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gBarrierDualAdd p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  exact @Lp.instNormedAddCommGroup ℝ
    (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
    inferInstance p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gBarrierDualAdd p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gBarrierXStarSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.XStar := by
  letI : NormedAddCommGroup (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gBarrierDualAdd p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  letI : NormedSpace ℝ (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gBarrierDualSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  exact @Lp.instNormedSpace ℝ
    (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
    inferInstance p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gBarrierDualAdd p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ℝ inferInstance
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gBarrierDualSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gBarrierXStarModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.XStar :=
  @NormedSpace.toModule ℝ d.XStar (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gBarrierXStarAdd d).toSeminormedAddCommGroup
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RN188gBarrierXStarSpace d)

private theorem cData_C20_barrier_from_C14 (p : PParabolic.Exponent) :
    ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p)
      (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (Gm : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (w : d.X) (f : d.XStar) (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
      (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      (
        (∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
          P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t) x) ∧
        (∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
          Gm u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x) ∧
        ((PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          d.T w : ℝ → PParabolic.FunctionSpaces.ValueLp d.D) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
          fun r => if hr : r ∈ Set.Ioo 0 d.T then
            U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨r, hr.1, hr.2⟩) else 0) ∧
        U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 ∧
        (∀ (v : PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
            (φ : ℝ → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo 0 d.T →
          (∫ r : ℝ, f.1 r v * φ r ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
            -(∫ r : ℝ,
              inner ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
                d.T w r)
                (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
                deriv φ r ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
        (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P w y) ∧
        (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
          0 ≤ mu y ∧ mu y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) ∧
        (∀ v : d.X,
          (∫ t : ℝ, f.1 t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
            ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm w y))
              (Gm v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
          ∫ y, (d.q y + mu y) * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
        (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
          mu y * (P w y - d.psiExtension y) = 0))
      →
        ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
          d.psiExtension y ≤ P w y ∧ P w y ≤ 0 ∧ -y.2 * ‖d.q‖ ≤ P w y := by
  intro n d P Gm w f U mu hC14
  rcases hC14 with ⟨hP, hG, hPath, hU0, hweak, hObstacle, hmu, hEquation, hcontact⟩
  have hC14core :
      U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, P w y ≥ d.psiExtension y) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        0 ≤ mu y ∧ mu y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) ∧
      (∀ v : d.X,
        (∫ t, f.1 t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gm w y))
            (Gm v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, (d.q y + mu y) * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        mu y * (P w y - d.psiExtension y) = 0) :=
    ⟨hU0, hObstacle, hmu, hEquation, hcontact⟩
  have hC19lower := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c19_moving_endpoint_nonpositive d P Gm hP hG w f mu U
    hweak hPath hC14core
  have hLowerZero : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
      Lp.posPart (-((‖d.q‖ * t.val) • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)) - U t) = 0 := by
    intro t
    have hle := hC19lower t
    have hn : ‖Lp.posPart
        (-((‖d.q‖ * t.val) • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)) - U t)‖ = 0 := by
      have hnn := norm_nonneg (Lp.posPart
        (-((‖d.q‖ * t.val) • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)) - U t))
      nlinarith
    exact norm_eq_zero.mp hn
  have hLower := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c19_lower_from_endpoint_zero d P hP w U hPath ‖d.q‖ hLowerZero
  have hUpperZero := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c19_upper_positive_part_endpoint_zero d P Gm hP hG w f mu U
    hweak hPath hC14core
  have hUpper := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c19_upper_from_endpoint_zero d P hP w U hPath hUpperZero
  filter_upwards [hObstacle, hUpper, hLower] with y hpsi hup hlow
  refine ⟨hpsi, hup, ?_⟩
  calc
    -y.2 * ‖d.q‖ = -(‖d.q‖ * y.2) := by ring
    _ ≤ P w y := hlow

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_barrier_abs {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (w : d.X)
    (hbarrier : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      d.psiExtension y ≤ P w y ∧ P w y ≤ 0 ∧ -y.2 * ‖d.q‖ ≤ P w y) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, |P w y| ≤ y.2 * ‖d.q‖ := by
  have hQ : IsOpen d.Q := PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d
  have hself : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, y ∈ d.Q := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), y ∈ d.Q
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact self_mem_ae_restrict hQ.measurableSet
  filter_upwards [hbarrier, hself] with y hb hy
  have hyProd : y ∈ PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius ×ˢ Set.Ioo (0 : ℝ) d.T := by
    simpa [PParabolic.ShiftedObstacleData.Q, PParabolic.ShiftedObstacleData.D, PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder] using hy
  have hyTime : y.2 ∈ Set.Ioo (0 : ℝ) d.T := (Set.mem_prod.mp hyProd).2
  have htime : 0 ≤ y.2 := (Set.mem_Ioo.mp hyTime).1.le
  have hq : 0 ≤ ‖d.q‖ := norm_nonneg _
  rw [abs_of_nonpos hb.2.1]
  nlinarith [hb.2.2, mul_nonneg htime hq]

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_barrier_from_C14Witness {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps) (w : d.X) (f : d.XStar)
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (U : ℝ → d.H)
    (hC14 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness d maps w f mu U) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      d.psiExtension y ≤ maps.P w y ∧ maps.P w y ≤ 0 ∧
        -y.2 * ‖d.q‖ ≤ maps.P w y := by
  have hUcont : ContinuousOn U (Set.Icc 0 d.T) := hC14.1
  have hUzero : U 0 = 0 := hC14.2.1
  have hUae : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T w t :=
    hC14.2.2.1
  have hweak := hC14.2.2.2.1
  have hObstacle := hC14.2.2.2.2.1
  have hmu := hC14.2.2.2.2.2.1
  have hEquation := hC14.2.2.2.2.2.2.1
  have hcontact := hC14.2.2.2.2.2.2.2
  let UPath := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_pathOfC14 d U hUcont
  have hUPathAt (r : ℝ) (hr : r ∈ Set.Ioo 0 d.T) :
      UPath (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨r, hr.1, hr.2⟩) = U r := rfl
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
  exact Wiener.Resolutivity.Obstacle.cData_C20_barrier_from_C14 p d maps.P maps.G w f UPath mu
    ⟨sections.value_sections.holds, sections.gradient_sections.holds,
      hPath, hU0Path, hweak, hObstacle, hmu, hEquation, hcontact⟩

end Wiener.Resolutivity.Obstacle
end
