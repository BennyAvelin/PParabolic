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
import PParabolic.Analysis.PositivePartEnergy
import PParabolic.FunctionSpaces.ParabolicSobolev.Graph
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.FunctionSpaces.GelfandTriple.Source.PositivePartEnergyChainRule
import PParabolic.Obstacle.Shifted.SourceGraphLattice.TimePositive
import PParabolic.Obstacle.Shifted.OrderedObstacleComparison.SpliceMaximum
public import PParabolic.Obstacle.Shifted.OrderedObstacleComparison.SpliceData
public import PParabolic.Obstacle.Shifted.OrderedObstacleComparison.JointMaskData
import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergy
import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergyLimit
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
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

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18AdmissibleSpliceXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18AdmissibleSpliceVNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  change NormedAddCommGroup (PParabolic.MixedGraph p (D := d.D) hD)
  exact PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18AdmissibleSpliceVNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  change NormedSpace ℝ (PParabolic.MixedGraph p (D := d.D) hD)
  exact PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18AdmissibleSpliceSpatialFinite {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
  isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18AdmissibleSpliceTimeFinite {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
  isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne

private theorem c18_obstacle_sections_to_product {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t) x)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Measurable ψ) (u : d.X)
    (hobs : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      ψ (x,t) ≤ (u.1 t).val.snd x) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ψ y ≤ P u y := by
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ | ψ y ≤ P u y} :=
    measurableSet_le hψ (Lp.stronglyMeasurable (P u)).measurable
  have hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      ψ (x,t) ≤ P u (x,t) := by
    filter_upwards [hobs, hP u] with t ht hp
    have hg : (u.1 t).val.fst.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
        (u.1 t).val.snd := (u.1 t).property
    filter_upwards [ht, hp, hg] with x hx hpx hgx
    have hpv : P u (x,t) = (u.1 t).val.snd x := by
      simpa only [PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue_apply] using hpx.trans hgx
    exact hx.trans_eq hpv.symm
  exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr hs)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_admissible_masked_splices {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (ψ2 : PParabolic.Space n × ℝ → ℝ) (hψsmooth : ContDiff ℝ (⊤ : ℕ∞) ψ2)
    (hψcompact : HasCompactSupport ψ2) (hψsupport : tsupport ψ2 ⊆ d.Q)
    (hψnonpos : ∀ y ∈ d.Q, ψ2 y ≤ 0)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t) x)
    (hG : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x)
    (w1 w2 : d.X)
    (horderS : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      d.psiExtension (x,t) ≤ ψ2 (x,t))
    (hobs1S : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      d.psiExtension (x,t) ≤ (w1.1 t).val.snd x)
    (hobs2S : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      ψ2 (x,t) ≤ (w2.1 t).val.snd x)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    ∃ dplus r v1 v2 : d.X,
      dplus = PParabolic.Obstacle.Internal.sourceTimePositivePart d.dimension_pos p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T d.T_pos (w1-w2) ∧
      (fun s : ℝ => r.1 s) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        (Set.Ioc 0 t.val).indicator (fun s => dplus.1 s) ∧
      v1 = w1-r ∧ v2 = w2+r ∧
      (G dplus : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        (fun y => if P w1 y > P w2 y then G w1 y - G w2 y else 0) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P v1 y) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ψ2 y ≤ P v2 y) := by
  have hs := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_splice_time_data d ψ2 hψsmooth hψcompact hψsupport hψnonpos
    horderS w1 w2 hobs1S hobs2S t.val t.property.1 t.property.2
  obtain ⟨dplus, r, v1, v2, hplus, hcut, hv1, hv2, hgrad, _hmin, _hmax,
    hobs1v, hobs2v⟩ := hs
  have hmask := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_joint_positive_gradient_mask_data d P G hP hG w1 w2 dplus hgrad
  have hadm1 := Wiener.Resolutivity.Obstacle.c18_obstacle_sections_to_product d P hP d.psiExtension
    d.psiExtension_smooth.continuous.measurable v1 hobs1v
  have hadm2 := Wiener.Resolutivity.Obstacle.c18_obstacle_sections_to_product d P hP ψ2
    hψsmooth.continuous.measurable v2 hobs2v
  exact ⟨dplus, r, v1, v2, hplus, hcut, hv1, hv2, hmask, hadm1, hadm2⟩

end Wiener.Resolutivity.Obstacle
end
