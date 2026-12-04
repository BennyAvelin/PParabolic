/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Obstacle.Shifted.OrderedObstacleComparison.AdmissibleSplice
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
public import PParabolic.Obstacle.Shifted.SourceGraphLattice.TimePositive
import PParabolic.Obstacle.Shifted.OrderedObstacleComparison.Combine
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18LocalizedXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18LocalizedSpatialFinite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
  isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18LocalizedTimeFinite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
  isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne

private theorem c18_sum_order_sections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (psi2 : PParabolic.Space n × ℝ → ℝ) (hpsi2 : Measurable psi2)
    (horder : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ psi2 y) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      d.psiExtension (x,t) ≤ psi2 (x,t) := by
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ | d.psiExtension y ≤ psi2 y} :=
    measurableSet_le d.psiExtension_smooth.continuous.measurable hpsi2
  exact (Measure.ae_ae_comm hm).mp ((Measure.ae_prod_iff_ae_ae hm).mp horder)

private theorem c18_sum_obstacle_sections {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t) x)
    (psi : PParabolic.Space n × ℝ → ℝ) (hpsi : Measurable psi) (u : d.X)
    (hobs : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, psi y ≤ P u y) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      psi (x,t) ≤ (u.1 t).val.snd x := by
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ | psi y ≤ P u y} :=
    measurableSet_le hpsi (Lp.stronglyMeasurable (P u)).measurable
  have hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      psi (x,t) ≤ P u (x,t) :=
    (Measure.ae_ae_comm hm).mp ((Measure.ae_prod_iff_ae_ae hm).mp hobs)
  filter_upwards [hs, hP u] with t ht hp
  have hg : (u.1 t).val.fst.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
      (u.1 t).val.snd := (u.1 t).property
  filter_upwards [ht, hp, hg] with x hx hpx hgx
  have hpv : P u (x,t) = (u.1 t).val.snd x := by
    simpa only [PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue_apply] using hpx.trans hgx
  exact hx.trans_eq hpv

private abbrev c18LocalizedResult {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (psi2 : PParabolic.Space n × ℝ → ℝ)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (w1 w2 : d.X) (du1 du2 : d.XStar)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) : Prop :=
  (∃ dplus r v1 v2 : d.X,
    dplus = PParabolic.Obstacle.Internal.sourceTimePositivePart d.dimension_pos p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T d.T_pos (w1-w2) ∧
    (fun s : ℝ => r.1 s) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (Set.Ioc 0 t.val).indicator (fun s => dplus.1 s) ∧
    v1 = w1-r ∧ v2 = w2+r ∧
    (G dplus : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (fun y => if P w1 y > P w2 y then G w1 y - G w2 y else 0) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P v1 y) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, psi2 y ≤ P v2 y) ∧
    ((∫ s, du1 s ((v1-w1).1 s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w1 y))
        (G (v1-w1) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≥
      ∫ y, d.q y * P (v1-w1) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    ((∫ s, du2 s ((v2-w2).1 s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w2 y))
        (G (v2-w2) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≥
      ∫ y, d.q y * P (v2-w2) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (∫ τ, (du1-du2) τ.val
      (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart d.dimension_pos p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ((w1-w2).1 τ.val))
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) +
    (∫ y in d.D ×ˢ Set.Ioo 0 t.val,
      (Set.indicator {y | P w1 y > P w2 y} (fun y =>
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w1 y) -
          PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w2 y))
          (G w1 y - G w2 y))) y ∂volume) ≤ 0)

private theorem c18_localized_vi_core {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (psi2 : PParabolic.Space n × ℝ → ℝ)
    (hpsi2_smooth : ContDiff ℝ (⊤ : ℕ∞) psi2)
    (hpsi2_compact : HasCompactSupport psi2)
    (hpsi2_support : tsupport psi2 ⊆ d.Q)
    (hpsi2_nonpos : ∀ y ∈ d.Q, psi2 y ≤ 0)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t) x)
    (hG : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x)
    (w1 w2 : d.X) (du1 du2 : d.XStar)
    (hVI1 : ∀ v : d.X, (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P v y) →
      (∫ s, du1 s ((v-w1).val s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w1 y))
          (G (v-w1) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≥
        ∫ y, d.q y * P (v-w1) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (hVI2 : ∀ v : d.X, (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, psi2 y ≤ P v y) →
      (∫ s, du2 s ((v-w2).val s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w2 y))
          (G (v-w2) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≥
        ∫ y, d.q y * P (v-w2) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (hobs1 : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P w1 y)
    (hobs2 : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, psi2 y ≤ P w2 y)
    (horder : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ psi2 y)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    c18LocalizedResult d psi2 P G w1 w2 du1 du2 t := by
  have horderS := c18_sum_order_sections d psi2 hpsi2_smooth.continuous.measurable horder
  have hobs1S := c18_sum_obstacle_sections d P hP d.psiExtension
    d.psiExtension_smooth.continuous.measurable w1 hobs1
  have hobs2S := c18_sum_obstacle_sections d P hP psi2
    hpsi2_smooth.continuous.measurable w2 hobs2
  obtain ⟨dplus, r, v1, v2, hplus, hcut, hv1, hv2, hmask, hadm1, hadm2⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_admissible_masked_splices d psi2 hpsi2_smooth hpsi2_compact
      hpsi2_support hpsi2_nonpos P G hP hG w1 w2 horderS hobs1S hobs2S t
  subst dplus
  have htest1 := hVI1 v1 hadm1
  have htest2 := hVI2 v2 hadm2
  have hle := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_combine_spliced_tests d P G hG w1 w2 r v1 v2 du1 du2
    htest1 htest2 hv1 hv2 t hcut hmask
  exact ⟨_, r, v1, v2, rfl, hcut, hv1, hv2, hmask, hadm1, hadm2,
    htest1, htest2, hle⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_localized_variational_inequality {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (psi2 : PParabolic.Space n × ℝ → ℝ)
    (hpsi2_smooth : ContDiff ℝ (⊤ : ℕ∞) psi2)
    (hpsi2_compact : HasCompactSupport psi2)
    (hpsi2_support : tsupport psi2 ⊆ d.Q)
    (hpsi2_nonpos : ∀ y ∈ d.Q, psi2 y ≤ 0)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t) x)
    (hG : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x)
    (w1 w2 : d.X) (du1 du2 : d.XStar)
    (hVI1 : ∀ v : d.X, (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P v y) →
      (∫ s, du1 s ((v-w1).val s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w1 y))
          (G (v-w1) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≥
        ∫ y, d.q y * P (v-w1) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (hVI2 : ∀ v : d.X, (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, psi2 y ≤ P v y) →
      (∫ s, du2 s ((v-w2).val s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w2 y))
          (G (v-w2) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≥
        ∫ y, d.q y * P (v-w2) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (hobs1 : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P w1 y)
    (hobs2 : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, psi2 y ≤ P w2 y)
    (horder : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ psi2 y)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    (∃ dplus r v1 v2 : d.X,
    dplus = PParabolic.Obstacle.Internal.sourceTimePositivePart d.dimension_pos p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T d.T_pos (w1-w2) ∧
    (fun s : ℝ => r.1 s) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (Set.Ioc 0 t.val).indicator (fun s => dplus.1 s) ∧
    v1 = w1-r ∧ v2 = w2+r ∧
    (G dplus : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (fun y => if P w1 y > P w2 y then G w1 y - G w2 y else 0) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P v1 y) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, psi2 y ≤ P v2 y) ∧
    ((∫ s, du1 s ((v1-w1).1 s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w1 y))
        (G (v1-w1) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≥
      ∫ y, d.q y * P (v1-w1) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    ((∫ s, du2 s ((v2-w2).1 s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w2 y))
        (G (v2-w2) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≥
      ∫ y, d.q y * P (v2-w2) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (∫ τ, (du1-du2) τ.val
      (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart d.dimension_pos p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ((w1-w2).1 τ.val))
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) +
    (∫ y in d.D ×ˢ Set.Ioo 0 t.val,
      (Set.indicator {y | P w1 y > P w2 y} (fun y =>
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w1 y) -
          PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w2 y))
          (G w1 y - G w2 y))) y ∂volume) ≤ 0) :=
  Wiener.Resolutivity.Obstacle.c18_localized_vi_core d psi2 hpsi2_smooth hpsi2_compact hpsi2_support hpsi2_nonpos
    P G hP hG w1 w2 du1 du2 hVI1 hVI2 hobs1 hobs2 horder t

end Wiener.Resolutivity.Obstacle
end
