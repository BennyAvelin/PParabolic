/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
public import PParabolic.Obstacle.Shifted.SourceGraphLattice.TimePositive
import PParabolic.Obstacle.Shifted.OrderedObstacleComparison.LocalizedVI
import PParabolic.Obstacle.Shifted.OrderedObstacleComparison.Energy
import PParabolic.Obstacle.Shifted.OrderedObstacleComparison.PathOrder
import PParabolic.Obstacle.Shifted.OrderedObstacleComparison.MaskedFlux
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18EnergySplicesXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18EnergySplicesGraphNormedAdd {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18EnergySplicesGraphNormedSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18EnergySplicesDualNormedAdd {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18EnergySplicesDualNormedSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance


private theorem c18_energy_at_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (v : Lp ℝ 2 μ) :
    PParabolic.Analysis.Internal.Analysis.positivePartEnergy v 0 = (1 / 2 : ℝ) * ‖Lp.posPart v‖ ^ 2 := by
  exact congrArg (fun z : Lp ℝ 2 μ => (1 / 2 : ℝ) * ‖Lp.posPart z‖ ^ 2) (sub_zero v)

private abbrev c18EnergySpliceResult {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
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

private abbrev c18EnergySplicesResult {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (psi2 : PParabolic.Space n × ℝ → ℝ)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (w1 w2 : d.X) (du1 du2 : d.XStar)
    (U1 U2 : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, PParabolic.FunctionSpaces.ValueLp d.D)) : Prop :=
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
        c18EnergySpliceResult d psi2 P G w1 w2 du1 du2 t ∧
        (∫ τ, (du1-du2) τ.val
          (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart d.dimension_pos p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ((w1-w2).val τ.val))
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) =
          (1 / 2 : ℝ) * ‖Lp.posPart (U1 t-U2 t)‖ ^ 2 ∧
        (0 ≤ ∫ y in d.D ×ˢ Set.Ioo 0 t.val,
          (Set.indicator {y | P w1 y > P w2 y} (fun y =>
            inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w1 y) -
              PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w2 y)) (G w1 y-G w2 y))) y ∂volume) ∧
        Lp.posPart (U1 t-U2 t) = 0) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, P w1 y ≤ P w2 y)

private theorem c18_energy_splices_core {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (psi2 : PParabolic.Space n × ℝ → ℝ)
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
    (U1 U2 : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, PParabolic.FunctionSpaces.ValueLp d.D))
    (hU1 : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w1.val t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] fun t => U1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (hU2 : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w2.val t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] fun t => U2 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (h01 : U1 (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0)
    (h02 : U2 (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0)
    (hw1 :
      ∀ (z : PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) (φ : ℝ → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            (((du1 : PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) :
              ℝ → StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) t.val) z * φ t.val
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
            -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
              inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w1.val t.val))
                (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) z) * deriv φ t.val
                  ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
    (hw2 :
      ∀ (z : PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) (φ : ℝ → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            (((du2 : PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) :
              ℝ → StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) t.val) z * φ t.val
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
            -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
              inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w2.val t.val))
                (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) z) * deriv φ t.val
                  ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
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
    (horder : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ psi2 y) :
    c18EnergySplicesResult d psi2 P G w1 w2 du1 du2 U1 U2 := by
  have hpacks (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
      c18EnergySpliceResult d psi2 P G w1 w2 du1 du2 t :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_localized_variational_inequality d psi2 hpsi2_smooth hpsi2_compact
      hpsi2_support hpsi2_nonpos P G hP hG w1 w2 du1 du2
      hVI1 hVI2 hobs1 hobs2 horder t
  have he := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_difference_energy d.dimension_pos p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T_pos
    w1 w2 du1 du2 U1 U2 hU1 hU2 h01 h02 hw1 hw2
  have hnonneg (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_masked_flux_nonnegative d (fun y => P w1 y) (fun y => P w2 y)
      (fun y => G w1 y) (fun y => G w2 y) t.val
  have hzeroE (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U1-U2) t) 0 = 0 := by
    rcases hpacks t with ⟨dplus, r, v1, v2, hpack⟩
    have hle := hpack.2.2.2.2.2.2.2.2.2
    have henergy := he.2 t
    have hn := hnonneg t
    have ht := (le_add_of_nonneg_right hn).trans hle
    exact le_antisymm (henergy.le.trans ht)
      (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_nonneg _ _)
  have heval (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) : (U1-U2) t = U1 t-U2 t := rfl
  have hpos (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) : Lp.posPart (U1 t-U2 t) = 0 := by
    have hle := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mp (hzeroE t)
    have hz := (PParabolic.Analysis.Internal.Analysis.positivePart_sub_eq_zero_iff _ _).mpr hle
    simp only [sub_zero] at hz
    exact (congrArg Lp.posPart (heval t)).symm.trans hz
  have hord := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_product_order_of_path_energy d P hP w1 w2 (U1-U2) he.1 hzeroE
  refine ⟨?_, hord⟩
  intro t
  refine ⟨hpacks t, ?_, hnonneg t, hpos t⟩
  have hnorm := congrArg
    (fun z : PParabolic.FunctionSpaces.ValueLp d.D => (1 / 2 : ℝ) * ‖Lp.posPart z‖ ^ 2) (heval t)
  exact (he.2 t).symm.trans ((c18_energy_at_zero _ ((U1-U2) t)).trans hnorm)
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_energy_comparison_from_splices {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (psi2 : PParabolic.Space n × ℝ → ℝ)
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
    (U1 U2 : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, PParabolic.FunctionSpaces.ValueLp d.D))
    (hU1 : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w1.val t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] fun t => U1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (hU2 : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w2.val t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] fun t => U2 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (h01 : U1 (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0)
    (h02 : U2 (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0)
    (hw1 :
      ∀ (z : PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) (φ : ℝ → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            (((du1 : PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) :
              ℝ → StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) t.val) z * φ t.val
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
            -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
              inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w1.val t.val))
                (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) z) * deriv φ t.val
                  ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
    (hw2 :
      ∀ (z : PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) (φ : ℝ → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            (((du2 : PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) :
              ℝ → StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) t.val) z * φ t.val
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
            -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
              inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w2.val t.val))
                (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) z) * deriv φ t.val
                  ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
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
    (horder : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ psi2 y) :
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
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
          (G w1 y - G w2 y))) y ∂volume) ≤ 0) ∧
        (∫ τ, (du1-du2) τ.val
          (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart d.dimension_pos p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ((w1-w2).val τ.val))
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) =
          (1 / 2 : ℝ) * ‖Lp.posPart (U1 t-U2 t)‖ ^ 2 ∧
        (0 ≤ ∫ y in d.D ×ˢ Set.Ioo 0 t.val,
          (Set.indicator {y | P w1 y > P w2 y} (fun y =>
            inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w1 y) -
              PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w2 y)) (G w1 y-G w2 y))) y ∂volume) ∧
        Lp.posPart (U1 t-U2 t) = 0) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, P w1 y ≤ P w2 y) :=
  Wiener.Resolutivity.Obstacle.c18_energy_splices_core d psi2 hpsi2_smooth hpsi2_compact hpsi2_support hpsi2_nonpos
    P G hP hG w1 w2 du1 du2 U1 U2 hU1 hU2 h01 h02 hw1 hw2
    hVI1 hVI2 hobs1 hobs2 horder

end Wiener.Resolutivity.Obstacle
end
