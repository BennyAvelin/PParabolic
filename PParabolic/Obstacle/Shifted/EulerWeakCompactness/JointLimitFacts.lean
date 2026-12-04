/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.StepOneGrouped
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.Joint
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.JointObstacleBarrier
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.WeakStarConversion
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.UniformPenaltyEstimates
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentTypesProjection
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentCanonicalMaps
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentSourceEnergy
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ObstacleLevelTestingData
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ApproximationPathStatement
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentExtraction
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentOnWitnesses
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section

namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped ENNReal Topology

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XModule PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarNormedAddCommGroup
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarNormedSpace PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarModule

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDStep2Output {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (uLimit : d.X) (duLimit : d.XStar) (U : ℕ → ℝ → d.H) (sigma : ℕ → ℕ) : Prop :=
  (∀ (w : d.V) (φ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
    (∫ t, duLimit t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      -(∫ t, inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T uLimit t)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
        deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
  (∃ ULimit : ℝ → d.H,
    ContinuousOn ULimit (Set.Icc 0 d.T) ∧ ULimit 0 = 0 ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ULimit t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T uLimit t) ∧
    (∀ t, 0 ≤ t → t ≤ d.T → ∀ L : StrongDual ℝ d.H,
      Tendsto (fun k => L (U (sigma k) t)) atTop (𝓝 (L (ULimit t)))))

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentD_C9Step1Output {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ) (uk : ℕ → d.X) (k : ℕ) : Prop :=
  ∃ v : d.X, ∃ V : ℝ → d.H,
    ContinuousOn V (Set.Icc 0 d.T) ∧ V 0 = 0 ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      V t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T v t) ∧
    (∀ t, 0 ≤ t → t ≤ d.T →
      ∃ w : d.X, ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        w.val s = if s ∈ Set.Ioo 0 t then v.val s else 0) ∧
    (∀ᵐ y ∂volume.restrict d.Q,
      P v y = max (d.psiExtension y - P (uk k) y - epsilon k) 0) ∧
    (∀ᵐ y ∂volume.restrict d.Q,
      P v y > 0 → -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (P (uk k) y - d.psiExtension y) = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
    (∀ᵐ y ∂volume.restrict d.Q,
      G v y = if P v y > 0 then
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - G (uk k) y else 0) ∧
    (∀ t, 0 ≤ t → t ≤ d.T →
      (1 / 2 : ℝ) * ‖V t‖ ^ 2 +
        ∫ y in (d.D ×ˢ Set.Ioo 0 t),
          if P v y > 0 then
            inner ℝ
              (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y) -
                PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (uk k) y))
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - G (uk k) y)
          else 0 ∂volume =
        ∫ y in (d.D ×ˢ Set.Ioo 0 t),
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y - max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y ∂volume ∧
        ∫ y in (d.D ×ˢ Set.Ioo 0 t),
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y - max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y ∂volume ≤ 0)

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentD_C9BarrierOutput {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ) (uk : ℕ → d.X) (k : ℕ) : Prop :=
  ∃ v : d.X, ∃ V : ℝ → d.H,
    ContinuousOn V (Set.Icc 0 d.T) ∧ V 0 = 0 ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      V t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T v t) ∧
    (∀ᵐ y ∂volume.restrict d.Q,
      P v y = max (d.psiExtension y - P (uk k) y - epsilon k) 0) ∧
    (∀ t, 0 ≤ t → t ≤ d.T →
      (1 / 2 : ℝ) * ‖V t‖ ^ 2 +
        ∫ y in (d.D ×ˢ Set.Ioo 0 t),
          if P v y > 0 then
            inner ℝ
              (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y) -
                PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (uk k) y))
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - G (uk k) y)
          else 0 ∂volume =
        ∫ y in (d.D ×ˢ Set.Ioo 0 t),
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y - max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y ∂volume ∧
        ∫ y in (d.D ×ˢ Set.Ioo 0 t),
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y - max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y ∂volume ≤ 0)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentD_applyStep2
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (hC10 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C10Full d)
    (epsilon : ℕ → ℝ) (hepsilon : ∀ k, 0 < epsilon k)
    (hepsilon_zero : Tendsto epsilon atTop (𝓝 0))
    (u : ℕ → d.X) (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H)
    (xi : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (R : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (hR : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualLpFacts d R)
    (hXi : ∀ k, (xi k : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d (u k) y))
    (hMu : ∀ k, (mu k : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d (u k) y - d.psiExtension y))
    (hC7 : ∀ k, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data d (epsilon k) (u k) (du k) (U k))
    (hC9 : ∀ k, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data d (epsilon k) (u k) (du k) (U k) →
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C9Data d (epsilon k) (u k) (mu k) R)
    (uLimit : d.X) (duLimit : d.XStar)
    (xiLimit : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (muLimit : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (sigma : ℕ → ℕ)
    (hStep1Body : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDStep1Body d u du xi mu R
      uLimit duLimit xiLimit muLimit sigma) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDStep2Output d uLimit duLimit U sigma := by
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDStep2Output
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_apply_fixed_witnesses d hC10 epsilon hepsilon hepsilon_zero
    u du U xi mu R hR hXi hMu hC7 hC9
    uLimit duLimit xiLimit muLimit sigma hStep1Body

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDMapFacts {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : Prop :=
  (∀ v : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d v (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (v.val t) x) ∧
  (∀ v : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d v (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (v.val t) x)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentE_mapFacts {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDMapFacts d := by
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDMapFacts
  exact ⟨PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_value_sections d, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_gradient_sections d⟩

private theorem c11ParentE_muOrder {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (R : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hR : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualLpFacts d R)
    (muLimit : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hMuNonneg : 0 ≤ muLimit) (hMuBound : muLimit ≤ Lp.posPart R) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      0 ≤ muLimit y ∧ muLimit y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y := by
  have hRfun := hR.2.1
  have hPosPart := hR.2.2.2.2.2.2.2.1
  have hMuNonnegAE : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, 0 ≤ muLimit y :=
    (Lp.coeFn_nonneg muLimit).mpr hMuNonneg
  have hMuBoundAE : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      muLimit y ≤ Lp.posPart R y := (Lp.coeFn_le muLimit (Lp.posPart R)).mpr hMuBound
  have hResidualPositivePart : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      Lp.posPart R y = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y := by
    filter_upwards [hPosPart, hRfun] with y hFormula hResidual
    calc
      Lp.posPart R y = max (R y) 0 := hFormula
      _ = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 := by rw [hResidual]
      _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y := rfl
  filter_upwards [hMuNonnegAE, hMuBoundAE, hResidualPositivePart]
    with y h0 hle hres
  exact ⟨h0, hle.trans_eq hres⟩

private theorem c11ParentI_map_exists₂ {E F : Type*} {P Q : E → F → Prop}
    (f : ∀ e v, P e v → Q e v) (h : ∃ e v, P e v) : ∃ e v, Q e v := by
  rcases h with ⟨e, v, h⟩
  exact ⟨e, v, f e v h⟩

private theorem c11ParentI_drop_energy_fields {A B C D E F G H : Prop}
    (h : A ∧ B ∧ C ∧ D ∧ E ∧ F ∧ G ∧ H) : A ∧ B ∧ C ∧ E ∧ H :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentE_makeC9Step1 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℕ → ℝ) (hepsilon : ∀ k, 0 < epsilon k)
    (u : ℕ → d.X) (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H)
    (hC7 : ∀ k, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data d (epsilon k) (u k) (du k) (U k)) :
    ∀ k, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentD_C9Step1Output d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d)
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d) epsilon u k ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentD_C9BarrierOutput d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d)
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d) epsilon u k := by
  intro k
  have hFull := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_source_energy d (epsilon k) (hepsilon k)
    (u k) (du k) (U k) (hC7 k)
  have hBarrier := Wiener.Resolutivity.Obstacle.c11ParentI_map_exists₂
    (fun _ _ hData => Wiener.Resolutivity.Obstacle.c11ParentI_drop_energy_fields hData) hFull
  exact ⟨hFull, hBarrier⟩

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDJointStep2Input {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (uLimit : d.X) (duLimit : d.XStar) (U : ℕ → ℝ → d.H) : Prop :=
  ∃ ULimit : ℝ → d.H,
    ContinuousOn ULimit (Set.Icc 0 d.T) ∧ ULimit 0 = 0 ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ULimit t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T uLimit t) ∧
    (∀ t, 0 ≤ t → t ≤ d.T → ∀ L : StrongDual ℝ d.H,
      Tendsto (fun k => L (U k t)) atTop (𝓝 (L (ULimit t)))) ∧
      (∀ (w : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, duLimit t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T uLimit t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T))

@[irreducible] def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDStep1JointFacts {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : ℕ → d.X) (du : ℕ → d.XStar)
    (xi : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (uLimit : d.X) (duLimit : d.XStar)
    (xiLimit : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (muLimit : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (sigma : ℕ → ℕ) : Prop :=
  (∀ L : StrongDual ℝ d.X,
    Tendsto (fun k => L (u (sigma k))) atTop (𝓝 (L uLimit))) ∧
  (∀ L : StrongDual ℝ
      (Lp (StrongDual ℝ (PParabolic.MixedGraph p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)),
    Tendsto (fun k => L (du (sigma k))) atTop (𝓝 (L duLimit))) ∧
  (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
    Tendsto (fun k => L (xi (sigma k))) atTop (𝓝 (L xiLimit))) ∧
  (∀ g : PParabolic.Space n × ℝ → ℝ, MemLp g 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) →
    Tendsto (fun k => ∫ y, mu (sigma k) y * g y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
      atTop (𝓝 (∫ y, muLimit y * g y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) ∧
  (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
    0 ≤ muLimit y ∧ muLimit y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentI_jointFacts_def {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : ℕ → d.X) (du : ℕ → d.XStar)
    (xi : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (uLimit : d.X) (duLimit : d.XStar)
    (xiLimit : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (muLimit : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (sigma : ℕ → ℕ) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDStep1JointFacts d u du xi mu uLimit duLimit xiLimit muLimit sigma =
      ((∀ L : StrongDual ℝ d.X,
    Tendsto (fun k => L (u (sigma k))) atTop (𝓝 (L uLimit))) ∧
  (∀ L : StrongDual ℝ
      (Lp (StrongDual ℝ (PParabolic.MixedGraph p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)),
    Tendsto (fun k => L (du (sigma k))) atTop (𝓝 (L duLimit))) ∧
  (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
    Tendsto (fun k => L (xi (sigma k))) atTop (𝓝 (L xiLimit))) ∧
  (∀ g : PParabolic.Space n × ℝ → ℝ, MemLp g 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) →
    Tendsto (fun k => ∫ y, mu (sigma k) y * g y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
      atTop (𝓝 (∫ y, muLimit y * g y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) ∧
  (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
    0 ≤ muLimit y ∧ muLimit y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y)) := by
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDStep1JointFacts
  rfl

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentI_jointFacts {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : ℕ → d.X) (du : ℕ → d.XStar)
    (xi : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (uLimit : d.X) (duLimit : d.XStar)
    (xiLimit : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (muLimit : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (sigma : ℕ → ℕ)
    (R : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hR : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualLpFacts d R)
    (hBody : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDStep1Body d u du xi mu R
      uLimit duLimit xiLimit muLimit sigma) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDStep1JointFacts d u du xi mu
      uLimit duLimit xiLimit muLimit sigma := by
  have hWeakMu := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_weakStar_to_memLp_tests d mu sigma muLimit hBody.2.2.2.2.2.2
  have hOrder := Wiener.Resolutivity.Obstacle.c11ParentE_muOrder d R hR muLimit
    hBody.2.2.2.2.1 hBody.2.2.2.2.2.1
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDStep1JointFacts
  exact ⟨hBody.2.1, hBody.2.2.1, hBody.2.2.2.1, hWeakMu, hOrder⟩


end Wiener.Resolutivity.Obstacle
end
