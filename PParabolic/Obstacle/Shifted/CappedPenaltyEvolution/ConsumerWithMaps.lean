/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
import PParabolic.Existence.Rothe.Legacy.EulerScheme
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import PParabolic.Equation.Weak.Basic.Adapters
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
open MeasureTheory Set Wiener.Evolution
open scoped ENNReal Topology
attribute [local irreducible] PParabolic.MixedGraph PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7MapsAdapterXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d).toModule
private def c7MapsClamp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ℝ → PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T := fun r =>
  ⟨min d.T (max 0 r), le_min d.T_pos.le (le_max_left 0 r), min_le_left _ _⟩
private theorem c7MapsClamp_continuous {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Continuous (c7MapsClamp d) :=
  (continuous_const.min (continuous_const.max continuous_id)).subtype_mk
    (fun r => ⟨le_min d.T_pos.le (le_max_left 0 r), min_le_left _ _⟩)
private theorem c7MapsClamp_eq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) : c7MapsClamp d t.val = t := by
  apply Subtype.ext
  exact (min_eq_right (show max 0 t.val ≤ d.T by
    rw [max_eq_right t.property.1]; exact t.property.2)).trans (max_eq_right t.property.1)
private theorem c7EquationBeta {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (u : d.X) (du : d.XStar)
    (V : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (heq : ∀ w : d.X,
      (∫ t, du.1 t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y)) (G w y) +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V u y - d.psiExtension y) * V w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ y, d.q y * V w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :
  ∀ w : d.X,
      (∫ t, du.1 t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y)) (G w y) +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
            (V u y - d.psiExtension y) * V w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ y, d.q y * V w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  have hbeta (y : PParabolic.Space n × ℝ) (z : ℝ) : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y z =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun a => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d a) 0) y z := by
    rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta_eq_source]
    rfl
  intro w
  have hInt : (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y)) (G w y) +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V u y - d.psiExtension y) * V w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y)) (G w y) +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun a => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d a) 0) y
          (V u y - d.psiExtension y) * V w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    apply integral_congr_ae
    filter_upwards [] with y
    exact congrArg (fun z : ℝ =>
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y)) (G w y) + z * V w y)
      (hbeta y (V u y - d.psiExtension y))
  exact (congrArg (fun z : ℝ => (∫ t, du.1 t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) + z)
    hInt.symm).trans (heq w)

private theorem c7MapsEquation {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (u : d.X) (du : d.XStar)
    (V : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (heq : ∀ w : d.X,
      (∫ t, du.1 t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y)) (G w y) +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V u y - d.psiExtension y) * V w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ y, d.q y * V w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (Pmap : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gmap : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hVP : V = Pmap) (hGG : G = Gmap) :
    ∀ w : d.X,
      (∫ t, du.1 t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y)) (Gmap w y) +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
            (Pmap u y - d.psiExtension y) * Pmap w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ y, d.q y * Pmap w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  subst Pmap
  subst Gmap
  exact c7EquationBeta d epsilon u du V G heq
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7_consumer_data_with_maps {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (_he : 0 < epsilon)
    (u : d.X) (du : d.XStar) (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H))
    (V : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hder : PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d u du)
    (hrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    (hzero : U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0)
    (_hV : ∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      V w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t) x)
    (_hG : ∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) x)
    (heq : ∀ w : d.X,
      (∫ t, du.1 t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y)) (G w y) +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V u y - d.psiExtension y) * V w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ y, d.q y * V w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (Pmap : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gmap : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hVP : V = Pmap) (hGG : G = Gmap) :
    let C7Data : ℝ → PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →
        PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T → (ℝ → d.H) → Prop :=
      fun epsilon u du U =>
        ContinuousOn U (Set.Icc 0 d.T) ∧
        U 0 = 0 ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
          U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t) ∧
        (∀ (w : d.V) (φ : ℝ → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo 0 d.T →
          (∫ t, du t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
            -(∫ t, inner ℝ
              (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
              deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
        (∀ v : d.X,
          (∫ t, du t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
            ∫ y, (inner ℝ
              (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y)) (Gmap v y) +
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
                (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
                (Pmap u y - d.psiExtension y) * Pmap v y)
              ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
            ∫ y, d.q y * Pmap v y ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    ∃ Ureal : ℝ → d.H,
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, Ureal t.val = U t) ∧ C7Data epsilon u du Ureal := by
  intro C7Data
  let Ureal : ℝ → d.H := fun t => U (Wiener.Resolutivity.Obstacle.c7MapsClamp d t)
  have hUreal (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) : Ureal t.val = U t :=
    congrArg U (Wiener.Resolutivity.Obstacle.c7MapsClamp_eq d t)
  have hUcont : ContinuousOn Ureal (Icc 0 d.T) :=
    (U.continuous.comp (Wiener.Resolutivity.Obstacle.c7MapsClamp_continuous d)).continuousOn
  have hUzero : Ureal 0 = 0 := (hUreal (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos)).trans hzero
  have hInclusion := PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u
  have hUae : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      Ureal t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
    have hinc := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hInclusion
    filter_upwards [hrep, hinc] with t hr hi
    exact (hUreal (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).trans (hr.symm.trans hi.symm)
  refine ⟨Ureal, hUreal, hUcont, hUzero, hUae, ?_, ?_⟩
  · intro w φ hφ hc hs
    have hright : (∫ t, inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) * deriv φ t
        ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        (∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) * deriv φ t
          ∂PParabolic.FunctionSpaces.timeMeasure d.T) := by
      apply integral_congr_ae
      filter_upwards [hInclusion] with t ht
      exact congrArg (fun z : d.H => inner ℝ z
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) * deriv φ t) ht.symm
    exact (hder w φ hφ hc hs).trans (congrArg Neg.neg hright)
  · exact Wiener.Resolutivity.Obstacle.c7MapsEquation d epsilon u du V G heq Pmap Gmap hVP hGG
end Wiener.Resolutivity.Obstacle
end
