/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Uniqueness of source solutions with the same lift. -/
module

import PParabolic.Analysis.Exponent
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingStep
import PParabolic.FunctionSpaces.ParabolicSobolev.Graph
public import PParabolic.Existence.Resolutivity.Dirichlet.OrderedLiftComparison.EnergyObjects
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Defs.Basic

import PParabolic.Existence.CauchyDirichlet.GraphSpacePoincareAndShiftedFlux
import PParabolic.FunctionSpaces.ParabolicSobolev.BoundedOpenEnergyPath
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.FluxBalance
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


@[expose] public section

open Filter MeasureTheory Set Wiener.Evolution Wiener.Replacement
open scoped ENNReal Topology

noncomputable section

namespace Wiener.Resolutivity.Dirichlet

private theorem dd12_graphGradient_sub_ae {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (w₁ w₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (w₁ t - w₂ t) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (w₁ t) x - PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (w₂ t) x) := by
  change ((w₁ t).val.fst.val.snd : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) -
      ((w₂ t).val.fst.val.snd : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D] _
  exact Lp.coeFn_sub _ _

private theorem dd12_flux_pairing_eq_spatial_integral {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (w₁ w₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (t : PParabolic.FunctionSpaces.Evolution.Time a b)
    (hgrad₁ : MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F w₁ t) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (hgrad₂ : MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F w₂ t) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₁ t (w₁ t - w₂ t) -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₂ t (w₁ t - w₂ t) =
      ∫ x, inner ℝ
        (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F w₁ t x) -
          PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F w₂ t x))
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F w₁ t x - PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F w₂ t x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  let g₁ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F w₁ t
  let g₂ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F w₂ t
  let h := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (w₁ t - w₂ t)
  have htest : MemLp h p.q (PParabolic.FunctionSpaces.spatialMeasure D) := by
    exact Lp.memLp ((w₁ t - w₂ t).val.fst.val.snd)
  have hi₁ : Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (g₁ x)) (h x))
      (PParabolic.FunctionSpaces.spatialMeasure D) := PParabolic.Equation.Internal.integrable_pFlux_inner p hgrad₁ htest
  have hi₂ : Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (g₂ x)) (h x))
      (PParabolic.FunctionSpaces.spatialMeasure D) := PParabolic.Equation.Internal.integrable_pFlux_inner p hgrad₂ htest
  have hgrad : h =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => g₁ x - g₂ x) := by
    filter_upwards [dd12_graphGradient_sub_ae p hD w₁ w₂ t] with x hx
    calc
      h x = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (w₁ t) x - PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (w₂ t) x := hx
      _ = (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (w₁ t) x +
            PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) -
          (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (w₂ t) x +
            PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by abel
      _ = g₁ x - g₂ x := by simp [g₁, g₂, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient]
  calc
    _ = (∫ x, inner ℝ (PParabolic.Equation.pFlux p (g₁ x)) (h x) ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p (g₂ x)) (h x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      rfl
    _ = ∫ x, inner ℝ (PParabolic.Equation.pFlux p (g₁ x)) (h x) -
        inner ℝ (PParabolic.Equation.pFlux p (g₂ x)) (h x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      rw [integral_sub hi₁ hi₂]
    _ = ∫ x, inner ℝ (PParabolic.Equation.pFlux p (g₁ x) - PParabolic.Equation.pFlux p (g₂ x))
        (g₁ x - g₂ x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [hgrad] with x hx
      rw [hx]
      simp only [inner_sub_left]

private theorem dd12_difference_graphDerivative
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} (U₁ U₂ : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hd₁ : MemLp d₁ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd₂ : MemLp d₂ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hderiv₁ : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2GraphDerivative p hD U₁ d₁)
    (hderiv₂ : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2GraphDerivative p hD U₂ d₂) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2GraphDerivative p hD (U₁ - U₂) (fun t => d₁ t - d₂ t) :=
  PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2_graphDerivative_sub p hD U₁ U₂ d₁ d₂ hd₁ hd₂ hderiv₁ hderiv₂

private theorem dd12_innerIntegral_replace
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} (w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (W : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hpathRep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => W.interior t))
    (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      inner ℝ (W.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  apply integral_congr_ae
  filter_upwards [hpathRep] with t ht
  rw [← ht]

private theorem dd12_difference_pathRep
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} (w₁ w₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (U₁ U₂ : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hrep₁ : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w₁ t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => U₁.interior t))
    (hrep₂ : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w₂ t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => U₂.interior t)) :
    (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w₁ t - w₂ t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => (U₁ - U₂).interior t) := by
  filter_upwards [hrep₁, hrep₂] with t h₁ h₂
  simp [PParabolic.FunctionSpaces.Evolution.HPath.interior, map_sub, h₁, h₂]

private theorem dd12_difference_sourceA3
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b)
    (w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweak : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    ∃! U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, PParabolic.FunctionSpaces.ValueLp D),
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b]
        (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
        PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U s) =
          ∫ τ, d τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
        (1 / 2 : ℝ) * ‖U t‖ ^ 2 - (1 / 2 : ℝ) * ‖U s‖ ^ 2 =
          ∫ τ, d τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  exact PParabolic.FunctionSpaces.Internal.Resolutivity.Dirichlet.sourceA3_bounded_open_parent hn p D hD hDb hab hw hd hweak

private theorem dd12_A3_energy_for_difference
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b)
    (w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (W : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hpathRep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => W.interior t))
    (hweak : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hWinit : W (PParabolic.FunctionSpaces.Evolution.initialTime hab) = 0) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (1 / 2 : ℝ) * ‖W t‖ ^ 2 = ∫ τ, d τ (w τ)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t := by
  obtain ⟨U, hA3, _hA3Unique⟩ :=
    dd12_difference_sourceA3 hn p hD hDb hab w d hw hd hweak
  have hUeqW : U = W :=
    PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hab U W (hA3.1.symm.trans hpathRep)
  intro t
  have h := hA3.2.2 (PParabolic.FunctionSpaces.Evolution.initialTime hab) t (by simpa using t.property.1)
  rw [hUeqW, hWinit] at h
  simpa using h

private theorem dd12_weak_from_graphDerivative
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} (w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)) (W : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hpathRep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => W.interior t))
    (hderiv : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2GraphDerivative p hD W d) :
    ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  intro v φ hφ hc hsupport
  have hraw := hderiv.test v φ hφ hc hsupport
  have hreplace := dd12_innerIntegral_replace p hD w W hpathRep v φ
  have hraw' :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        inner ℝ (W.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    linarith [hraw]
  calc
    _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        inner ℝ (W.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := hraw'
    _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
      congrArg (fun z : ℝ => -z) hreplace

private theorem dd12_difference_energy_identity
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b)
    (w₁ w₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (U₁ U₂ : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hw₁ : MemLp w₁ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hw₂ : MemLp w₂ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd₁ : MemLp d₁ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd₂ : MemLp d₂ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hrep₁ : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w₁ t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => U₁.interior t))
    (hrep₂ : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w₂ t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => U₂.interior t))
    (hderiv₁ : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2GraphDerivative p hD U₁ d₁)
    (hderiv₂ : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2GraphDerivative p hD U₂ d₂)
    (hinit₁ : U₁ (PParabolic.FunctionSpaces.Evolution.initialTime hab) = 0)
    (hinit₂ : U₂ (PParabolic.FunctionSpaces.Evolution.initialTime hab) = 0) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (1 / 2 : ℝ) * ‖(U₁ - U₂) t‖ ^ 2 =
        ∫ τ, (d₁ τ - d₂ τ) (w₁ τ - w₂ τ)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t := by
  let w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD := fun t => w₁ t - w₂ t
  let d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD) := fun t => d₁ t - d₂ t
  let W : PParabolic.FunctionSpaces.Evolution.HPath D a b := U₁ - U₂
  have hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    change MemLp (fun t => w₁ t - w₂ t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
    exact @MemLp.sub (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) _
      (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) w₁ w₂ hw₁ hw₂
  have hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    change MemLp (fun t => d₁ t - d₂ t) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
    exact @MemLp.sub (PParabolic.FunctionSpaces.Evolution.Time a b)
      (StrongDual ℝ (PParabolic.MixedGraph p hD))
      _ (inferInstance : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) d₁ d₂ hd₁ hd₂
  have hpathRep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => W.interior t) := by
    simpa [w, W] using dd12_difference_pathRep p hD w₁ w₂ U₁ U₂ hrep₁ hrep₂
  have hderiv := dd12_difference_graphDerivative p hD U₁ U₂ d₁ d₂
    hd₁ hd₂ hderiv₁ hderiv₂
  have hweak := dd12_weak_from_graphDerivative p hD w d W hpathRep hderiv
  have hWinit : W (PParabolic.FunctionSpaces.Evolution.initialTime hab) = 0 := by
    change U₁ (PParabolic.FunctionSpaces.Evolution.initialTime hab) -
      U₂ (PParabolic.FunctionSpaces.Evolution.initialTime hab) = 0
    rw [hinit₁, hinit₂, sub_self]
  simpa [W, d, w] using
    (dd12_A3_energy_for_difference hn p hD hDb hab w d W hw hd hpathRep hweak hWinit)

private theorem dd12_liftSpatialGradient_memLp
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) :
    MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F · t) p.q (PParabolic.FunctionSpaces.spatialMeasure D) := by
  obtain ⟨L, hL⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.exists_dd2_smooth_lift_sobolev_profile p hD hDb F
  exact (memLp_congr_ae (hL t).2).mp (Lp.memLp (L t).val.snd)

private theorem dd12_flux_pairing_nonneg_at
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (w₁ w₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
    0 ≤ PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₁ t (w₁ t - w₂ t) -
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₂ t (w₁ t - w₂ t) := by
  let g₁ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F w₁ t
  let g₂ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F w₂ t
  have hLiftSpatial : MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F · (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) p.q
      (PParabolic.FunctionSpaces.spatialMeasure D) :=
    dd12_liftSpatialGradient_memLp p hD hDb F (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hgrad₁ : MemLp g₁ p.q (PParabolic.FunctionSpaces.spatialMeasure D) := by
    dsimp [g₁, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient]
    exact (Lp.memLp ((w₁ t).val.fst.val.snd)).add hLiftSpatial
  have hgrad₂ : MemLp g₂ p.q (PParabolic.FunctionSpaces.spatialMeasure D) := by
    dsimp [g₂, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient]
    exact (Lp.memLp ((w₂ t).val.fst.val.snd)).add hLiftSpatial
  have hpair := dd12_flux_pairing_eq_spatial_integral p hD F w₁ w₂ t hgrad₁ hgrad₂
  obtain ⟨_c, _C, _hc, _hC, hmono⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd11_shifted_flux p
  have hnonneg (x : PParabolic.Space n) :
      0 ≤ inner ℝ (PParabolic.Equation.pFlux p (g₁ x) - PParabolic.Equation.pFlux p (g₂ x)) (g₁ x - g₂ x) := by
    let a₀ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    let z₀ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (w₁ t) x
    let y₀ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (w₂ t) x
    have h := (hmono n hn a₀ z₀ y₀).1
    have hg₁ : g₁ x = a₀ + z₀ := by
      simp [g₁, a₀, z₀, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient, add_comm]
    have hg₂ : g₂ x = a₀ + y₀ := by
      simp [g₂, a₀, y₀, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient, add_comm]
    have hflux : PParabolic.Equation.pFlux p (a₀ + z₀) - PParabolic.Equation.pFlux p a₀ -
        (PParabolic.Equation.pFlux p (a₀ + y₀) - PParabolic.Equation.pFlux p a₀) =
        PParabolic.Equation.pFlux p (a₀ + z₀) - PParabolic.Equation.pFlux p (a₀ + y₀) := by
      abel
    rw [hflux] at h
    simpa [hg₁, hg₂] using h
  rw [hpair]
  exact integral_nonneg_of_ae (Eventually.of_forall hnonneg)

/-- Assuming `hrep₁` and `hrep₂` identify the source functions with their continuous
representatives, `hderiv₁` and `hderiv₂` give the graph derivatives, `heq₁` and
`heq₂` give the weak equations for the same smooth lift, and `hinit₁` and
`hinit₂` give zero initial values, the energy identity and shifted-flux
monotonicity imply equality of the continuous representatives and source Bochner
classes. The conclusion also records the energy balance and vanishing terms. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_lifted_correction_unique
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (w₁ w₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (U₁ U₂ : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hw₁ : MemLp w₁ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hw₂ : MemLp w₂ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd₁ : MemLp d₁ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd₂ : MemLp d₂ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hrep₁ : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w₁ t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => U₁.interior t))
    (hrep₂ : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w₂ t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => U₂.interior t))
    (hderiv₁ : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2GraphDerivative p hD U₁ d₁)
    (hderiv₂ : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2GraphDerivative p hD U₂ d₂)
    (heq₁ : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2LiftedWeakEquation p hD F w₁ d₁)
    (heq₂ : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2LiftedWeakEquation p hD F w₂ d₂)
    (hinit₁ : U₁ (PParabolic.FunctionSpaces.Evolution.initialTime hab) = 0)
    (hinit₂ : U₂ (PParabolic.FunctionSpaces.Evolution.initialTime hab) = 0) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => w₁ t - w₂ t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
    (U₁ - U₂) (PParabolic.FunctionSpaces.Evolution.initialTime hab) = 0 ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (∫ τ, (d₁ τ - d₂ τ) (w₁ τ - w₂ τ)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) +
      ∫ τ,
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₁ τ (w₁ τ - w₂ τ) -
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₂ τ (w₁ τ - w₂ τ)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t = 0) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (1 / 2 : ℝ) * ‖(U₁ - U₂) t‖ ^ 2 =
        ∫ τ, (d₁ τ - d₂ τ) (w₁ τ - w₂ τ)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      0 ≤ ∫ τ,
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₁ τ (w₁ τ - w₂ τ) -
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₂ τ (w₁ τ - w₂ τ)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (∫ τ, (d₁ τ - d₂ τ) (w₁ τ - w₂ τ)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t = 0) ∧
      (∫ τ,
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₁ τ (w₁ τ - w₂ τ) -
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₂ τ (w₁ τ - w₂ τ)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t = 0)) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, (U₁ - U₂) t = 0 ∧ U₁ t = U₂ t) ∧
    (w₁ =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] w₂) := by
  have hdiffMemLp : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => w₁ t - w₂ t)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := hw₁.sub hw₂
  have henergy := Wiener.Resolutivity.Dirichlet.dd12_difference_energy_identity hn p hD hDb hab w₁ w₂ d₁ d₂ U₁ U₂
    hw₁ hw₂ hd₁ hd₂ hrep₁ hrep₂ hderiv₁ hderiv₂ hinit₁ hinit₂
  have hfluxPoint := fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
    Wiener.Resolutivity.Dirichlet.dd12_flux_pairing_nonneg_at hn p hD hDb F w₁ w₂ t
  have hbalance (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) :
      (∫ τ, (d₁ τ - d₂ τ) (w₁ τ - w₂ τ)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) +
      ∫ τ,
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₁ τ (w₁ τ - w₂ τ) -
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₂ τ (w₁ τ - w₂ τ)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t = 0 := by
    have h := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceWeakEquationOnSlice p heq₁ heq₂
      (fun τ => w₁ τ - w₂ τ) hdiffMemLp (PParabolic.FunctionSpaces.Evolution.initialTime hab) t
    simpa [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing] using h
  have hfluxNonneg (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) :
      0 ≤ ∫ τ,
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₁ τ (w₁ τ - w₂ τ) -
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₂ τ (w₁ τ - w₂ τ)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t := by
    exact integral_nonneg_of_ae (Eventually.of_forall fun τ => hfluxPoint τ)
  have hvanish (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) :
      (∫ τ, (d₁ τ - d₂ τ) (w₁ τ - w₂ τ)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t = 0) ∧
      (∫ τ,
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₁ τ (w₁ τ - w₂ τ) -
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F w₂ τ (w₁ τ - w₂ τ)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t = 0) := by
    have hsum := hbalance t
    have hE := henergy t
    have hF := hfluxNonneg t
    have hN : 0 ≤ (1 / 2 : ℝ) * ‖(U₁ - U₂) t‖ ^ 2 := by positivity
    constructor <;> linarith
  have hpathEq (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) : U₁ t = U₂ t := by
    have hnorm : ‖(U₁ - U₂) t‖ = 0 := by
      have hpow : ‖(U₁ - U₂) t‖ ^ 2 = 0 := by
        have he := henergy t
        have hz := (hvanish t).1
        nlinarith
      have hmul : ‖(U₁ - U₂) t‖ * ‖(U₁ - U₂) t‖ = 0 := by
        simpa [pow_two] using hpow
      rcases mul_eq_zero.mp hmul with h | h <;> exact h
    have hzero : (U₁ - U₂) t = 0 := norm_eq_zero.mp hnorm
    exact sub_eq_zero.mp hzero
  have hwae : w₁ =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] w₂ := by
    filter_upwards [hrep₁, hrep₂] with t h₁ h₂
    apply PParabolic.FunctionSpaces.Internal.sourceMixedInclusion_injective p hD
    calc
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w₁ t) = U₁.interior t := h₁
      _ = U₂.interior t := hpathEq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
      _ = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w₂ t) := h₂.symm
  have hinitDiff : (U₁ - U₂) (PParabolic.FunctionSpaces.Evolution.initialTime hab) = 0 := by
    change U₁ (PParabolic.FunctionSpaces.Evolution.initialTime hab) - U₂ (PParabolic.FunctionSpaces.Evolution.initialTime hab) = 0
    rw [hinit₁, hinit₂]
    simp
  exact ⟨hdiffMemLp, hinitDiff, hbalance, henergy, hfluxNonneg, hvanish,
    (fun t => ⟨by
      have hzero : (U₁ - U₂) t = 0 := sub_eq_zero.mpr (hpathEq t)
      exact hzero, hpathEq t⟩), hwae⟩

end Wiener.Resolutivity.Dirichlet

end
