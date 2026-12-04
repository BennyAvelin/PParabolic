/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import Mathlib.Tactic
public import PParabolic.Analysis.ScalarLpReflexivity
public import PParabolic.Analysis.Brouwer.AcuteAngle
public import PParabolic.Analysis.BanachLpMollification
public import PParabolic.Analysis.EuclideanMidpointCauchy
public import PParabolic.Analysis.BochnerFoundations.WeakCompactness
public import PParabolic.Analysis.BoundedSuperposition
public import PParabolic.Analysis.MinimizingSequence
public import PParabolic.Analysis.SpatialLpMollification
public import PParabolic.Analysis.StrongDualReflexivity
public import PParabolic.Analysis.WeakClosedRange
public import PParabolic.Analysis.CompactStateSuperposition
public import PParabolic.Analysis.DenseFiniteProjections
public import PParabolic.Analysis.Ehrling
public import PParabolic.Analysis.EnergyDiagonal
public import PParabolic.Analysis.FiniteMeasureNormConvergence
public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Analysis.LpSections
public import PParabolic.Analysis.SmoothCompactCutoff
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Seminorm
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Sequences
public import PParabolic.Analysis.L1LqCompactness
public import PParabolic.Analysis.LpDuality.InnerPairing
public import PParabolic.Analysis.LpIsometry
public import PParabolic.Analysis.NormalizedMidpoint
public import PParabolic.Analysis.ProjectionLpError
public import PParabolic.Analysis.QuadraticMidpointCauchy
public import PParabolic.Analysis.ScalarLpWeakSubsequence
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
open MeasureTheory

namespace Wiener.Resolutivity.Dirichlet

/-- The pivot term makes each monotone Euler step injective. -/
private theorem euler_step_unique_of_monotone
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : V →L[ℝ] H) (hJ : Function.Injective J)
    (B : V → StrongDual ℝ V) (hB : ∀ v w, 0 ≤ (B v - B w) (v - w))
    (c : ℝ) (hc : 0 < c) (q : StrongDual ℝ V) (prev v w : V)
    (hv : ∀ x, c * inner ℝ (J (v - prev)) (J x) + B v x = q x)
    (hw : ∀ x, c * inner ℝ (J (w - prev)) (J x) + B w x = q x) : v = w := by
  have hm := hB v w
  have he := hv (v - w)
  have hf := hw (v - w)
  simp only [sub_apply] at hm
  have hi : inner ℝ (J (v - prev)) (J (v - w)) -
      inner ℝ (J (w - prev)) (J (v - w)) = ‖J (v - w)‖ ^ 2 := by
    rw [← inner_sub_left]
    simp only [← map_sub]
    rw [show v - prev - (w - prev) = v - w by abel]
    exact real_inner_self_eq_norm_sq _
  have hn : 0 ≤ ‖J (v - w)‖ ^ 2 := sq_nonneg _
  have hz : ‖J (v - w)‖ ^ 2 = 0 := by nlinarith only [hm, he, hf, hi, hc, hn]
  have hzero : J (v - w) = 0 := by
    have : ‖J (v - w)‖ = 0 := by nlinarith [norm_nonneg (J (v - w))]
    exact norm_eq_zero.mp this
  apply sub_eq_zero.mp
  apply hJ
  simpa only [map_zero] using hzero
/-- Two discrete Euler paths with the same initial value and steps agree. -/
theorem _root_.PParabolic.Analysis.Internal.Resolutivity.Dirichlet.euler_family_unique_of_monotone
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : V →L[ℝ] H) (hJ : Function.Injective J) (N : ℕ)
    (B : Fin N → V → StrongDual ℝ V)
    (hB : ∀ k v w, 0 ≤ (B k v - B k w) (v - w))
    (c : ℝ) (hc : 0 < c) (q : Fin N → StrongDual ℝ V)
    (u v : Fin (N+1) → V) (h0 : u 0 = v 0)
    (hu : ∀ k x, c * inner ℝ (J (u k.succ - u k.castSucc)) (J x) + B k (u k.succ) x = q k x)
    (hv : ∀ k x, c * inner ℝ (J (v k.succ - v k.castSucc)) (J x) + B k (v k.succ) x = q k x) : u = v := by
  funext i
  induction i using Fin.induction with
  | zero => exact h0
  | @succ k ih =>
    apply Wiener.Resolutivity.Dirichlet.euler_step_unique_of_monotone J hJ (B k) (hB k) c hc (q k) (u k.castSucc) (u k.succ) (v k.succ)
    · exact hu k
    · simpa only [ih] using hv k

/-- Integrating a pointwise monotone dual operator preserves monotonicity. -/
private theorem integral_operator_monotone
    {T V : Type*} [MeasurableSpace T] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure T) (B : T → V → StrongDual ℝ V)
    (hInt : ∀ v, Integrable (fun t => B t v) μ)
    (hMono : ∀ᵐ t ∂μ, ∀ v w, 0 ≤ (B t v - B t w) (v - w)) :
    ∀ v w, 0 ≤ ((∫ t, B t v ∂μ) - (∫ t, B t w ∂μ)) (v - w) := by
  intro v w
  let z := v - w
  have hv : Integrable (fun t => B t v z) μ :=
    (ContinuousLinearMap.apply ℝ ℝ z).integrable_comp (hInt v)
  have hw : Integrable (fun t => B t w z) μ :=
    (ContinuousLinearMap.apply ℝ ℝ z).integrable_comp (hInt w)
  change 0 ≤ ((∫ t, B t v ∂μ) - (∫ t, B t w ∂μ)) z
  rw [sub_apply, ContinuousLinearMap.integral_apply (hInt v) z,
    ContinuousLinearMap.integral_apply (hInt w) z, ← integral_sub hv hw]
  apply integral_nonneg_of_ae
  filter_upwards [hMono] with t ht
  simpa only [sub_apply, z, Pi.zero_apply, Pi.sub_apply] using ht v w

/-- Two source-form Euler paths agree whenever their cell operators are monotone. -/
theorem _root_.PParabolic.Analysis.Internal.Resolutivity.Dirichlet.euler_family_unique_integral
    {T V H : Type*} [MeasurableSpace T] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : V →L[ℝ] H) (hJ : Function.Injective J) (N : ℕ)
    (μ : Fin N → Measure T) (B : T → V → StrongDual ℝ V) (q : T → StrongDual ℝ V)
    (hInt : ∀ k v, Integrable (fun t => B t v) (μ k))
    (hq : ∀ k, Integrable q (μ k))
    (hMono : ∀ k, ∀ᵐ t ∂μ k, ∀ v w, 0 ≤ (B t v - B t w) (v - w))
    (c : ℝ) (hc : 0 < c) (u v : Fin (N+1) → V) (h0 : u 0 = v 0)
    (hu : ∀ k x, c * (inner ℝ (J (u k.succ - u k.castSucc)) (J x) +
      ∫ t, (B t (u k.succ) - q t) x ∂μ k) = 0)
    (hv : ∀ k x, c * (inner ℝ (J (v k.succ - v k.castSucc)) (J x) +
      ∫ t, (B t (v k.succ) - q t) x ∂μ k) = 0) : u = v := by
  let C : Fin N → V → StrongDual ℝ V := fun k z => ∫ t, B t z ∂μ k
  let Q : Fin N → StrongDual ℝ V := fun k => ∫ t, q t ∂μ k
  have hm : ∀ k x y, 0 ≤ (C k x - C k y) (x - y) := by
    intro k
    exact Wiener.Resolutivity.Dirichlet.integral_operator_monotone (μ k) B (hInt k) (hMono k)
  have he (w : Fin (N+1) → V)
      (hw : ∀ k x, c * (inner ℝ (J (w k.succ - w k.castSucc)) (J x) +
        ∫ t, (B t (w k.succ) - q t) x ∂μ k) = 0) :
      ∀ k x, inner ℝ (J (w k.succ - w k.castSucc)) (J x) + C k (w k.succ) x = Q k x := by
    intro k x
    have h := hw k x
    have hz : inner ℝ (J (w k.succ - w k.castSucc)) (J x) +
        ∫ t, (B t (w k.succ) - q t) x ∂μ k = 0 := (mul_eq_zero.mp h).resolve_left (ne_of_gt hc)
    have hb : Integrable (fun t => B t (w k.succ) x) (μ k) :=
      (ContinuousLinearMap.apply ℝ ℝ x).integrable_comp (hInt k (w k.succ))
    have hq' : Integrable (fun t => q t x) (μ k) :=
      (ContinuousLinearMap.apply ℝ ℝ x).integrable_comp (hq k)
    simp only [sub_apply, integral_sub hb hq', ← ContinuousLinearMap.integral_apply (hInt k (w k.succ)) x,
      ← ContinuousLinearMap.integral_apply (hq k) x] at hz
    change inner ℝ (J (w k.succ - w k.castSucc)) (J x) + C k (w k.succ) x = Q k x
    linarith only [hz]
  apply PParabolic.Analysis.Internal.Resolutivity.Dirichlet.euler_family_unique_of_monotone J hJ N C hm 1 (by norm_num) Q u v h0
  · simpa only [one_mul] using he u hu
  · simpa only [one_mul] using he v hv


/-- Scalar form of an equality involving averaged dual operators. -/
theorem _root_.PParabolic.Analysis.Internal.Resolutivity.Dirichlet.averaged_dual_equation_to_integral {T V : Type*} [MeasurableSpace T]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (μ : Measure T)
    (f q : T → StrongDual ℝ V) (hf : Integrable f μ) (hq : Integrable q μ)
    (c a : ℝ) (x : V)
    (h : c * a + (c • ∫ t, f t ∂μ) x = (c • ∫ t, q t ∂μ) x) :
    c * (a + ∫ t, (f t - q t) x ∂μ) = 0 := by
  have hf' : Integrable (fun t => f t x) μ := (ContinuousLinearMap.apply ℝ ℝ x).integrable_comp hf
  have hq' : Integrable (fun t => q t x) μ := (ContinuousLinearMap.apply ℝ ℝ x).integrable_comp hq
  simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.integral_apply hf x,
    ContinuousLinearMap.integral_apply hq x] at h
  simp only [sub_apply]
  rw [integral_sub hf' hq']
  linarith only [h]

end Wiener.Resolutivity.Dirichlet
