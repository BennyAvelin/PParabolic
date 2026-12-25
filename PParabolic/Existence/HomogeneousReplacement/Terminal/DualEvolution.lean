/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.FunctionSpaces.API.DirichletValueEmbedding
public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.FunctionSpaces.TimeDependent.EvolutionSpaces
public import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
public import PParabolic.Existence.Reaction.HorizonRestriction
public import PParabolic.Existence.HomogeneousReplacement.Terminal.DualTesting
import PParabolic.Equation.Weak.Testing.GradientProductDuality
import PParabolic.Existence.HomogeneousReplacement.Terminal.StrongLimits
import PParabolic.Existence.HomogeneousReplacement.Terminal.ScalarApproximants
import PParabolic.Existence.HomogeneousReplacement.Terminal.TimeReflection
import PParabolic.Existence.HomogeneousReplacement.Terminal.FluxStability
import PParabolic.Equation.Weak.Renormalized.Distribution
import Mathlib.MeasureTheory.Measure.Prod

/-! Terminal value evolution produced from a reflected forward flux. -/

public section
set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology ContDiff

namespace PParabolic.Existence.Internal.Replacement

private theorem backward_forward_tuple
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b τ : ℝ) (hbt : b < τ)
    (h : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (F : Lp (PParabolic.HilbertVec n) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ)) :
    ∃ W : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ,
    ∃ z : Lp
      (PParabolic.FunctionSpaces.DirichletSpace hn p
        D.geometry.1 D.geometry.2.2.1)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ),
    ∃ d : Lp
      (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
        D.geometry.1 D.geometry.2.2.1)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ),
      (fun t => PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap
        (PParabolic.old_energy_exponent_bridge hn hp2) (z t)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure b τ] W.interior ∧
      PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
        hn p D.geometry.1 D.geometry.2.2.1
        (PParabolic.old_energy_exponent_bridge hn hp2) W (fun t => d t) ∧
      W (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = h ∧
      d = PParabolic.Equation.Internal.fluxFunctionalMap hn p D.geometry.1 D.geometry.2.2.1 b τ F -
        PParabolic.Equation.Internal.fluxFunctionalMap hn p D.geometry.1 D.geometry.2.2.1 b τ
          (PParabolic.Equation.Internal.pFluxLp p
            (PParabolic.Equation.Internal.timeSliceGradientMap hn p D.geometry.1 D.geometry.2.2.1 b τ z)) := by
  obtain ⟨Fseq, Fclass, Rseq, Mseq, Wseq, zseq, dseq, zmemseq, zclassseq,
      _, _, happrox, _, _, _, hforward⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_evolution_of_scalar_flux_approximants hn p hp2 D b τ hbt h F
  have hfamily : PParabolic.Existence.Internal.Replacement.IsForwardFluxApproximationFamily hn p hp2 D b τ hbt h
      Fseq Fclass Wseq zseq dseq zmemseq zclassseq := by
    unfold PParabolic.Existence.Internal.Replacement.IsForwardFluxApproximationFamily
    exact hforward
  obtain ⟨W, z, d, _, _, hinit, hvalue, hflux, ⟨hdseq, _, hderiv⟩⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_strong_limits_with_distributional_time_derivative_of_flux_approximants hn p hp2 D b τ hbt h F
      Fseq Fclass Wseq zseq dseq zmemseq zclassseq happrox hfamily
  exact ⟨W, z, d, hvalue, hderiv, hinit, hflux⟩

private def backwardProducerRealReflection (b τ : ℝ) : ℝ ≃ₜ ℝ where
  toEquiv := {
    toFun := fun t => b + τ - t
    invFun := fun t => b + τ - t
    left_inv := by intro t; ring_nf
    right_inv := by intro t; ring_nf
  }
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def backwardProducerOpenReflectionHomeomorph (b τ : ℝ) (hbt : b < τ) :
    PParabolic.FunctionSpaces.Evolution.Time b τ ≃ₜ
      PParabolic.FunctionSpaces.Evolution.Time b τ where
  toEquiv := PParabolic.FunctionSpaces.Evolution.timeReflectionOpen b τ hbt
  continuous_toFun := by
    exact (continuous_const.sub continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    exact (continuous_const.sub continuous_subtype_val).subtype_mk _

private theorem backward_producer_test_derivatives
    {n : ℕ} {b τ : ℝ} {φ : PParabolic.Space n × ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (q : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (fun y => φ (y.1, b + τ - y.2)) q =
      -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ
        (q.1, b + τ - q.2) ∧
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (fun y => φ (y.1, b + τ - y.2)) q =
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ
        (q.1, b + τ - q.2) := by
  let J : (PParabolic.Space n × ℝ) ≃L[ℝ] (PParabolic.Space n × ℝ) :=
    (ContinuousLinearEquiv.refl ℝ (PParabolic.Space n)).prodCongr
      (ContinuousLinearEquiv.neg ℝ)
  let e : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    fun y => J y + (0, b + τ)
  have he : HasFDerivAt e J.toContinuousLinearMap q := by
    simpa only [e] using (J.hasFDerivAt).add_const (0, b + τ)
  have heq (y : PParabolic.Space n × ℝ) : e y = (y.1, b + τ - y.2) := by
    change (y.1, -y.2) + (0, b + τ) = (y.1, b + τ - y.2)
    apply Prod.ext
    · simp
    · simp
      ring_nf
  have hd := ((hφ.differentiable (by simp) (e q)).hasFDerivAt.comp q he).fderiv
  have hfun :
      (fun y : PParabolic.Space n × ℝ => φ (y.1, b + τ - y.2)) = φ ∘ e := by
    funext y
    change φ (y.1, b + τ - y.2) = φ (e y)
    rw [← heq y]
  constructor
  · change fderiv ℝ (fun y : PParabolic.Space n × ℝ => φ (y.1, b + τ - y.2)) q (0, 1) =
      -fderiv ℝ φ (q.1, b + τ - q.2) (0, 1)
    rw [hfun, hd, heq]
    change (fderiv ℝ φ (q.1, b + τ - q.2)) (0, -1) = _
    have hv : ((0 : PParabolic.Space n), (-1 : ℝ)) = -((0 : PParabolic.Space n), (1 : ℝ)) := by
      ext <;> simp
    rw [hv, map_neg]
  · apply PiLp.ext
    intro i
    change fderiv ℝ (fun y : PParabolic.Space n × ℝ => φ (y.1, b + τ - y.2)) q
        (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
      fderiv ℝ φ (q.1, b + τ - q.2)
        (PParabolic.FunctionSpaces.Internal.basisVec i, 0)
    rw [hfun, hd, heq]
    simp [J]

private theorem backward_producer_test_mem
    {n : ℕ} {D : Set (PParabolic.Space n)} {b τ : ℝ}
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo b τ)) :
    (fun y : PParabolic.Space n × ℝ => φ.val (y.1, b + τ - y.2)) ∈
      PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo b τ) := by
  let R := backwardProducerRealReflection b τ
  let E := Homeomorph.prodCongr (Homeomorph.refl (PParabolic.Space n)) R
  have hcomp :
      (fun y : PParabolic.Space n × ℝ => φ.val (y.1, b + τ - y.2)) = φ.val ∘ E := by
    funext y
    rfl
  refine ⟨?_, ?_, ?_⟩
  · exact φ.property.1.comp (by fun_prop)
  · rw [hcomp]
    exact φ.property.2.1.comp_homeomorph E
  · rw [hcomp, tsupport_comp_eq_preimage]
    intro y hy
    have hy' := φ.property.2.2 hy
    change y.1 ∈ D ∧ b < b + τ - y.2 ∧ b + τ - y.2 < τ at hy'
    refine ⟨hy'.1, ?_, ?_⟩ <;> linarith only [hy'.2.1, hy'.2.2]

private theorem backward_producer_horizon_inclusion_continuous
    {b T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    Continuous (PParabolic.Existence.Evolution.horizonTimeInclusion
      (b := b) hT) :=
  continuous_subtype_val.subtype_mk _

private theorem backward_producer_time_map_horizon
    {b T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b T₁).map
        (PParabolic.Existence.Evolution.horizonTimeInclusion hT) =
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T₂).restrict
        {t : PParabolic.FunctionSpaces.Evolution.Time b T₂ | t.val < T₁} := by
  have hS : MeasurableSet
      {t : PParabolic.FunctionSpaces.Evolution.Time b T₂ | t.val < T₁} :=
    measurableSet_lt measurable_subtype_coe measurable_const
  ext s hs
  rw [Measure.map_apply
      (backward_producer_horizon_inclusion_continuous hT).measurable hs,
    Measure.restrict_apply hs,
    PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply _ _ _
      (hs.preimage (backward_producer_horizon_inclusion_continuous hT).measurable),
    PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply _ _ _ (hs.inter hS)]
  congr 1
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨PParabolic.Existence.Evolution.horizonTimeInclusion hT t,
      ⟨ht, t.property.2⟩, rfl⟩
  · rintro ⟨t, ⟨ht, ht₁⟩, rfl⟩
    exact ⟨⟨t.val, t.property.1, ht₁⟩, ht, rfl⟩

private theorem backward_producer_product_map_horizon
    {n : ℕ} (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b T τ : ℝ} (hT : T ≤ τ) :
    let ι := PParabolic.Existence.Evolution.horizonTimeInclusion
      (b := b) hT
    let κ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T →
        PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ :=
      fun q => (q.1, ι q.2)
    (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T).map κ =
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ).restrict
        (Set.univ ×ˢ {t : PParabolic.FunctionSpaces.Evolution.Time b τ | t.val < T}) := by
  dsimp only
  let μD := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let μ₁ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let μ₂ := PParabolic.FunctionSpaces.Evolution.timeMeasure b τ
  let ι := PParabolic.Existence.Evolution.horizonTimeInclusion
    (b := b) hT
  let κ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ :=
    fun q => (q.1, ι q.2)
  have htime := backward_producer_time_map_horizon (b := b) (T₁ := T) (T₂ := τ) hT
  calc
    (μD.prod μ₁).map κ = (μD.map id).prod (μ₁.map ι) := by
      symm
      exact Measure.map_prod_map μD μ₁ measurable_id
        (backward_producer_horizon_inclusion_continuous
          (b := b) (T₁ := T) (T₂ := τ) hT).measurable
    _ = μD.prod (μ₂.restrict {t : PParabolic.FunctionSpaces.Evolution.Time b τ |
        t.val < T}) := by rw [Measure.map_id, htime]
    _ = (μD.prod μ₂).restrict
        (Set.univ ×ˢ {t : PParabolic.FunctionSpaces.Evolution.Time b τ | t.val < T}) := by
      rw [← Measure.prod_restrict (μ := μD) (ν := μ₂) Set.univ
        {t : PParabolic.FunctionSpaces.Evolution.Time b τ | t.val < T}]
      simp

private theorem backward_producer_integral_horizon
    {n : ℕ} (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b T τ : ℝ} (hbT : b < T) (hT : T ≤ τ)
    (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ → ℝ)
    (hzero : ∀ q, ¬ q.2.val < T → f q = 0) :
    (∫ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
      f (q.1, PParabolic.Existence.Evolution.horizonTimeInclusion hT q.2)
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) =
    ∫ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ,
      f q ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ := by
  let ι := PParabolic.Existence.Evolution.horizonTimeInclusion (b := b) hT
  let κ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ :=
    fun q => (q.1, ι q.2)
  let S : Set (PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ) :=
    Set.univ ×ˢ {t | t.val < T}
  have hincContinuous := backward_producer_horizon_inclusion_continuous
    (b := b) (T₁ := T) (T₂ := τ) hT
  let mid : ℝ := (b + T) / 2
  have hmid₁ : b < mid := by dsimp [mid]; linarith
  have hmid₂ : mid < T := by dsimp [mid]; linarith
  let invVal : PParabolic.FunctionSpaces.Evolution.Time b τ → ℝ :=
    fun t => if t.val < T then t.val else mid
  have hinvLower (t : PParabolic.FunctionSpaces.Evolution.Time b τ) : b < invVal t := by
    by_cases ht : t.val < T
    · simp [invVal, ht, t.property.1]
    · simp [invVal, ht, hmid₁]
  have hinvUpper (t : PParabolic.FunctionSpaces.Evolution.Time b τ) : invVal t < T := by
    by_cases ht : t.val < T
    · change (if t.val < T then t.val else mid) < T
      rw [if_pos ht]
      exact ht
    · change (if t.val < T then t.val else mid) < T
      rw [if_neg ht]
      exact hmid₂
  let inv : PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.Evolution.Time b T := fun t =>
    ⟨invVal t, hinvLower t, hinvUpper t⟩
  have hinvMeasurable : Measurable inv := by
    have hv : Measurable invVal := Measurable.ite
      (measurableSet_lt measurable_subtype_coe measurable_const)
      measurable_subtype_coe measurable_const
    exact hv.subtype_mk (h := fun t => ⟨hinvLower t, hinvUpper t⟩)
  have hrange : Set.range ι =
      {t : PParabolic.FunctionSpaces.Evolution.Time b τ | t.val < T} := by
    ext t
    constructor
    · rintro ⟨s, rfl⟩
      exact s.property.2
    · intro ht
      refine ⟨⟨t.val, t.property.1, ht⟩, ?_⟩
      exact Subtype.ext rfl
  have hincEmbedding : MeasurableEmbedding ι := by
    apply MeasurableEmbedding.of_measurable_inverse hincContinuous.measurable
      (by rw [hrange]; exact measurableSet_lt measurable_subtype_coe measurable_const)
      hinvMeasurable
    intro t
    apply Subtype.ext
    change (if t.val < T then t.val else mid) = t.val
    rw [if_pos t.property.2]
  have hκEmbedding : MeasurableEmbedding κ := by
    change MeasurableEmbedding (Prod.map id ι)
    exact MeasurableEmbedding.prodMap MeasurableEmbedding.id hincEmbedding
  have hmap := backward_producer_product_map_horizon (D := D) (b := b)
    (T := T) (τ := τ) hT
  have hκPres : MeasurePreserving κ
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T)
      ((PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ).restrict S) := by
    refine ⟨hκEmbedding.measurable, ?_⟩
    exact hmap
  calc
    _ = ∫ q, f q ∂(PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ).restrict S :=
      by simpa only [κ] using hκPres.integral_comp hκEmbedding f
    _ = ∫ q in S, f q ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ := rfl
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (by
      intro q hq
      apply hzero q
      intro hqT
      exact hq ⟨Set.mem_univ _, hqT⟩)

private theorem backward_producer_test_spatial_gradient_zero
    {n : ℕ} {ψ : PParabolic.Space n × ℝ → ℝ}
    {q : PParabolic.Space n × ℝ} (hq : q ∉ tsupport ψ) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ q = 0 := by
  apply PiLp.ext
  intro i
  change fderiv ℝ ψ q (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = 0
  exact image_eq_zero_of_notMem_tsupport
    (f := fun y => fderiv ℝ ψ y (PParabolic.FunctionSpaces.Internal.basisVec i, 0))
    (fun hy => hq (tsupport_fderiv_apply_subset ℝ
      (PParabolic.FunctionSpaces.Internal.basisVec i, 0) hy))

-- The estimate gives normalized supremum transport and the short-horizon bounds.
set_option maxHeartbeats 800000 in

/-- Source-driven terminal dual-flux producer.

The source gradient and the actual terminal slice determine the forcing and datum. The proof
runs the fixed forward approximation/limit construction for the reflected flux, then reflects
its one resulting path and its joint representatives. -/
theorem exists_terminal_flux_evolution_with_dual_bounds
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b τ : ℝ) (hbt : b < τ)
    (u : PParabolic.Space n × ℝ → ℝ)
    (G_u : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (M : ℝ) (_hM : 0 ≤ M)
    (_hbounded : ∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Set.Ioi b),
      0 ≤ u y ∧ u y ≤ M)
    (_hsource : PParabolic.IsWeakSupersolutionWith p
      (D.carrier ×ˢ Set.Ioi b) u G_u)
    (huτ : MemLp (fun x : PParabolic.Space n => u (x, τ)) 2
      (PParabolic.FunctionSpaces.spatialMeasure D.carrier))
    (hGu : MemLp
      (fun q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ =>
        G_u (q.1, q.2.val)) p.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ)) :
    ∃ V : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ,
    ∃ z : Lp
      (PParabolic.FunctionSpaces.DirichletSpace hn p
        D.geometry.1 D.geometry.2.2.1)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ),
    ∃ d : Lp
      (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
        D.geometry.1 D.geometry.2.2.1)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ),
    ∃ v : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ → ℝ,
    ∃ G_v : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.HilbertVec n,
      PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives
        hn p D.geometry.1 D.geometry.2.2.1 V (fun t => z t) v G_v ∧
      MemLp v 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) ∧
      MemLp G_v p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) ∧
      (fun t => PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap
        (PParabolic.old_energy_exponent_bridge hn hp2) (z t)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure b τ] V.interior ∧
      PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
        hn p D.geometry.1 D.geometry.2.2.1
        (PParabolic.old_energy_exponent_bridge hn hp2) V (fun t => d t) ∧
      V (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = huτ.toLp
        (fun x => u (x, τ)) ∧
      (‖PParabolic.Existence.Internal.Replacement.backwardDerivativeFunctional hn p D b τ d‖ ≤ ‖d‖) ∧
      (⨆ ψ : {ψ : PParabolic.Space n × ℝ → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) ψ ∧ HasCompactSupport ψ ∧
          tsupport ψ ⊆ D.carrier ×ˢ Set.Ioo b τ ∧
          (∫⁻ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ,
            ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ
              (q.1, q.2.val)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) ≤ 1},
        ENNReal.ofReal |∫ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ,
          v q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ
            (q.1, q.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ|) ≤
        ENNReal.ofReal ‖d‖ ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ,
        ∀ η : PParabolic.FunctionSpaces.DirichletSpace hn p
          D.geometry.1 D.geometry.2.2.1,
          Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (G_v (x, t)))
            (η.gradientLp x))
            (PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
          Integrable (fun x => inner ℝ
            (PParabolic.Equation.pFlux p (G_u (x, t.val)))
            (η.gradientLp x))
            (PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
          -(d t η) +
            ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G_v (x, t)))
              (η.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier =
            2 * ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G_u (x, t.val)))
              (η.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule
          (D.carrier ×ˢ Set.Ioo b τ),
        (∫ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ,
          v q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val
            (q.1, q.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) +
        (∫ q, inner ℝ (PParabolic.Equation.pFlux p (G_v q))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
            (q.1, q.2.val))
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) =
        2 * (∫ q, inner ℝ (PParabolic.Equation.pFlux p
            (G_u (q.1, q.2.val)))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
            (q.1, q.2.val))
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ)) ∧
      (∀ T (_hbT : b < T) (hTτ : T < τ),
        let ι := PParabolic.Existence.Evolution.horizonTimeInclusion hTτ.le
        let VT := V.restrictHorizon hTτ.le
        let zT := fun t => z (ι t)
        let dT := fun t => d (ι t)
        let vT := fun q => v (q.1, ι q.2)
        let GT := fun q => G_v (q.1, ι q.2)
        PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives
          hn p D.geometry.1 D.geometry.2.2.1 VT zT vT GT ∧
        MemLp zT p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        MemLp dT p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        MemLp vT 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) ∧
        MemLp GT p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) ∧
        (fun t => PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap
          (PParabolic.old_energy_exponent_bridge hn hp2) (zT t)) =ᵐ[
            PParabolic.FunctionSpaces.Evolution.timeMeasure b T] VT.interior ∧
        PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
          hn p D.geometry.1 D.geometry.2.2.1
          (PParabolic.old_energy_exponent_bridge hn hp2) VT dT ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          ∀ η : PParabolic.FunctionSpaces.DirichletSpace hn p
            D.geometry.1 D.geometry.2.2.1,
            Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (GT (x, t)))
              (η.gradientLp x)) (PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
            Integrable (fun x => inner ℝ
              (PParabolic.Equation.pFlux p (G_u (x, t.val))) (η.gradientLp x))
              (PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
            -(dT t η) +
              ∫ x, inner ℝ (PParabolic.Equation.pFlux p (GT (x, t)))
                (η.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier =
            2 * ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G_u (x, t.val)))
              (η.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule
            (D.carrier ×ˢ Set.Ioo b T),
          (∫ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
            vT q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val
              (q.1, q.2.val)
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) +
          (∫ q, inner ℝ (PParabolic.Equation.pFlux p (GT q))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
              (q.1, q.2.val))
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) =
          2 * (∫ q, inner ℝ (PParabolic.Equation.pFlux p
              (G_u (q.1, q.2.val)))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
              (q.1, q.2.val))
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T))) := by
  classical
  let μI := PParabolic.FunctionSpaces.Evolution.timeMeasure b τ
  let μD := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let μQ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ
  let r := PParabolic.FunctionSpaces.Evolution.timeReflectionOpen b τ hbt
  let ρ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ :=
    fun q => (q.1, r q.2)
  let hmI := PParabolic.FunctionSpaces.Evolution.measurePreserving_timeReflectionOpen b τ hbt
  have hmQ : MeasurePreserving ρ μQ μQ := by
    change MeasurePreserving ρ (μD.prod μI) (μD.prod μI)
    exact MeasurePreserving.prod (MeasurePreserving.id μD) hmI
  let gRaw : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.HilbertVec n := fun q => G_u (q.1, q.2.val)
  let gClass : Lp (PParabolic.HilbertVec n) p.q μQ := hGu.toLp gRaw
  let gForward : Lp (PParabolic.HilbertVec n) p.q μQ :=
    Lp.compMeasurePreserving ρ hmQ gClass
  let F : Lp (PParabolic.HilbertVec n) p.dual.q μQ :=
    (2 : ℝ) • PParabolic.Equation.Internal.pFluxLp p gForward
  let h : PParabolic.FunctionSpaces.ValueLp D.carrier :=
    huτ.toLp (fun x => u (x, τ))
  have hgForward : gForward =ᵐ[μQ] fun q => gRaw (ρ q) := by
    filter_upwards [Lp.coeFn_compMeasurePreserving gClass hmQ,
      hmQ.quasiMeasurePreserving.ae hGu.coeFn_toLp] with q hcomp hraw
    exact hcomp.trans hraw
  have hpfluxForward :
      PParabolic.Equation.Internal.pFluxLp p gForward =ᵐ[μQ]
        fun q => PParabolic.Equation.pFlux p (gRaw (ρ q)) := by
    filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p gForward,
      hgForward] with q hflux hg
    rw [hflux, hg]
  have hFae : F =ᵐ[μQ] fun q => (2 : ℝ) •
      PParabolic.Equation.pFlux p (gRaw (ρ q)) := by
    filter_upwards [Lp.coeFn_smul (2 : ℝ)
        (PParabolic.Equation.Internal.pFluxLp p gForward), hpfluxForward] with q hmul hflux
    calc
      F q = ((2 : ℝ) • PParabolic.Equation.Internal.pFluxLp p gForward) q := rfl
      _ = (2 : ℝ) • PParabolic.Equation.Internal.pFluxLp p gForward q := hmul
      _ = _ := congrArg (fun x => (2 : ℝ) • x) hflux
  have hFreflected : (fun q => F (ρ q)) =ᵐ[μQ] fun q =>
      (2 : ℝ) • PParabolic.Equation.pFlux p (gRaw q) := by
    filter_upwards [hmQ.quasiMeasurePreserving.ae hFae] with q hq
    simpa [ρ, gRaw, r] using hq
  have hFsections : ∀ᵐ t ∂μI, ∀ᵐ x ∂μD,
      F (x, r t) = (2 : ℝ) • PParabolic.Equation.pFlux p (G_u (x, t.val)) := by
    have hswap := (Measure.measurePreserving_swap (μ := μI) (ν := μD)).quasiMeasurePreserving.ae
      hFreflected
    have hsections := Measure.ae_ae_of_ae_prod hswap
    filter_upwards [hsections] with t ht
    filter_upwards [ht] with x hx
    simpa only [ρ, gRaw, Prod.swap_prod_mk] using hx
  obtain ⟨W, z, d, hvalue, hderiv, hinit, hflux⟩ :=
    backward_forward_tuple hn p hp2 D b τ hbt h F
  obtain ⟨hforward, U, G, hJointForward, hUMem, hGMem, htimeForward,
      hspaceForward, hderivativeNormForward, hnormalizedForward⟩ :=
    PParabolic.Existence.Internal.Replacement.backward_smooth_testing_membership hn p hp2 D b τ hbt F h W z d
      hvalue hderiv hinit hflux
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b τ
  let hpE := PParabolic.old_energy_exponent_bridge hn hp2
  let V : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ :=
    ⟨fun t => W (PParabolic.FunctionSpaces.Evolution.timeReflectionClosed b τ hbt t),
      W.continuous.comp (PParabolic.FunctionSpaces.Evolution.timeReflectionClosed b τ hbt).continuous_toFun⟩
  let zR := Lp.compMeasurePreserving r hmI z
  let dR := -Lp.compMeasurePreserving r hmI d
  obtain ⟨_, v, Gv, hJoint, hvMem, hGvMem, _, _, hterminal, hvalueR,
      hderivR, _, hdNormEq, htime, hspace⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_terminal_evolution_of_reflected_forward_flux hn p hp2 D b τ hbt F h W z d
      hvalue hderiv hinit hflux
  let vR : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ → ℝ :=
    fun q => v (q.1, r q.2)
  let GvR : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.HilbertVec n := fun q => Gv (q.1, r q.2)
  have hVinterior (t : PParabolic.FunctionSpaces.Evolution.Time b τ) :
      V.interior t = W.interior (r t) := by
    change W (PParabolic.FunctionSpaces.Evolution.timeReflectionClosed b τ hbt
      (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) = _
    rw [PParabolic.FunctionSpaces.Evolution.timeReflectionClosed_toClosed]
    rfl
  have hzcomp : zR =ᵐ[μ] fun t => z (r t) := by
    dsimp [zR]
    exact Lp.coeFn_compMeasurePreserving z hmI
  have hzback : ∀ᵐ t ∂μ, zR (r t) = z t := by
    filter_upwards [hmI.quasiMeasurePreserving.ae hzcomp] with t ht
    simpa [r] using ht
  have hJointBackForward :
      PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives
        hn p D.geometry.1 D.geometry.2.2.1 W (fun t => z t)
        (fun q => vR (q.1, r q.2)) (fun q => GvR (q.1, r q.2)) := by
    refine ⟨hJoint.1.comp_measurePreserving hmQ,
      hJoint.2.1.comp_measurePreserving hmQ, ?_⟩
    have hsections := hmI.quasiMeasurePreserving.ae hJoint.2.2
    filter_upwards [hsections, hzback] with t ht hzt
    refine ⟨?_, ?_⟩
    · filter_upwards [ht.1] with x hx
      have hpath : V.interior (r t) = W.interior t := by
        rw [hVinterior, PParabolic.FunctionSpaces.Evolution.timeReflectionOpen_apply_apply]
      exact hx.trans (congrArg
        (fun f : PParabolic.FunctionSpaces.ValueLp D.carrier => f x) hpath)
    · filter_upwards [ht.2] with x hx
      have hgradEq : (zR (r t)).gradientLp = (z t).gradientLp := congrArg
        (fun ξ : PParabolic.FunctionSpaces.DirichletSpace hn p
          D.geometry.1 D.geometry.2.2.1 => ξ.gradientLp) hzt
      exact hx.trans (congrArg
        (fun g : Lp (PParabolic.HilbertVec n) p.q μD => g x) hgradEq)
  have hchoices := PParabolic.Existence.Internal.Replacement.terminal_flux_solution_eq_of_same_data hn p hp2 D b τ hbt
    F h W W z z d d U (fun q => vR (q.1, r q.2)) G
    (fun q => GvR (q.1, r q.2)) hforward hforward hJointForward hJointBackForward
  rcases hchoices with ⟨_, _, _, hUchoices, _⟩
  have hUreflected : (fun q => U (ρ q)) =ᵐ[μQ] fun q => vR q := by
    filter_upwards [hmQ.quasiMeasurePreserving.ae hUchoices] with q hq
    change U (q.1, r q.2) = vR (q.1, r (r q.2)) at hq
    simpa [r, PParabolic.FunctionSpaces.Evolution.timeReflectionOpen_apply_apply] using hq
  have htimeSource : ∀ᵐ t ∂μ,
      ∀ η : PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1
        D.geometry.2.2.1,
        Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (GvR (x, t)))
          (η.gradientLp x)) μD ∧
        Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (G_u (x, t.val)))
          (η.gradientLp x)) μD ∧
        -(dR t η) +
          ∫ x, inner ℝ (PParabolic.Equation.pFlux p (GvR (x, t)))
            (η.gradientLp x) ∂μD =
          2 * ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G_u (x, t.val)))
            (η.gradientLp x) ∂μD := by
    filter_upwards [htime, hFsections] with t ht hF
    intro η
    have hR := ht η
    have hFη : (fun x => inner ℝ (F (x, r t)) (η.gradientLp x)) =ᵐ[μD]
        fun x => 2 * inner ℝ (PParabolic.Equation.pFlux p (G_u (x, t.val)))
          (η.gradientLp x) := by
      filter_upwards [hF] with x hx
      rw [hx]
      simp [inner_smul_left]
    have hscaled : Integrable
        (fun x => 2 * inner ℝ (PParabolic.Equation.pFlux p (G_u (x, t.val)))
          (η.gradientLp x)) μD := hR.1.congr hFη
    have hsource : Integrable
        (fun x => inner ℝ (PParabolic.Equation.pFlux p (G_u (x, t.val)))
          (η.gradientLp x)) μD := by
      exact (integrable_const_mul_iff (show IsUnit (2 : ℝ) from isUnit_iff_ne_zero.mpr
        (by norm_num)) _).mp hscaled
    have hIntegral :
        (∫ x, inner ℝ (F (x, r t)) (η.gradientLp x) ∂μD) =
          2 * ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G_u (x, t.val)))
            (η.gradientLp x) ∂μD := by
      calc
        _ = ∫ x, 2 * inner ℝ (PParabolic.Equation.pFlux p (G_u (x, t.val)))
            (η.gradientLp x) ∂μD := integral_congr_ae hFη
        _ = _ := by rw [integral_const_mul]
    refine ⟨hR.2.1, hsource, ?_⟩
    rw [hIntegral] at hR
    exact hR.2.2
  have hspaceSource : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
      (D.carrier ×ˢ Set.Ioo b τ),
      (∫ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ,
        vR q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val
          (q.1, q.2.val) ∂μQ) +
      (∫ q, inner ℝ (PParabolic.Equation.pFlux p (GvR q))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
          (q.1, q.2.val)) ∂μQ) =
      2 * (∫ q, inner ℝ (PParabolic.Equation.pFlux p (G_u (q.1, q.2.val)))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
          (q.1, q.2.val)) ∂μQ) := by
    intro φ
    have hFluxIntegrand : (fun q : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b τ =>
        inner ℝ (F (q.1, r q.2))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
            (q.1, q.2.val))) =ᵐ[μQ] fun q =>
        (2 : ℝ) * inner ℝ (PParabolic.Equation.pFlux p (G_u (q.1, q.2.val)))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
            (q.1, q.2.val)) := by
      filter_upwards [hFreflected] with q hq
      have hq' : F (q.1, r q.2) =
          (2 : ℝ) • PParabolic.Equation.pFlux p (G_u (q.1, q.2.val)) := by
        simpa [ρ, gRaw] using hq
      rw [hq']
      simp [inner_smul_left]
    calc
      _ = (∫ q, inner ℝ (F (q.1, r q.2))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
            (q.1, q.2.val)) ∂μQ) := by
            simpa only [vR, GvR] using hspace φ
      _ = _ := by
        calc
          _ = ∫ q, (2 : ℝ) * inner ℝ
              (PParabolic.Equation.pFlux p (G_u (q.1, q.2.val)))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
                (q.1, q.2.val)) ∂μQ := integral_congr_ae hFluxIntegrand
          _ = _ := by rw [integral_const_mul]
  have hemQ : MeasurableEmbedding ρ := by
    exact (Homeomorph.prodCongr (Homeomorph.refl (PParabolic.Space n))
      (backwardProducerOpenReflectionHomeomorph b τ hbt)).measurableEmbedding
  have hnormalizedSource :
      (⨆ ψ : {ψ : PParabolic.Space n × ℝ → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) ψ ∧ HasCompactSupport ψ ∧
          tsupport ψ ⊆ D.carrier ×ˢ Set.Ioo b τ ∧
          (∫⁻ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ,
            ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ
              (q.1, q.2.val)‖ ^ p.val
            ∂μQ) ≤ 1},
        ENNReal.ofReal |∫ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ,
          vR q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ
            (q.1, q.2.val) ∂μQ|) ≤ ENNReal.ofReal ‖dR‖ := by
    refine iSup_le fun ψ => ?_
    let ψTest : PParabolic.Analysis.smoothTestSubmodule (D.carrier ×ˢ Ioo b τ) :=
      ⟨ψ.val, ψ.property.1, ψ.property.2.1, ψ.property.2.2.1⟩
    let ψForwardVal : PParabolic.Space n × ℝ → ℝ :=
      fun y => ψTest.val (y.1, b + τ - y.2)
    have hψForwardVal : ψForwardVal ∈
        PParabolic.Analysis.smoothTestSubmodule (D.carrier ×ˢ Ioo b τ) := by
      simpa [ψForwardVal] using backward_producer_test_mem ψTest
    let ψForward : PParabolic.Analysis.smoothTestSubmodule
        (D.carrier ×ˢ Ioo b τ) := ⟨ψForwardVal, hψForwardVal⟩
    have htestderiv (q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ) :=
      backward_producer_test_derivatives (b := b) (τ := τ)
        ψTest.property.1 (q.1, q.2.val)
    have hgradPoint (q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ) :
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψForwardVal
          (q.1, q.2.val) =
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val
          ((ρ q).1, (ρ q).2.val) := by
      simpa [ψForwardVal, ρ, r] using (htestderiv q).2
    have hgradIntegral :
        (∫⁻ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ,
          ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
            ψForward.val (q.1, q.2.val)‖ ^ p.val ∂μQ) =
          ∫⁻ q, ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
            ψ.val ((ρ q).1, (ρ q).2.val)‖ ^ p.val ∂μQ := by
      apply lintegral_congr_ae
      filter_upwards [] with q
      rw [hgradPoint]
    have hgradBound :
        (∫⁻ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ,
          ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
            ψForward.val (q.1, q.2.val)‖ ^ p.val ∂μQ) ≤ 1 := by
      calc
        _ = ∫⁻ q, ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
            ψ.val ((ρ q).1, (ρ q).2.val)‖ ^ p.val ∂μQ := hgradIntegral
        _ = ∫⁻ q, ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
            ψ.val (q.1, q.2.val)‖ ^ p.val ∂μQ := by
          exact hmQ.lintegral_comp_emb hemQ
            (fun q => ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
              ψ.val (q.1, q.2.val)‖ ^ p.val)
        _ ≤ 1 := ψ.property.2.2.2
    let ψForwardUnit : {ψ : PParabolic.Space n × ℝ → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) ψ ∧ HasCompactSupport ψ ∧
          tsupport ψ ⊆ D.carrier ×ˢ Set.Ioo b τ ∧
          (∫⁻ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ,
            ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ
              (q.1, q.2.val)‖ ^ p.val ∂μQ) ≤ 1} :=
      ⟨ψForward.val, ψForward.property.1, ψForward.property.2.1,
        ψForward.property.2.2, hgradBound⟩
    let forwardPair (q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ) :=
      U q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψForward.val
        (q.1, q.2.val)
    let reflectedPair (q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ) :=
      U q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val
        ((ρ q).1, (ρ q).2.val)
    have hpairChange : (∫ q, reflectedPair q ∂μQ) =
        ∫ q, U (ρ q) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val
          (q.1, q.2.val) ∂μQ := by
      calc
        _ = ∫ q, reflectedPair (ρ q) ∂μQ :=
          (hmQ.integral_comp hemQ reflectedPair).symm
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [] with q
          have hrr : r (r q.2) = q.2 := by
            simp [r]
          simp only [reflectedPair, ρ]
          rw [hrr]
    have hpair : (∫ q, forwardPair q ∂μQ) =
        -(∫ q, vR q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val
          (q.1, q.2.val) ∂μQ) := by
      calc
        _ = ∫ q, -(reflectedPair q) ∂μQ := by
          apply integral_congr_ae
          filter_upwards [] with q
          have hd := htestderiv q
          simpa [forwardPair, reflectedPair, ψForward, ρ, r] using congrArg
            (fun a => U q * a) hd.1
        _ = -(∫ q, reflectedPair q ∂μQ) := by rw [integral_neg]
        _ = -(∫ q, U (ρ q) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
            ψ.val (q.1, q.2.val) ∂μQ) := by rw [hpairChange]
        _ = _ := by
          congr 1
          apply integral_congr_ae
          filter_upwards [hUreflected] with q hq
          exact congrArg (fun a => a *
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val
              (q.1, q.2.val)) hq
    have hforwardPoint : ENNReal.ofReal |∫ q, forwardPair q ∂μQ| ≤
        ENNReal.ofReal ‖d‖ := by
      exact (le_iSup (fun χ => ENNReal.ofReal |∫ q :
          PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ,
          U q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ.val
            (q.1, q.2.val) ∂μQ|) ψForwardUnit).trans hnormalizedForward
    calc
      _ = ENNReal.ofReal |∫ q, forwardPair q ∂μQ| := by
        congr 1
        rw [hpair]
        simp
      _ ≤ ENNReal.ofReal ‖d‖ := hforwardPoint
      _ = ENNReal.ofReal ‖dR‖ := by rw [← hdNormEq]
  have hrestriction : ∀ T (hbT : b < T) (hTτ : T < τ),
      let ι := PParabolic.Existence.Evolution.horizonTimeInclusion hTτ.le
      let VT := V.restrictHorizon hTτ.le
      let zT := fun t => zR (ι t)
      let dT := fun t => dR (ι t)
      let vT := fun q => vR (q.1, ι q.2)
      let GT := fun q => GvR (q.1, ι q.2)
      PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives
          hn p D.geometry.1 D.geometry.2.2.1 VT zT vT GT ∧
        MemLp zT p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        MemLp dT p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        MemLp vT 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) ∧
        MemLp GT p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) ∧
        (fun t => PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap
          hpE (zT t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] VT.interior ∧
        PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
          hn p D.geometry.1 D.geometry.2.2.1 hpE VT dT ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          ∀ η : PParabolic.FunctionSpaces.DirichletSpace hn p
            D.geometry.1 D.geometry.2.2.1,
            Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (GT (x, t)))
              (η.gradientLp x)) μD ∧
            Integrable (fun x => inner ℝ
              (PParabolic.Equation.pFlux p (G_u (x, t.val))) (η.gradientLp x)) μD ∧
            -(dT t η) +
              ∫ x, inner ℝ (PParabolic.Equation.pFlux p (GT (x, t)))
                (η.gradientLp x) ∂μD =
            2 * ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G_u (x, t.val)))
              (η.gradientLp x) ∂μD) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule
            (D.carrier ×ˢ Set.Ioo b T),
          (∫ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
            vT q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val
              (q.1, q.2.val)
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) +
          (∫ q, inner ℝ (PParabolic.Equation.pFlux p (GT q))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
              (q.1, q.2.val))
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) =
          2 * (∫ q, inner ℝ (PParabolic.Equation.pFlux p (G_u (q.1, q.2.val)))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
              (q.1, q.2.val))
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T)) := by
    intro T hbT hTτ
    let ι := PParabolic.Existence.Evolution.horizonTimeInclusion
      (b := b) hTτ.le
    let VT := V.restrictHorizon hTτ.le
    let zT := fun t => zR (ι t)
    let dT := fun t => dR (ι t)
    let vT : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ :=
      fun q => vR (q.1, ι q.2)
    let GT : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T →
        PParabolic.HilbertVec n := fun q => GvR (q.1, ι q.2)
    let μIT := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
    let μQT := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T
    let κ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T →
        PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ :=
      fun q => (q.1, ι q.2)
    let S : Set (PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ) :=
      Set.univ ×ˢ {t | t.val < T}
    have hqTime := PParabolic.Existence.Internal.Evolution.quasiMeasurePreserving_horizonTimeInclusion
      (b := b) hTτ.le
    have hqSpace : Measure.QuasiMeasurePreserving κ μQT μQ := by
      change Measure.QuasiMeasurePreserving κ (μD.prod μIT) (μD.prod μI)
      exact MeasureTheory.QuasiMeasurePreserving.prodMap
        (Measure.QuasiMeasurePreserving.id μD) hqTime
    have hmap := backward_producer_product_map_horizon (D := D) (b := b)
      (T := T) (τ := τ) hTτ.le
    have hvRestrict := hvMem.mono_measure
      (show μQ.restrict S ≤ μQ from Measure.restrict_le_self)
    have hGRestrict := hGvMem.mono_measure
      (show μQ.restrict S ≤ μQ from Measure.restrict_le_self)
    have hvShort : MemLp vT 2 μQT := by
      have hvMap : MemLp vR 2 (Measure.map κ μQT) := by
        rw [hmap]
        exact hvRestrict
      have h := hvMap.comp_of_map (QuasiMeasurePreserving.aemeasurable hqSpace)
      exact h
    have hGShort : MemLp GT p.q μQT := by
      have hGMap : MemLp GvR p.q (Measure.map κ μQT) := by
        rw [hmap]
        exact hGRestrict
      have h := hGMap.comp_of_map (QuasiMeasurePreserving.aemeasurable hqSpace)
      exact h
    refine ⟨?_, ?_, ?_, hvShort, hGShort, ?_, ?_, ?_, ?_⟩
    · refine ⟨hJoint.1.comp_quasiMeasurePreserving hqSpace,
        hJoint.2.1.comp_quasiMeasurePreserving hqSpace, ?_⟩
      filter_upwards [QuasiMeasurePreserving.ae hqTime hJoint.2.2] with t ht
      refine ⟨?_, ?_⟩
      · simpa [vT, VT, ι, vR, V] using ht.1
      · simpa [GT, zT, ι, GvR, zR] using ht.2
    · exact PParabolic.Existence.Internal.Evolution.memLp_horizonTimeInclusion
        hTτ.le (Lp.memLp zR)
    · exact PParabolic.Existence.Internal.Evolution.memLp_horizonTimeInclusion
        hTτ.le (Lp.memLp dR)
    · filter_upwards [QuasiMeasurePreserving.ae hqTime hvalueR] with t ht
      simpa only [zT, VT,
        PParabolic.FunctionSpaces.Evolution.HPath.interior_restrictHorizon] using ht
    · have hdInt : Integrable dR μI :=
        (Lp.memLp dR).integrable p.dual.q_one_lt.le
      exact PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative.restrictHorizon
        hdInt hderivR hTτ.le
    · filter_upwards [QuasiMeasurePreserving.ae hqTime htimeSource] with t ht
      intro η
      exact ht η
    · intro φ
      let φfull : PParabolic.Analysis.smoothTestSubmodule (D.carrier ×ˢ Ioo b τ) :=
        ⟨φ.val, φ.property.1, φ.property.2.1, fun q hq => by
          rcases φ.property.2.2 hq with ⟨hx, hbtq, hqT⟩
          exact ⟨hx, hbtq, lt_trans hqT hTτ⟩⟩
      have hzero₁ (q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ)
          (hq : ¬ q.2.val < T) :
          vR q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val
            (q.1, q.2.val) = 0 := by
        have hnot : (q.1, q.2.val) ∉ tsupport φ.val := by
          intro hmem
          exact hq (φ.property.2.2 hmem).2.2
        rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.testTimeDerivative_eq_zero_of_notMem_tsupport hnot]
        simp
      have hzero₂ (q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ)
          (hq : ¬ q.2.val < T) :
          inner ℝ (PParabolic.Equation.pFlux p (GvR q))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
              (q.1, q.2.val)) = 0 := by
        have hnot : (q.1, q.2.val) ∉ tsupport φ.val := by
          intro hmem
          exact hq (φ.property.2.2 hmem).2.2
        rw [backward_producer_test_spatial_gradient_zero hnot]
        simp
      have hzero₃ (q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ)
          (hq : ¬ q.2.val < T) :
          inner ℝ (PParabolic.Equation.pFlux p (G_u (q.1, q.2.val)))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
              (q.1, q.2.val)) = 0 := by
        have hnot : (q.1, q.2.val) ∉ tsupport φ.val := by
          intro hmem
          exact hq (φ.property.2.2 hmem).2.2
        rw [backward_producer_test_spatial_gradient_zero hnot]
        simp
      have hI₁ := backward_producer_integral_horizon D hbT hTτ.le
        (fun q => vR q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val
          (q.1, q.2.val)) hzero₁
      have hI₂ := backward_producer_integral_horizon D hbT hTτ.le
        (fun q => inner ℝ (PParabolic.Equation.pFlux p (GvR q))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
            (q.1, q.2.val))) hzero₂
      have hI₃ := backward_producer_integral_horizon D hbT hTτ.le
        (fun q => inner ℝ (PParabolic.Equation.pFlux p (G_u (q.1, q.2.val)))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
            (q.1, q.2.val))) hzero₃
      have hI₁Short := hI₁
      have hI₂Short := hI₂
      have hI₃Short := hI₃
      change (∫ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
        vT q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val
          (q.1, q.2.val)
        ∂μQT) = _ at hI₁Short
      change (∫ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
        inner ℝ (PParabolic.Equation.pFlux p (GT q))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
            (q.1, q.2.val)) ∂μQT) = _ at hI₂Short
      change (∫ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
        inner ℝ (PParabolic.Equation.pFlux p (G_u (q.1, q.2.val)))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
            (q.1, q.2.val)) ∂μQT) = _ at hI₃Short
      have hfull := hspaceSource φfull
      rw [hI₁Short, hI₂Short, hI₃Short]
      simpa [φfull] using hfull
  refine ⟨V, zR, dR, vR, GvR, hJoint, hvMem, hGvMem, hvalueR, hderivR,
    hterminal, ?_, hnormalizedSource, htimeSource, hspaceSource, hrestriction⟩
  exact PParabolic.Existence.Internal.Replacement.backward_derivative_functional_norm_le hn p D b τ dR

end PParabolic.Existence.Internal.Replacement

end
