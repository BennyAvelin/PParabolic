/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Foundations.Obstacle
public import PParabolic.Coefficient.Obstacle.FluxCompactness
public import PParabolic.Coefficient.Foundations.Geometry
import PParabolic.Coefficient.Penalty.Basic
import PParabolic.Coefficient.Resolutivity.Compactness
import PParabolic.Coefficient.Resolutivity.Envelope
import PParabolic.Equation.Weak.Testing.GradientProductDuality
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity
import PParabolic.FunctionSpaces.TimeDependent.IntervalTransport
import PParabolic.Comparison.Energy.CappedResidual
public import PParabolic.Equation.Weak.Testing.CappedComparison
import PParabolic.Existence.LocalEnergy.Weak.AveragedResidual.PositiveDifferencePath
import all PParabolic.GeneralReference.Capacity.ParabolicCapacityEqSup.HeightSourceProfiles
import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.OriginalSourceResidual
import PParabolic.Regularity.Coefficient.Harnack.Plateau

import PParabolic.Coefficient.Foundations.Representatives
import PParabolic.Coefficient.Equation.Scaling
import PParabolic.Coefficient.Comparison.StoppedCylinders
import PParabolic.Coefficient.Comparison.StoppedLocalization

/-! Weak majorant comparison for smooth penalties and the
signed local flux limit used in the smooth-obstacle construction. The local energy and
source bounds, difference truncation estimate, and bounded supersolution
compactness are proved in `PParabolic.Coefficient.Obstacle.FluxCompactness`. -/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace PParabolic.Coefficient.Internal

open Coefficient.Internal (noncontact obstacleReaction slabSobolev)
open FunctionSpaces (spatialMeasure ZeroTraceClass)
open FunctionSpaces.Evolution (HPath Time timeMeasure initialTime)
open Equation.LocalEnergy.Weak
  (HasEnergyOn cylinderMeasure testTimeDerivative testSpatialGradient SignedCapDistribution
    BottomCapAverage bottomCapAverage_of_zero_initial_path)
open Equation.Internal.LocalEnergy.Weak
  (ae_timeMeasure_iff ae_spatial_sections cappedPositivePart hasEnergyOn_of_profile)
open Equation.Internal.LocalEnergy.Weak.AveragedResidual
  (sourceTimeExtension sourceTimeExtension_memLp backwardDifference_forced_residual)

/-- The signed residual gives the time-regularized capped test for comparison with weak majorants. -/
private theorem signed_cap_of_residual {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b T k : ℝ} (hbT : b < T) (hk : 0 < k)
    (Q : Space n × ℝ → ℝ) (G F : Space n × ℝ → HilbertVec n) (f : Space n × ℝ → ℝ)
    (hE : HasEnergyOn p D b T Q G)
    (hF : MemLp F p.dual.q (cylinderMeasure D b T))
    (hf : MemLp f p.dual.q (cylinderMeasure D b T))
    (z : Time b T → FunctionSpaces.DirichletSpace hn p hD hDb)
    (hs : ∀ᵐ t ∂timeMeasure b T,
      ((z t).scalarLp : Space n → ℝ) =ᵐ[spatialMeasure D] (fun x => max (Q (x,t.val)) 0) ∧
      ((z t).gradientLp : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
        (fun x => if 0 < Q (x,t.val) then G (x,t.val) else 0))
    (hweak : ∀ φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b T), (∀ y, 0 ≤ φ.val y) →
      (∫ y, -Q y * testTimeDerivative φ.val y +
        (∑ i, F y i * testSpatialGradient φ.val y i) - f y * φ.val y
        ∂cylinderMeasure D b T) ≤ 0) :
    SignedCapDistribution D b T k Q G F f := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D b T) :=
    inferInstanceAs (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T))))
  have hQ0 := sourceTimeExtension_memLp Q hE.value_memLp
  have hQ1 : Integrable (sourceTimeExtension b T Q) ((volume.restrict D).prod volume) :=
    memLp_one_iff_integrable.mp
      (sourceTimeExtension_memLp Q (hE.value_memLp.mono_exponent p.q_one_lt.le))
  have hF0 (i : Fin n) := sourceTimeExtension_memLp (fun y => F y i) (hF.eval_piLp i)
  have hf0 := sourceTimeExtension_memLp f hf
  have hr := PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.zeroExtended_forced_residual
    Q (fun i y => F y i) f hweak
  exact PParabolic.Comparison.Energy.signedCapDistribution_of_backward_residual
    hn p hD hDb hbT hk Q G F f hE hF hf z hs fun _ hh φ hφ =>
      backwardDifference_forced_residual p (sourceTimeExtension b T Q)
        (fun i => sourceTimeExtension b T (fun y => F y i)) (sourceTimeExtension b T f)
        hQ0 hQ1 hF0 hf0 hr hh φ hφ

theorem _root_.PParabolic.Coefficient.Internal.obstacle_signedCap_of_residual {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b T k : ℝ} (hbT : b < T) (hk : 0 < k)
    (Q : Space n × ℝ → ℝ) (G F : Space n × ℝ → HilbertVec n) (f : Space n × ℝ → ℝ)
    (hE : HasEnergyOn p D b T Q G)
    (hF : MemLp F p.dual.q (cylinderMeasure D b T))
    (hf : MemLp f p.dual.q (cylinderMeasure D b T))
    (z : Time b T → FunctionSpaces.DirichletSpace hn p hD hDb)
    (hs : ∀ᵐ t ∂timeMeasure b T,
      ((z t).scalarLp : Space n → ℝ) =ᵐ[spatialMeasure D] (fun x => max (Q (x,t.val)) 0) ∧
      ((z t).gradientLp : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
        (fun x => if 0 < Q (x,t.val) then G (x,t.val) else 0))
    (hweak : ∀ φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b T), (∀ y, 0 ≤ φ.val y) →
      (∫ y, -Q y * testTimeDerivative φ.val y +
        (∑ i, F y i * testSpatialGradient φ.val y i) - f y * φ.val y
        ∂cylinderMeasure D b T) ≤ 0) :
    SignedCapDistribution D b T k Q G F f :=
  signed_cap_of_residual hn p hD hDb hbT hk Q G F f hE hF hf z hs hweak

/-- Positive-part comparison when the sources are ordered on the active set. -/
private theorem slab_compare_on_positive_set_local {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [hA : IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b T : ℝ} (hbT : b < T) {P : HPath D b T}
    {u v f₁ f₂ : Space n × ℝ → ℝ} {G H : Space n × ℝ → HilbertVec n}
    (hw : _root_.PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder D b T) u G f₁)
    (hv : _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A (spaceTimeCylinder D b T) v H f₂)
    (hU : HasEnergyOn p D b T u G) (hV : HasEnergyOn p D b T v H)
    (hside : HasZeroLateralProfileOn p hD (Ioo b T) u G)
    (h0 : HasInitialTrace P hbT.le 0)
    (hP : ∀ᵐ t ∂volume.restrict (Icc b T), ∀ ht : t ∈ Icc b T, IsIdentifiedSlice u P ⟨t, ht⟩)
    (hvnonneg : ∀ᵐ y ∂volume.restrict (spaceTimeCylinder D b T), 0 ≤ v y)
    (hsource : ∀ᵐ y ∂volume.restrict (spaceTimeCylinder D b T), v y < u y → f₁ y ≤ f₂ y) :
    ∀ᵐ y ∂volume.restrict (spaceTimeCylinder D b T), u y ≤ v y := by
  let μ := cylinderMeasure D b T
  have hμ : μ = volume.restrict (spaceTimeCylinder D b T) :=
    Measure.prod_restrict D (Ioo b T)
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ :=
    inferInstanceAs (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T))))
  have hμle : μ ≤ volume := hμ ▸ Measure.restrict_le_self
  let Q : Space n × ℝ → ℝ := fun y => u y - v y
  let GQ : Space n × ℝ → HilbertVec n := fun y => G y - H y
  let F : Space n × ℝ → HilbertVec n := fun y => A y (G y) - A y (H y)
  let f : Space n × ℝ → ℝ := f₁ - f₂
  have hQ := HasEnergyOn.Internal.sub_value_gradient hD hDb hU hV
  have hF : MemLp F p.dual.q μ := (memLp_flux p A hμle hU.gradient_memLp (ν := ν) (Λ := Λ)).sub
    (memLp_flux p A hμle hV.gradient_memLp (ν := ν) (Λ := Λ))
  have hf : MemLp f p.dual.q μ :=
    (show MemLp f ∞ μ from hμ.symm ▸ (hw.1.source_memLp.sub hv.1.source_memLp)).mono_exponent le_top
  have hvμ : ∀ᵐ y ∂μ, 0 ≤ v y := hμ.symm ▸ hvnonneg
  have hvs := ae_timeMeasure_iff.mpr (ae_spatial_sections hvμ)
  obtain ⟨zu, _, hzu⟩ := hside
  obtain ⟨zv, _, hzv⟩ := HasEnergyOn.Internal.exists_profile hD hDb hV
  let ZU : Time b T → FunctionSpaces.DirichletSpace hn p hD hDb :=
    fun t => FunctionSpaces.DirichletSpace.fromClass (zu t.val)
  let ZV : Time b T → Sobolev p hD := fun t => zv t.val
  have hzu' : ∀ᵐ t ∂timeMeasure b T,
      (fun x => u (x,t.val)) =ᵐ[spatialMeasure D] (ZU t).scalarLp ∧
      (fun x => G (x,t.val)) =ᵐ[spatialMeasure D] (ZU t).gradientLp := by
    have hs : ∀ᵐ t ∂volume.restrict (Ioo b T),
        (fun x => u (x,t)) =ᵐ[spatialMeasure D] (zu t).val.fst ∧
        (fun x => G (x,t)) =ᵐ[spatialMeasure D] (zu t).val.snd :=
      hzu.mono fun _ ht => ⟨ht.1.symm, ht.2.symm⟩
    exact ae_timeMeasure_iff.mpr hs
  have hzv' : ∀ᵐ t ∂timeMeasure b T,
      ((ZV t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] (fun x => v (x,t.val)) ∧
      ((ZV t).val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D] (fun x => H (x,t.val)) :=
    ae_timeMeasure_iff.mpr hzv
  have hv0 : ∀ᵐ t ∂timeMeasure b T, ∀ᵐ x ∂spatialMeasure D, 0 ≤ (ZV t).val.fst x := by
    filter_upwards [hzv', hvs] with t ht hs
    filter_upwards [ht.1, hs] with x hx hψx
    rw [hx]
    exact hψx
  obtain ⟨z, hz⟩ :=
    PParabolic.Existence.Internal.LocalEnergy.Weak.Testing.exists_original_difference_positive_path
      hU hV ZU ZV hzu' hzv' hv0
  have hres : ∀ φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b T), (∀ y, 0 ≤ φ.val y) →
      (∫ y, -Q y * testTimeDerivative φ.val y +
        (∑ i, F y i * testSpatialGradient φ.val y i) - f y * φ.val y ∂μ) ≤ 0 := by
    intro φ hφ
    have huInt := hw.1.integrableTests φ
    have hvInt := hv.1.integrableTests φ
    have hf₁ := integrable_source_mul_test hw.1.source_memLp φ
    have hf₂ := integrable_source_mul_test hv.1.source_memLp φ
    have hfInt : Integrable (fun z => f z * φ.val z) (volume.restrict (spaceTimeCylinder D b T)) := by
      convert hf₁.sub hf₂ using 1
      funext y
      exact sub_mul (f₁ y) (f₂ y) (φ.val y)
    have hsplit (y : Space n × ℝ) :
        -Q y * testTimeDerivative φ.val y + (∑ i, F y i * testSpatialGradient φ.val y i) -
          f y * φ.val y =
        weakIntegrand A u G φ.val y - weakIntegrand A v H φ.val y - f y * φ.val y := by
      have hinner : ∑ i, F y i * testSpatialGradient φ.val y i =
          inner ℝ (F y) (testSpatialGradient φ.val y) := by
        rw [PiLp.inner_apply]
        simp only [RCLike.inner_apply, conj_trivial]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hinner]
      simp only [Q, F, weakIntegrand, inner_sub_left]
      ring
    rw [hμ, integral_congr_ae (Filter.Eventually.of_forall hsplit)]
    change (∫ y in spaceTimeCylinder D b T,
      (weakIntegrand A u G φ.val - weakIntegrand A v H φ.val) y -
        (fun z => f z * φ.val z) y) ≤ 0
    rw [integral_sub (huInt.sub hvInt) hfInt]
    simp only [Pi.sub_apply]
    rw [integral_sub huInt hvInt]
    have hsplitSource : (∫ y in spaceTimeCylinder D b T, f y * φ.val y) =
        (∫ y in spaceTimeCylinder D b T, f₁ y * φ.val y) -
          (∫ y in spaceTimeCylinder D b T, f₂ y * φ.val y) := by
      simpa only [f, Pi.sub_apply, sub_mul] using integral_sub hf₁ hf₂
    rw [hsplitSource]
    exact sub_nonpos.mpr (sub_le_sub (hw.2 φ hφ) (hv.2 φ hφ))
  obtain ⟨hEi, hFi, _, htest⟩ :=
    signed_cap_of_residual hn p hD hDb hbT (by norm_num : 0 < (1 : ℝ))
      Q GQ F f hQ hF hf z hz hres
  have hdist : SignedCapDistribution D b T 1 Q GQ F 0 := by
    refine ⟨hEi, hFi, by simp, ?_⟩
    intro θ hθ hcθ hsθ hθ01
    have h := htest θ hθ hcθ hsθ hθ01
    have hsrcμ : ∀ᵐ y ∂μ, v y < u y → f₁ y ≤ f₂ y := hμ.symm ▸ hsource
    have hnonpos : (∫ y, f y * (θ y.2 * cappedPositivePart 1 (Q y)) ∂μ) ≤ 0 := by
      apply integral_nonpos_of_ae
      filter_upwards [hsrcμ] with y hy
      by_cases huv : u y ≤ v y
      · simp [cappedPositivePart, Q, max_eq_right (sub_nonpos.mpr huv)]
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hy (lt_of_not_ge huv)))
          (mul_nonneg (hθ01 _).1 (le_min zero_le_one (le_max_right _ _)))
    simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero]
    exact h.trans (add_le_of_nonpos_right hnonpos)
  -- The positive part of the closed penalty path controls the bottom strip.
  let Ppos : HPath D b T := ⟨fun t => Lp.posPart (P t), Lp.continuous_posPart.comp P.continuous⟩
  have hPpos0 : Ppos (initialTime hbT) = 0 := by
    change Lp.posPart (P (initialTime hbT)) = 0
    rw [show P (initialTime hbT) = 0 from h0]
    exact Lp.lipschitzWith_pos_part.compLp_zero _
  have hbcap : BottomCapAverage D b T 1 Q := by
    apply bottomCapAverage_of_zero_initial_path p D hDb hbT (by norm_num)
      Q GQ hQ Ppos hPpos0
    have hPopen := ae_timeMeasure_iff.mpr (ae_mono
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hP)
    filter_upwards [hvs, hPopen] with t ht htP
    have hid := htP (Ioo_subset_Icc_self t.property)
    filter_upwards [ht, hid, Lp.coeFn_posPart (P.interior t)] with x hx hpx hpos
    change max (u (x,t.val) - v (x,t.val)) 0 ≤ Lp.posPart (P.interior t) x
    change u (x,t.val) = P.interior t x at hpx
    rw [hpos, ← hpx]
    exact max_le_max_right _ (sub_le_self _ hx)
  have hflux : ∀ᵐ y ∂μ, 0 ≤ inner ℝ (F y) (if 0 < Q y ∧ Q y < 1 then GQ y else 0) := by
    filter_upwards [ae_mono hμle hA.strictMono] with y hy
    split
    · by_cases h : G y = H y
      · simp [F, GQ, h]
      · exact (hy (G y) (H y) h).le
    · simp
  have hord := Equation.LocalEnergy.Weak.ae_nonpos_of_signedCapDistribution D hbT
    (show (0 : ℝ) < 1 by norm_num) Q GQ F 0 hdist hbcap (by simp) hflux
  have hord' : ∀ᵐ y ∂volume.restrict (spaceTimeCylinder D b T), Q y ≤ 0 := hμ ▸ hord
  exact hord'.mono fun y hy => sub_nonpos.mp hy

theorem _root_.PParabolic.Coefficient.Internal.slab_compare_on_positive_set {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [hA : IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b T : ℝ} (hbT : b < T) {P : HPath D b T}
    {u v f₁ f₂ : Space n × ℝ → ℝ} {G H : Space n × ℝ → HilbertVec n}
    (hw : _root_.PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder D b T) u G f₁)
    (hv : _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A (spaceTimeCylinder D b T) v H f₂)
    (hU : HasEnergyOn p D b T u G) (hV : HasEnergyOn p D b T v H)
    (hside : HasZeroLateralProfileOn p hD (Ioo b T) u G)
    (h0 : HasInitialTrace P hbT.le 0)
    (hP : ∀ᵐ t ∂volume.restrict (Icc b T), ∀ ht : t ∈ Icc b T, IsIdentifiedSlice u P ⟨t, ht⟩)
    (hvnonneg : ∀ᵐ y ∂volume.restrict (spaceTimeCylinder D b T), 0 ≤ v y)
    (hsource : ∀ᵐ y ∂volume.restrict (spaceTimeCylinder D b T), v y < u y → f₁ y ≤ f₂ y) :
    ∀ᵐ y ∂volume.restrict (spaceTimeCylinder D b T), u y ≤ v y :=
  slab_compare_on_positive_set_local hn p (ν := ν) (Λ := Λ) A hD hDb hbT
    hw hv hU hV hside h0 hP hvnonneg hsource

set_option linter.unusedVariables false in
/-- In dimension at least two and the Wiener exponent range, a structural penalty solution on a
ball cylinder with zero parabolic data and a smooth, nonnegative, bounded obstacle compactly
supported in the cylinder lies almost everywhere below each energy-class weak supersolution that
is nonnegative and dominates the obstacle almost everywhere. -/
theorem smoothPenaltyBelowWeakMajorant {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (ψ : (Space n × ℝ) → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hψ : ∀ z, ψ z ∈ Icc 0 a) (hcψ : HasCompactSupport ψ)
    (hsupp : tsupport ψ ⊆ spaceTimeCylinder (euclideanBall R) b c)
    (hψs : ContDiff ℝ (⊤ : ℕ∞) ψ) (N : ℕ) (hN : 0 < N)
    (uN v : (Space n × ℝ) → ℝ) (G : (Space n × ℝ) → HilbertVec n) :
    let D : Set (Space n) := euclideanBall R
    let Q := spaceTimeCylinder D b c
    let B := closure D ×ˢ Icc b c
    ∀ (P : HPath D b c),
      _root_.PParabolic.Coefficient.IsWeakSolutionWith p A Q uN G (obstacleReaction N ψ uN) →
      HasZeroLateralProfileOn p (Analysis.isOpen_euclideanBall R) (Ioo b c) uN G →
      HasInitialTrace P hbc.le 0 →
      (∀ᵐ t ∂volume.restrict (Icc b c), ∀ ht : t ∈ Icc b c, IsIdentifiedSlice uN P ⟨t,ht⟩) →
      Coefficient.IsWeakSupersolution p A Q v →
      slabSobolev p (Analysis.isOpen_euclideanBall R) b c v →
      (∀ᵐ z ∂volume.restrict Q, 0 ≤ v z ∧ ψ z ≤ v z) →
      ∀ᵐ z ∂volume.restrict Q, uN z ≤ v z := by
  intro D Q B P hw hside h0 hP hv hslab hψv
  have hD : IsOpen D := Analysis.isOpen_euclideanBall R
  have hDb : Bornology.IsBounded D := Analysis.isBounded_euclideanBall R
  have hμ : cylinderMeasure D b c = volume.restrict Q := Measure.prod_restrict D (Ioo b c)
  obtain ⟨zu, hzu, huz⟩ := hside
  let incl := FunctionSpaces.ZeroTraceClass.toSobolev p hD
  have hU : HasEnergyOn p D b c uN G :=
    hasEnergyOn_of_profile hD hDb (fun t => incl (zu t))
      (incl.toContinuousLinearMap.comp_memLp' hzu)
      (hμ.symm ▸ hw.1.localBochnerSobolev.1) (hμ.symm ▸ hw.1.coherent.1) huz
  obtain ⟨H, hv⟩ := hv
  obtain ⟨K, hK⟩ :=
    (Equation.Internal.SobolevFoundations.local_profile_iff_energy
      p hD hDb b c v (hμ.symm ▸ hslab.1)).mp hslab.2
  -- Identify the full-slab gradient with the gradient in the weak inequality.
  have hKcoherent := (HasEnergyOn.Internal.toLocalEnergy hK).open_carriers.2
  have hKH := (hv.1.gradient_ae_eq hKcoherent).symm
  have hV := HasEnergyOn.Internal.congr_ae hK EventuallyEq.rfl (hμ.symm ▸ hKH)
  apply slab_compare_on_positive_set_local hn p (ν := ν) (Λ := Λ) A hD hDb hbc
    ⟨hw.1, fun φ _ => (hw.2 φ).le⟩ hv hU hV ⟨zu, hzu, huz⟩ h0 hP
    (hψv.mono fun _ hz => hz.1)
  filter_upwards [hψv] with z hz hlt
  simp [obstacleReaction, max_eq_right (sub_nonpos.mpr (hz.2.trans hlt.le))]

set_option linter.unusedVariables false in
/-- The local flux limit satisfies the signed homogeneous equation wherever the
approximants eventually solve it near the support of each test. -/
theorem finiteSignedFluxLimit {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (M : ℝ) (hM : 0 ≤ M)
    (uj : ℕ → (Space n × ℝ) → ℝ) (Gj : ℕ → (Space n × ℝ) → HilbertVec n)
    (u : (Space n × ℝ) → ℝ) (hj : ∀ j, _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U (uj j) (Gj j))
    (hcap : ∀ j, ∀ᵐ z ∂volume.restrict U, uj j z ∈ Icc 0 M)
    (hconv : TendstoLocallyUniformlyOn uj u atTop U)
    (V₀ : Set (Space n × ℝ)) (hV : IsOpen V₀) (hVU : V₀ ⊆ U)
    (hfree : ∀ K ⊆ V₀, IsCompact K → ∃ O : Set (Space n × ℝ),
      IsOpen O ∧ K ⊆ O ∧ O ⊆ V₀ ∧ ∀ᶠ j in atTop, _root_.PParabolic.Coefficient.IsWeakSolutionWith p A O (uj j) (Gj j)) :
    ∃ G : (Space n × ℝ) → HilbertVec n, _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G ∧
      (∀ (Q : Set (Space n × ℝ)) (hQ : IsOpen Q) (hQc : IsCompact (closure Q))
        (hQU : closure Q ⊆ U), TendstoInMeasure (volume.restrict Q) Gj atTop G ∧
        (∀ j, MemLp (fun z => A z (Gj j z)) p.dual.q (volume.restrict Q)) ∧
        MemLp (fun z => A z (G z)) p.dual.q (volume.restrict Q) ∧
        ∀ H : (Space n × ℝ) → HilbertVec n, MemLp H p.q (volume.restrict Q) →
          Tendsto (fun j => ∫ z in Q, inner ℝ (A z (Gj j z)) (H z)) atTop
            (𝓝 (∫ z in Q, inner ℝ (A z (G z)) (H z)))) ∧
      (∀ φ : Analysis.smoothTestSubmodule U,
        Tendsto (fun j => ∫ z in U, weakIntegrand A (uj j) (Gj j) φ z) atTop
          (𝓝 (∫ z in U, weakIntegrand A u G φ z))) ∧ _root_.PParabolic.Coefficient.IsWeakSolutionWith p A V₀ u G := by
  have hae : ∀ᵐ z ∂volume.restrict U, Tendsto (fun j => uj j z) atTop (𝓝 (u z)) :=
    (ae_restrict_mem hU.measurableSet).mono fun _ hz => hconv.tendsto_at hz
  obtain ⟨G, hsuper, hflux, htest⟩ :=
    boundedSupersolutionFluxCompactness hn p hp ν Λ ν₁ A U hU M hM uj Gj u hj hcap hae
  refine ⟨G, hsuper, hflux, htest, hsuper.1.restrict hV hVU, ?_⟩
  intro φ
  obtain ⟨O, _, hKO, hOV, hO⟩ := hfree (tsupport φ.val) φ.property.2.2 φ.property.2.1
  let φO : Analysis.smoothTestSubmodule O := ⟨φ.val, φ.property.1, φ.property.2.1, hKO⟩
  have hzero : ∀ᶠ j in atTop,
      (∫ z in U, weakIntegrand A (uj j) (Gj j) (smoothTestOfSubset hVU φ) z) = 0 := by
    filter_upwards [hO] with j hjO
    calc
      _ = ∫ z in O, weakIntegrand A (uj j) (Gj j) φO z :=
        (integral_weakIntegrand_of_subset (hOV.trans hVU) φO).symm
      _ = 0 := by simpa only [Pi.zero_apply, zero_mul, integral_zero] using hjO.2 φO
  rw [integral_weakIntegrand_of_subset hVU φ]
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  exact tendsto_nhds_unique_of_eventuallyEq (htest (smoothTestOfSubset hVU φ))
    tendsto_const_nhds hzero

/-- A zero-lateral profile is admissible in the value-only comparison class. -/
private theorem obstacle_slab_sobolev_of_zero_lateral {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) {b c : ℝ} {u : Space n × ℝ → ℝ}
    {G : Space n × ℝ → HilbertVec n}
    (hu : AEStronglyMeasurable u (volume.restrict (spaceTimeCylinder D b c)))
    (hside : HasZeroLateralProfileOn p hD (Ioo b c) u G) : slabSobolev p hD b c u := by
  obtain ⟨w, hw, hwu⟩ := hside
  let incl := FunctionSpaces.ZeroTraceClass.toSobolev p hD
  exact ⟨hu, fun t => incl (w t), incl.toContinuousLinearMap.comp_memLp' hw,
    hwu.mono fun _ h => h.1⟩

/-- Full-slab integrability and the interior coherent gradient give the comparison
profile on a ball. A single buffered cylinder suffices for each spatial test. -/
private theorem obstacle_slab_sobolev_of_coherent {n : ℕ} (p : Exponent)
    {R b c : ℝ} (hR : 0 < R) (hbc : b < c) {u : Space n × ℝ → ℝ}
    {G : Space n × ℝ → HilbertVec n}
    (hu : MemLp u p.q (volume.restrict (spaceTimeCylinder (euclideanBall R) b c)))
    (hG : MemLp G p.q (volume.restrict (spaceTimeCylinder (euclideanBall R) b c)))
    (hcoh : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (spaceTimeCylinder (euclideanBall R) b c) u G) :
    slabSobolev p (Analysis.isOpen_euclideanBall R) b c u := by
  classical
  let D : Set (Space n) := euclideanBall R
  let hD : IsOpen D := Analysis.isOpen_euclideanBall R
  have hμ : cylinderMeasure D b c = volume.restrict (spaceTimeCylinder D b c) :=
    Measure.prod_restrict D (Ioo b c)
  refine ⟨hu.aestronglyMeasurable, (Equation.Internal.SobolevFoundations.local_profile_iff_energy
    p hD (Analysis.isBounded_euclideanBall R) b c u (hμ.symm ▸ hu.aestronglyMeasurable)).mpr ⟨G, ?_⟩⟩
  refine ⟨hμ.symm ▸ hu, hμ.symm ▸ hG, ?_⟩
  obtain ⟨d, hanti, hd, hlim⟩ :=
    Equation.Internal.LocalEnergy.Weak.exists_source_exhaustion_buffers hR hbc
  let E (k : ℕ) : Set (Space n) := euclideanBall (R - d k)
  let I (k : ℕ) : Set ℝ := Ioo (b + d k) (c - d k)
  have he (k : ℕ) : IsOpen (E k) := Analysis.isOpen_euclideanBall _
  have hem : Monotone E := fun k l hkl _ hx =>
    (show spatialLength _ < R - d k from hx).trans_le (sub_le_sub_left (hanti.antitone hkl) R)
  have heD (k : ℕ) : E k ⊆ D := fun _ hx =>
    (show spatialLength _ < R - d k from hx).trans (sub_lt_self _ (hd k).1)
  have hcover : D ⊆ ⋃ k, E k := by
    intro x hx
    have hex : ∀ᶠ k in atTop, d k < R - spatialLength x :=
      hlim.eventually (gt_mem_nhds (sub_pos.mpr hx))
    obtain ⟨k, hk⟩ := hex.exists
    exact mem_iUnion.mpr ⟨k, by change spatialLength x < R - d k; linarith only [hk]⟩
  have hgrad (k : ℕ) := by
    have hcE : IsCompact (closure (E k)) :=
      (Analysis.isBounded_euclideanBall (n := n) (R - d k)).isCompact_closure
    have htime : b + d k < c - d k := by linarith only [(hd k).2.2]
    have hclosed : closure (spaceTimeCylinder (E k) (b + d k) (c - d k)) =
        closure (E k) ×ˢ Icc (b + d k) (c - d k) := by
      rw [spaceTimeCylinder, closure_prod_eq, closure_Ioo htime.ne]
    have hspatial : closure (E k) ⊆ D := by
      have hcont : Continuous fun x : Space n => spatialLength x := by
        simpa only [Analysis.spatialLength_eq_norm, HilbertVec.ofVecL_apply] using
          (HilbertVec.ofVecL n).continuous.norm
      have hclosedSet : IsClosed {x : Space n | spatialLength x ≤ R - d k} :=
        isClosed_le hcont continuous_const
      exact (closure_minimal (fun _ hx => (show spatialLength _ < R - d k from hx).le)
        hclosedSet).trans (fun _ hx =>
          (show spatialLength _ ≤ R - d k from hx).trans_lt (sub_lt_self _ (hd k).1))
    have hsub : closure (spaceTimeCylinder (E k) (b + d k) (c - d k)) ⊆
        spaceTimeCylinder D b c := by
      rw [hclosed]
      exact fun _ hz => ⟨hspatial hz.1,
        (lt_add_of_pos_right _ (hd k).1).trans_le hz.2.1,
        hz.2.2.trans_lt (sub_lt_self _ (hd k).1)⟩
    exact (hcoh.2 (E k) (he k) (b + d k) (c - d k) htime
      (hclosed ▸ hcE.prod isCompact_Icc) hsub).weakGradient
  have hall (k : ℕ) : ∀ᵐ t ∂volume.restrict (Ioo b c), t ∈ I k →
      FunctionSpaces.HasWeakGradientOn (E k) (fun x => u (x,t)) (fun x i => G (x,t) i) :=
    ae_mono Measure.restrict_le_self ((ae_restrict_iff' measurableSet_Ioo).mp (hgrad k))
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_all_iff.mpr hall] with t ht htgrad
  intro i φ hφ hcφ hsφ
  obtain ⟨s, hs⟩ := hcφ.elim_finite_subcover E he (hsφ.trans hcover)
  have hφE : tsupport φ ⊆ E (s.sup id) := by
    intro x hx
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp (hs hx)
    exact hem (Finset.le_sup (f := id) hk) hxk
  obtain ⟨l, hl⟩ := (hlim.eventually (gt_mem_nhds (show 0 < min (t - b) (c - t) from
    lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)))).exists
  let k := max (s.sup id) l
  have hk : t ∈ I k := by
    have hdk := hanti.antitone (le_max_right (s.sup id) l)
    have h₁ := (lt_min_iff.mp hl).1
    have h₂ := (lt_min_iff.mp hl).2
    exact ⟨by linarith only [hdk, h₁], by linarith only [hdk, h₂]⟩
  have hsφk : tsupport φ ⊆ E k := hφE.trans (hem (le_max_left _ _))
  have hleft := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) hD.measurableSet (heD k)
    (fun x (hx : x ∈ D \ E k) => by
      rw [fderiv_of_notMem_tsupport ℝ (fun h => hx.2 (hsφk h)), zero_apply, mul_zero] :
      ∀ x ∈ D \ E k, u (x,t) * fderiv ℝ φ x (FunctionSpaces.Internal.basisVec i) = 0)
  have hright := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) hD.measurableSet (heD k)
    (fun x (hx : x ∈ D \ E k) => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx.2 (hsφk h)), mul_zero] :
      ∀ x ∈ D \ E k, G (x,t) i * φ x = 0)
  rw [hleft, hright]
  exact htgrad k hk i φ hφ hcφ hsφk

/-- A common smooth plateau tests the mass of any source supported on its compact core. -/
private theorem obstacle_mass_eq_cutoff {n : ℕ} {Q K : Set (Space n × ℝ)}
    (hK : IsCompact K) (χ : Analysis.smoothTestSubmodule Q)
    (hχ : ∀ z ∈ K, χ.val z = 1) (μ : Measure Q)
    (hμ : μ.support ⊆ Subtype.val ⁻¹' K) :
    (∫ z : Q, χ.val z.val ∂μ) = (μ (Subtype.val ⁻¹' K)).toReal := by
  let S : Set Q := Subtype.val ⁻¹' K
  have hS : MeasurableSet S := hK.measurableSet.preimage measurable_subtype_coe
  calc
    _ = ∫ z : Q, S.indicator (fun _ => (1 : ℝ)) z ∂μ := by
      apply integral_congr_ae
      filter_upwards [Measure.support_mem_ae (μ := μ)] with z hz
      have hzS : z ∈ S := hμ hz
      rw [indicator_of_mem hzS, hχ z.val hzS]
    _ = _ := by rw [integral_indicator hS]; simp [S, measureReal_def]

open PParabolic.Coefficient.Internal (PositiveIndex HasPenaltyRay HasZeroSlabSolution penaltySource clippedSource gradientEnergy)

/-- Use the source penalties on the same slab and identify their limit by weak minimality. -/
private theorem smooth_obstacle_energy_of_mass_bound {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (M : ℝ) (hM : 0 < M) (K : Set (Space n × ℝ)) (hK : IsCompact K)
    (hKS : K ⊆ spaceTimeCylinder (euclideanBall R) b c)
    (C : ℝ) (hC : 0 ≤ C)
    (hmass : ∀ (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
      (μ : Measure (spaceTimeCylinder (euclideanBall R) b c)),
      IsRieszMeasureWith p A (spaceTimeCylinder (euclideanBall R) b c) v G μ →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (euclideanBall R) b c), v z ∈ Icc 0 M) →
      (μ (Subtype.val ⁻¹' K)).toReal ≤ C)
    (ψ u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) :
    let D : Set (Space n) := euclideanBall R
    let Q := spaceTimeCylinder D b c
    ContDiff ℝ (⊤ : ℕ∞) ψ → tsupport ψ ⊆ K → (∀ z, ψ z ∈ Icc 0 M) →
    _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A Q u G →
    HasZeroLateralProfileOn p (Analysis.isOpen_euclideanBall R) (Ioo b c) u G →
    (∀ᵐ z ∂volume.restrict Q, 0 ≤ u z ∧ ψ z ≤ u z) →
    (∀ v : Space n × ℝ → ℝ, Coefficient.IsWeakSupersolution p A Q v →
      slabSobolev p (Analysis.isOpen_euclideanBall R) b c v →
      (∀ᵐ z ∂volume.restrict Q, 0 ≤ v z ∧ ψ z ≤ v z) →
      ∀ᵐ z ∂volume.restrict Q, u z ≤ v z) →
    ∃ μ : Measure Q, IsRieszMeasureWith p A Q u G μ ∧ μ.support ⊆ Subtype.val ⁻¹' tsupport ψ ∧
      (μ (Subtype.val ⁻¹' K)).toReal ≤ C ∧ gradientEnergy p Q G ≤ M * C / ν := by
  classical
  intro D Q hψ hsψ hbψ hu hside hup hmin
  let Dref : ReferenceDomain n := ReferenceDomain.ofBall R hR
  let ref : ReferenceCylinder n := ⟨Dref, b, c, hbc⟩
  let Ω := continuation Dref b
  have hQΩ : Q ⊆ Ω := fun _ hz => ⟨hz.1, hz.2.1⟩
  have hQ : IsOpen Q := (Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hμ : cylinderMeasure D b c = volume.restrict Q := Measure.prod_restrict D (Ioo b c)
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr (Analysis.isBounded_euclideanBall R).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (volume.restrict Q) := hμ ▸
    (inferInstanceAs (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b c)))))
  have hcψ : HasCompactSupport ψ := hK.of_isClosed_subset isClosed_closure hsψ
  let ψref : ObstacleDatum Dref b := ⟨ψ, fun z => (hbψ z).1,
    ⟨M, by rintro _ ⟨z, rfl⟩; exact (hbψ z).2⟩, hcψ, hsψ.trans (hKS.trans hQΩ)⟩
  have href : tsupport ψref.function ⊆ cylinder ref := hsψ.trans hKS
  let k (j : ℕ) : PositiveIndex := ⟨j + 1, Nat.succ_pos j⟩
  have hex (j : ℕ) := Internal.penaltyContinuation hn p hp ν Λ ν₁ A ref M hM.le ψref
    hψ.continuous (fun z => (hbψ z).2) href (k j)
  choose v F hRay _ hfΩ _ using hex
  let f (j : ℕ) := penaltySource (k j) ψ (v j)
  have hRay' (j : ℕ) : HasPenaltyRay p A ref ψref (k j) (v j) (F j) := hRay j
  have hslab (j : ℕ) : HasZeroSlabSolution p A Dref hbc (v j) (F j) (f j) := hRay' j c hbc
  have hf (j : ℕ) : ∀ᵐ z ∂volume.restrict Q, 0 ≤ f j z ∧
      f j z ≤ ((k j).val : ℝ) * ψ z :=
    (hfΩ j).filter_mono (ae_mono (Measure.restrict_mono hQΩ le_rfl))
      |>.mono fun _ hz => ⟨hz.1, hz.2.1⟩
  have hvb (j : ℕ) : ∀ᵐ z ∂volume.restrict Q, v j z ∈ Icc 0 M :=
    Internal.penalty_ray_slab_bounds hn p hp ν Λ ν₁ A ref M hM.le ψref hψ.continuous
      (fun z => (hbψ z).2) href (k j) hbc (hslab j) ((hf j).mono fun _ hz => hz.2)
  have hclip (j : ℕ) : HasZeroSlabSolution p A Dref hbc (v j) (F j)
      (clippedSource (k j) ψ (v j)) := by
    refine Internal.penalty_slab_congr (ν := ν) (Λ := Λ) (hslab j) .rfl .rfl ?_
    filter_upwards [hvb j] with z hz
    simp only [f, penaltySource, clippedSource, max_eq_left hz.1]
  have hinc : ∀ᵐ z ∂volume.restrict Q, Monotone (fun j => v j z) := by
    have hstep (j : ℕ) : ∀ᵐ z ∂volume.restrict Q, v j z ≤ v (j + 1) z :=
      (Internal.penaltyOrder hn p hp ν Λ ν₁ A ref M hM.le ψref hψ.continuous
        (fun z => (hbψ z).2) href (k j) c hbc (v j) (v (j + 1)) (F j) (F (j + 1))
        (hclip j) (hclip (j + 1))).mono fun _ hz => hz.2.1
    exact (ae_all_iff.mpr hstep).mono fun _ hz => monotone_nat_of_le_succ hz
  have hvu (j : ℕ) : ∀ᵐ z ∂volume.restrict Q, v j z ≤ u z := by
    obtain ⟨P, hP₀, hP⟩ := (hslab j).2.2
    have htime : ∀ᵐ t ∂volume.restrict (Icc b c),
        ∀ ht : t ∈ Icc b c, IsIdentifiedSlice (v j) P ⟨t, ht⟩ := by
      rw [← restrict_Ioo_eq_restrict_Icc]
      exact ae_timeMeasure_iff.mp (hP.mono fun t ht _ => ht)
    exact smoothPenaltyBelowWeakMajorant hn p hp ν Λ ν₁ A R hR b c hbc ψ M hM.le
      hbψ hcψ (hsψ.trans hKS) hψ (k j).val (k j).property (v j) u (F j)
      P (hslab j).1 (hslab j).2.1 hP₀ htime ⟨G, hu⟩
      (obstacle_slab_sobolev_of_zero_lateral p (Analysis.isOpen_euclideanBall R)
        hu.1.localBochnerSobolev.1 hside) hup
  let V := Q \ tsupport ψ
  have hV : IsOpen V := hQ.sdiff (isClosed_tsupport ψ)
  have hVQ : V ⊆ Q := sdiff_subset
  have hzeroSupport (j : ℕ) : ∀ᵐ z ∂volume.restrict Ω, z ∉ tsupport ψ → f j z = 0 := by
    filter_upwards [hfΩ j] with z hz hzψ
    have hψ0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport hzψ
    exact le_antisymm (by simpa only [show ψref.function = ψ from rfl, hψ0, mul_zero] using
      hz.2.1) hz.1
  have hzeroΩ (j : ℕ) : ∀ᵐ z ∂volume.restrict Ω, z ∉ K → f j z = 0 :=
    (hzeroSupport j).mono fun _ hz hK => hz fun h => hK (hsψ h)
  have hzero (j : ℕ) : ∀ᵐ z ∂volume.restrict Q, z ∉ K → f j z = 0 :=
    ae_mono (Measure.restrict_mono hQΩ le_rfl) (hzeroΩ j)
  have hsuper (j : ℕ) : _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A Q (v j) (F j) := by
    have hw := (hslab j).1
    refine ⟨⟨hQ, hw.1.localBochnerSobolev, hw.1.coherent, hw.1.integrableTests, MemLp.zero⟩,
      fun φ hφ => ?_⟩
    have heq : (∫ z in Q, weakIntegrand A (v j) (F j) φ z) = ∫ z in Q, f j z * φ.val z :=
      hw.2 φ
    rw [heq]
    simp only [Pi.zero_apply, zero_mul, integral_zero]
    exact integral_nonneg_of_ae ((hf j).mono fun z hz => mul_nonneg hz.1 (hφ z))
  have hfree (j : ℕ) : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A V (v j) (F j) := by
    have hw := (hslab j).1.restrict hV hVQ
    refine ⟨⟨hV, hw.1.localBochnerSobolev, hw.1.coherent, hw.1.integrableTests, MemLp.zero⟩,
      fun φ => ?_⟩
    rw [hw.2 φ]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hV.measurableSet,
      ae_mono (Measure.restrict_mono (hVQ.trans hQΩ) le_rfl) (hzeroSupport j)] with z hz hfz
    simp only [hfz hz.2, Pi.zero_apply, zero_mul]
  obtain ⟨χ, _, hχ⟩ := Analysis.Internal.PotentialTheory.exists_smoothTest_cutoff hQ hK hKS
  have hχ1 : ∀ z ∈ K, χ.val z = 1 := subset_of_mem_nhdsSet hχ
  have hmassSlab (j : ℕ) : (∫ z in Q, f j z) = ∫ z in Ω, f j z := by
    have hΩ : IsOpen Ω := Dref.isOpen.prod isOpen_Ioi
    have hlocal (W : Set (Space n × ℝ)) (hW : IsOpen W) (hKW : K ⊆ W)
        (hz : ∀ᵐ z ∂volume.restrict W, z ∉ K → f j z = 0) :
        (∫ z in W, f j z) = ∫ z in K, f j z := by
      apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hW.measurableSet.nullMeasurableSet hKW
      exact ((ae_restrict_iff' hW.measurableSet).mp hz).mono fun _ h hdiff => h hdiff.1 hdiff.2
    exact (hlocal Q hQ hKS (hzero j)).trans
      (hlocal Ω hΩ (hKS.trans hQΩ) (hzeroΩ j)).symm
  have hreactionMass (j : ℕ) : (∫ z in Ω, f j z) = ∫ z in Q, weakIntegrand A (v j) (F j) χ z := by
    calc
      _ = ∫ z in Q, f j z := (hmassSlab j).symm
      _ = ∫ z in Q, f j z * χ.val z := by
        apply integral_congr_ae
        filter_upwards [hzero j] with z hz
        by_cases hzK : z ∈ K
        · rw [hχ1 z hzK, mul_one]
        · rw [hz hzK, zero_mul]
      _ = _ := ((hslab j).1.2 χ).symm
  have hmassBound (j : ℕ) : (∫ z in Ω, f j z) ≤ C := by
    obtain ⟨μ, hμj⟩ := (existsUnique_rieszMeasureWith (hsuper j)).exists
    rw [hreactionMass j, hμj.2.2.2 χ, obstacle_mass_eq_cutoff hK χ hχ1 μ
      ((hμj.support_subset_of_weakSolution (isClosed_tsupport ψ) ⟨F j, hfree j⟩).trans
        (preimage_mono hsψ))]
    exact hmass (v j) (F j) μ hμj (hvb j)
  have hbud (j : ℕ) : gradientEnergy p Q (F j) ≤ M * C / ν := by
    obtain ⟨P, _, hP⟩ := (hslab j).2.2
    have hE := Internal.penaltyFiniteEnergy hn p hp ν Λ ν₁ A ref M hM.le ψref hψ.continuous
      (fun z => (hbψ z).2) href hM (k j) (v j) (F j) (hRay' j) c hbc P hP
    have hν := IsPStructure.ν_pos p Λ A (ν := ν)
    apply (le_div_iff₀ hν).mpr
    rw [mul_comm]
    exact (le_add_of_nonneg_left (mul_nonneg (by norm_num) (sq_nonneg _))).trans
      (hE.trans (mul_le_mul_of_nonneg_left (hmassBound j) hM.le))
  let w (z : Space n × ℝ) := ⨆ j, v j z
  have hwbdd : ∀ᵐ z ∂volume.restrict Q, BddAbove (range fun j => v j z) := by
    filter_upwards [ae_all_iff.mpr hvb] with z hz
    exact ⟨M, by rintro _ ⟨j, rfl⟩; exact (hz j).2⟩
  have hwlim : ∀ᵐ z ∂volume.restrict Q, Tendsto (fun j => v j z) atTop (𝓝 (w z)) :=
    (hinc.and hwbdd).mono fun _ hz => tendsto_atTop_ciSup hz.1 hz.2
  have hwcap : ∀ᵐ z ∂volume.restrict Q, w z ∈ Icc 0 M := by
    filter_upwards [hwlim, ae_all_iff.mpr hvb] with z hz hb
    exact ⟨ge_of_tendsto' hz (fun j => (hb j).1), le_of_tendsto' hz (fun j => (hb j).2)⟩
  have hwu : ∀ᵐ z ∂volume.restrict Q, w z ≤ u z := by
    filter_upwards [hwlim, ae_all_iff.mpr hvu] with z hz hb
    exact le_of_tendsto' hz hb
  obtain ⟨H, hw, hlocal, htest⟩ :=
    boundedSupersolutionFluxCompactness hn p hp ν Λ ν₁ A Q hQ M hM.le v F w hsuper hvb hwlim
  have hF (j : ℕ) : MemLp (F j) p.q (volume.restrict Q) :=
    hμ ▸ Internal.slab_gradient_memLp p (ν := ν) (Λ := Λ) Dref (hslab j).1 (hslab j).2.1
  obtain ⟨σ, _, hσ⟩ := Internal.exists_ae_subsequence_of_compact_tendstoInMeasure
    hQ F H (fun j => (hF j).aestronglyMeasurable) (by
      intro L hL hLQ ε hε
      obtain ⟨O, hO, hLO, hOQ, hOc⟩ := exists_open_between_and_isCompact_closure hL hQ hLQ
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((hlocal O hO hOc hOQ).1 ε hε) (fun _ => zero_le) fun _ =>
          Measure.restrict_mono_set _ hLO _)
  let B := M * C / ν
  have hν := IsPStructure.ν_pos p Λ A (ν := ν)
  have hB : 0 ≤ B := div_nonneg (mul_nonneg hM.le hC) hν.le
  have hFlp (j : ℕ) : eLpNorm (F j) p.q (volume.restrict Q) ≤ ENNReal.ofReal (B ^ p.val⁻¹) := by
    rw [(hF j).eLpNorm_eq_integral_rpow_norm p.q_ne_zero p.q_lt_top.ne, p.q_toReal]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) (hbud j) (inv_nonneg.mpr p.pos.le))
  have hHlp : eLpNorm H p.q (volume.restrict Q) ≤ ENNReal.ofReal (B ^ p.val⁻¹) :=
    Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall fun j => hFlp (σ j))
      (fun j => (hF (σ j)).aestronglyMeasurable) hw.1.coherent.1 hσ
  have hH : MemLp H p.q (volume.restrict Q) :=
    (memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero).2 (hHlp.trans_lt ENNReal.ofReal_lt_top)
  have hHE : gradientEnergy p Q H ≤ B := by
    rw [hH.eLpNorm_eq_integral_rpow_norm p.q_ne_zero p.q_lt_top.ne, p.q_toReal] at hHlp
    have hnonneg : 0 ≤ gradientEnergy p Q H :=
      integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
    have hle := (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hB _)).mp hHlp
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnonneg _) hle p.pos.le
    change (gradientEnergy p Q H ^ p.val⁻¹) ^ p.val ≤ (B ^ p.val⁻¹) ^ p.val at hpow
    rwa [Real.rpow_inv_rpow hnonneg p.pos.ne', Real.rpow_inv_rpow hB p.pos.ne'] at hpow
  have hwmeas := hw.1.localBochnerSobolev.1
  have hwLp : MemLp w p.q (volume.restrict Q) :=
    MemLp.of_bound hwmeas M (hwcap.mono fun _ hz => (Real.norm_of_nonneg hz.1).trans_le hz.2)
  have hwslab := obstacle_slab_sobolev_of_coherent p hR hbc hwLp hH hw.1.coherent

  -- The reaction mass divided by the penalty index controls the contact deficit.
  let r (j : ℕ) (z : Space n × ℝ) := max (ψ z - v j z) 0
  let rlim (z : Space n × ℝ) := max (ψ z - w z) 0
  have hrmeas (j : ℕ) : AEStronglyMeasurable (r j) (volume.restrict Q) :=
    (continuous_id.max continuous_const).comp_aestronglyMeasurable
      (hψ.continuous.aestronglyMeasurable.sub (hsuper j).1.localBochnerSobolev.1)
  have hrbound (j : ℕ) : ∀ᵐ z ∂volume.restrict Q, ‖r j z‖ ≤ M := by
    filter_upwards [hvb j] with z hz
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le ((sub_le_self _ hz.1).trans (hbψ z).2) hM.le
  have hrlim : ∀ᵐ z ∂volume.restrict Q, Tendsto (fun j => r j z) atTop (𝓝 (rlim z)) :=
    hwlim.mono fun _ hz => (tendsto_const_nhds.sub hz).max tendsto_const_nhds
  have hrIntegralLimit := tendsto_integral_of_dominated_convergence (fun _ => M) hrmeas
    (integrable_const _) hrbound hrlim
  have hrtest (j : ℕ) : ((j : ℝ) + 1) * (∫ z in Q, r j z) ≤ C := by
    rw [← integral_const_mul]
    exact (le_of_eq (show (∫ z in Q, ((j : ℝ) + 1) * r j z) = ∫ z in Q, f j z from by
      simp only [f, penaltySource, r, k, Nat.cast_add, Nat.cast_one])).trans
      ((hmassSlab j).trans_le (hmassBound j))
  have hsmall : Tendsto (fun j => ∫ z in Q, r j z) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => integral_nonneg fun _ => le_max_right _ _)
      (g := fun j : ℕ => C / ((j : ℝ) + 1))
    · intro j
      exact (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hrtest j)
    · exact tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hr0 : (∫ z in Q, rlim z) = 0 := tendsto_nhds_unique hrIntegralLimit hsmall
  have hrint : Integrable rlim (volume.restrict Q) := by
    apply (integrable_const M).mono'
      ((continuous_id.max continuous_const).comp_aestronglyMeasurable
        (hψ.continuous.aestronglyMeasurable.sub hwmeas))
    filter_upwards [hwcap] with z hz
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le ((sub_le_self _ hz.1).trans (hbψ z).2) hM.le
  have hrzero : rlim =ᵐ[volume.restrict Q] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => le_max_right _ _) hrint).mp hr0
  have hwψ : ∀ᵐ z ∂volume.restrict Q, 0 ≤ w z ∧ ψ z ≤ w z := by
    filter_upwards [hwcap, hrzero] with z hz hrz
    exact ⟨hz.1, sub_nonpos.mp ((le_max_left (ψ z - w z) 0).trans (le_of_eq hrz))⟩
  have heq : w =ᵐ[volume.restrict Q] u := by
    filter_upwards [hwu, hmin w ⟨H, hw⟩ hwslab hwψ] with z hz hz'
    exact le_antisymm hz hz'

  -- The signed tests survive the limit on the entire complement of the source carrier.
  have hwfree : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A V w H := by
    refine ⟨hw.1.restrict hV hVQ, fun φ => ?_⟩
    have hvanish (j : ℕ) :
        (∫ z in Q, weakIntegrand A (v j) (F j) (smoothTestOfSubset hVQ φ) z) = 0 := by
      rw [← integral_weakIntegrand_of_subset hVQ φ]
      simpa only [Pi.zero_apply, zero_mul, integral_zero] using (hfree j).2 φ
    rw [integral_weakIntegrand_of_subset hVQ φ]
    simp only [Pi.zero_apply, zero_mul, integral_zero]
    exact tendsto_nhds_unique_of_eventuallyEq (htest (smoothTestOfSubset hVQ φ))
      tendsto_const_nhds (Eventually.of_forall hvanish)
  obtain ⟨μ, hμw⟩ := (existsUnique_rieszMeasureWith hw).exists
  have hsupport := hμw.support_subset_of_weakSolution (isClosed_tsupport ψ) ⟨H, hwfree⟩
  have hmassμ : (μ (Subtype.val ⁻¹' K)).toReal ≤ C := by
    rw [← obstacle_mass_eq_cutoff hK χ hχ1 μ (hsupport.trans (preimage_mono hsψ)), ← hμw.2.2.2 χ]
    exact le_of_tendsto' (htest χ) fun j => (hreactionMass j).symm.trans_le (hmassBound j)
  have hμu := hμw.congr_value heq
  have hHG := hμu.1.gradient_ae_eq hu.1.coherent
  have hgrad : gradientEnergy p Q H = gradientEnergy p Q G :=
    integral_congr_ae (hHG.fun_comp fun ξ => ‖ξ‖ ^ p.val)
  have hμG : IsRieszMeasureWith p A Q u G μ := by
    refine ⟨hu.1, hμu.2.1, hμu.2.2.1, fun φ => ?_⟩
    calc
      _ = ∫ z in Q, weakIntegrand A u H φ z := by
        apply integral_congr_ae
        filter_upwards [hHG] with z hz
        simp only [weakIntegrand, hz]
      _ = _ := hμu.2.2.2 φ
  exact ⟨μ, hμG, hsupport, hmassμ, hgrad ▸ hHE⟩

set_option linter.unusedVariables false in
/-- The common carrier bounds the energies, and each individual obstacle bounds
the support of its source in the continuous obstacle construction on a ball. -/
private theorem smooth_obstacle_family_energy_on_supports {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c) (a : ℝ) (ha : 0 ≤ a)
    (K : Set (Space n × ℝ)) (hK : IsCompact K)
    (hKS : K ⊆ spaceTimeCylinder (euclideanBall R) b c)
    (ψj uj : ℕ → (Space n × ℝ) → ℝ) :
    let D : Set (Space n) := euclideanBall R
    let Q := spaceTimeCylinder D b c
    let B := closure D ×ˢ Icc b c
    (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψj j) ∧ tsupport (ψj j) ⊆ K ∧
      (∀ z, ψj j z ∈ Icc 0 a) ∧ ContinuousOn (uj j) B ∧
      (∀ z ∈ B, uj j z ∈ Icc 0 a ∧ ψj j z ≤ uj j z) ∧
      (∀ z ∈ parabolicBoundary D b c, uj j z = 0) ∧
      (∃ G : (Space n × ℝ) → HilbertVec n, _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A Q (uj j) G ∧
        HasZeroLateralProfileOn p (Analysis.isOpen_euclideanBall R) (Ioo b c) (uj j) G ∧
        _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (noncontact Q (ψj j) (uj j)) (uj j) G) ∧
      (∀ v : (Space n × ℝ) → ℝ, Coefficient.IsWeakSupersolution p A Q v →
        slabSobolev p (Analysis.isOpen_euclideanBall R) b c v →
        (∀ᵐ z ∂volume.restrict Q, 0 ≤ v z ∧ ψj j z ≤ v z) →
        ∀ᵐ z ∂volume.restrict Q, uj j z ≤ v z)) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ∃ (G : (Space n × ℝ) → HilbertVec n) (μ : Measure Q),
      IsRieszMeasureWith p A Q (uj j) G μ ∧ μ.support ⊆ Subtype.val ⁻¹' tsupport (ψj j) ∧
      (μ (Subtype.val ⁻¹' K)).toReal ≤ C ∧
      HasZeroLateralProfileOn p (Analysis.isOpen_euclideanBall R) (Ioo b c) (uj j) G ∧
      (∫ z in Q, ‖G z‖ ^ p.val) ≤ C := by
  intro D Q B hj
  let M := a + 1
  have hM : 0 < M := lt_add_of_le_of_pos ha zero_lt_one
  have haM : a ≤ M := le_add_of_nonneg_right zero_le_one
  have hQ : IsOpen Q := (Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  obtain ⟨C, hC, hbound⟩ :=
    Internal.boundedRieszEnergyMassOnCompact p (ν := ν) (Λ := Λ) A hQ hM.le K hK hKS
  have hmass (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (μ : Measure Q)
      (hμ : IsRieszMeasureWith p A Q v G μ)
      (hv : ∀ᵐ z ∂volume.restrict Q, v z ∈ Icc 0 M) : (μ (Subtype.val ⁻¹' K)).toReal ≤ C :=
    (le_add_of_nonneg_left (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)).trans
      (hbound v G μ hμ (hv.mono fun _ hz => (Real.norm_of_nonneg hz.1).trans_le hz.2))
  refine ⟨max C (M * C / ν), hC.trans (le_max_left _ _), fun j => ?_⟩
  obtain ⟨hψ, hsψ, hbψ, _, hbu, _, ⟨G, hsup, hside, _⟩, hmin⟩ := hj j
  have hmajor : ∀ᵐ z ∂volume.restrict Q, 0 ≤ uj j z ∧ ψj j z ≤ uj j z := by
    filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
    have hb := hbu z ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩
    exact ⟨hb.1.1, hb.2⟩
  obtain ⟨μ, hμ, hsupp, hm, hE⟩ :=
    smooth_obstacle_energy_of_mass_bound hn p hp ν Λ ν₁ A R hR b c hbc M hM K hK hKS
      C hC hmass (ψj j) (uj j) G hψ hsψ (fun z => ⟨(hbψ z).1, (hbψ z).2.trans haM⟩)
      hsup hside hmajor hmin
  exact ⟨G, μ, hμ, hsupp, hm.trans (le_max_left _ _), hside, hE.trans (le_max_right _ _)⟩

set_option linter.unusedVariables false in
/-- The common source support and full-slab gradient bounds for the smooth
obstacle solutions in the continuous obstacle construction on a ball. -/
theorem smoothObstacleFamilyEnergy {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c) (a : ℝ) (ha : 0 ≤ a)
    (K : Set (Space n × ℝ)) (hK : IsCompact K)
    (hKS : K ⊆ spaceTimeCylinder (euclideanBall R) b c)
    (ψj uj : ℕ → (Space n × ℝ) → ℝ) :
    let D : Set (Space n) := euclideanBall R
    let Q := spaceTimeCylinder D b c
    let B := closure D ×ˢ Icc b c
    (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψj j) ∧ tsupport (ψj j) ⊆ K ∧
      (∀ z, ψj j z ∈ Icc 0 a) ∧ ContinuousOn (uj j) B ∧
      (∀ z ∈ B, uj j z ∈ Icc 0 a ∧ ψj j z ≤ uj j z) ∧
      (∀ z ∈ parabolicBoundary D b c, uj j z = 0) ∧
      (∃ G : (Space n × ℝ) → HilbertVec n, _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A Q (uj j) G ∧
        HasZeroLateralProfileOn p (Analysis.isOpen_euclideanBall R) (Ioo b c) (uj j) G ∧
        _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (noncontact Q (ψj j) (uj j)) (uj j) G) ∧
      (∀ v : (Space n × ℝ) → ℝ, Coefficient.IsWeakSupersolution p A Q v →
        slabSobolev p (Analysis.isOpen_euclideanBall R) b c v →
        (∀ᵐ z ∂volume.restrict Q, 0 ≤ v z ∧ ψj j z ≤ v z) →
        ∀ᵐ z ∂volume.restrict Q, uj j z ≤ v z)) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ∃ (G : (Space n × ℝ) → HilbertVec n) (μ : Measure Q),
      IsRieszMeasureWith p A Q (uj j) G μ ∧ μ.support ⊆ Subtype.val ⁻¹' K ∧
      (μ (Subtype.val ⁻¹' K)).toReal ≤ C ∧
      HasZeroLateralProfileOn p (Analysis.isOpen_euclideanBall R) (Ioo b c) (uj j) G ∧
      (∫ z in Q, ‖G z‖ ^ p.val) ≤ C := by
  intro D Q B hj
  obtain ⟨C, hC, hCJ⟩ :=
    smooth_obstacle_family_energy_on_supports hn p hp ν Λ ν₁ A R hR b c hbc a ha K hK hKS ψj uj hj
  refine ⟨C, hC, fun j => ?_⟩
  obtain ⟨G, μ, hμ, hsupp, hmass, hside, henergy⟩ := hCJ j
  exact ⟨G, μ, hμ, hsupp.trans (preimage_mono (hj j).2.1), hmass, hside, henergy⟩

/-- Match the zero-reference Sobolev profile with the original gradient on a finite
horizon of the penalty continuation. -/
private theorem outer_penalty_lateral_profile {n : ℕ} (p : Exponent) (A : StructureOperator n)
    (D : ReferenceDomain n) {b T : ℝ} {u f : Space n × ℝ → ℝ}
    {G : Space n × ℝ → HilbertVec n}
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D.carrier b T) u G f)
    (hzero : HasZeroReferenceValues p D b u) :
    HasZeroLateralProfile p D (Ioo b T) u G := by
  have htime : Ioo b T ⊆ Ioi b := fun _ ht => ht.1
  have hmeasure : cylinderMeasure D.carrier b T =
      volume.restrict (spaceTimeCylinder D.carrier b T) :=
    Measure.prod_restrict D.carrier (Ioo b T)
  obtain ⟨_, ⟨w, hw, hval⟩, _⟩ := hzero
  have hwSlab := hw.mono_measure (Measure.restrict_mono_set _ htime)
  have hvalSlab : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((w t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D.carrier] (fun x => u (x, t)) :=
    ae_mono (Measure.restrict_mono_set _ htime) hval
  let incl := FunctionSpaces.ZeroTraceClass.toSobolev p D.isOpen
  let W (t : ℝ) := incl (w t)
  have hW := incl.toContinuousLinearMap.comp_memLp' hwSlab
  have hWt := Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr hW
  obtain ⟨_, H, _, hH, hrep, _⟩ :=
    FunctionSpaces.Internal.BochnerFoundations.exists_fullSobolev_joint_representatives
      p D.isOpen b T (fun t => W t.val) hWt.aestronglyMeasurable
  let i : Space n × Time b T → Space n × ℝ := fun z => (z.1, z.2.val)
  have hi : MeasurableEmbedding i := MeasurableEmbedding.id.prodMap
    (MeasurableEmbedding.subtype_coe (s := Ioo b T) measurableSet_Ioo)
  obtain ⟨L, hL, hLH⟩ := hi.exists_measurable_extend hH.measurable (fun _ => ⟨0⟩)
  have hLt : ∀ᵐ t ∂timeMeasure b T,
      ((W t.val).val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D.carrier]
        fun x => L (x, t.val) := by
    filter_upwards [hrep] with t ht
    filter_upwards [ht.2.1] with x hx
    exact hx.trans (congrFun hLH (x, t)).symm
  have hLrep : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((W t).val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D.carrier]
        fun x => L (x, t) := ae_timeMeasure_iff.mp hLt
  have hEnergy : HasEnergyOn p D.carrier b T u L :=
    hasEnergyOn_of_profile D.isOpen D.isBounded W hW
      (hmeasure.symm ▸ hu.1.rawEnergy.1) hL.aestronglyMeasurable
      ((hvalSlab.and hLrep).mono fun _ ht => ⟨ht.1, ht.2⟩)
  have hGL := hu.1.gradient_ae_eq (HasEnergyOn.Internal.toLocalEnergy hEnergy).open_carriers.2
  have hLG : L =ᵐ[cylinderMeasure D.carrier b T] G := hmeasure.symm ▸ hGL.symm
  refine ⟨w, hwSlab, ?_⟩
  filter_upwards [hvalSlab, hLrep, ae_spatial_sections hLG] with t hv hLt hGt
  exact ⟨hv, hLt.trans hGt⟩

/-- The common cutoff and initial strip for the outer approximation of
`def:parabolic-capacity`. -/
theorem outerObstacleFamilyEnergy {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Q₀ : ReferenceCylinder n) (a : ℝ) (ha : 0 < a) (K : Set (Space n × ℝ))
    (hK : IsCompact K) (hKQ : K ⊆ cylinder Q₀) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
      ∀ (ψ : ObstacleDatum Q₀.domain Q₀.bottom) (u : (Space n × ℝ) → ℝ)
        (G : (Space n × ℝ) → HilbertVec n) (k : ℕ),
        0 < k → Continuous ψ.function → tsupport ψ.function ⊆ K → (∀ z, ψ.function z ≤ a) →
        _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (continuation Q₀.domain Q₀.bottom) u G
          (obstacleReaction k ψ.function u) →
        HasZeroReferenceValues p Q₀.domain Q₀.bottom u →
        ContinuousOn u (continuation Q₀.domain Q₀.bottom) →
        (∀ z ∈ continuation Q₀.domain Q₀.bottom, 0 ≤ u z ∧ u z ≤ a) →
        (∫ z in continuation Q₀.domain Q₀.bottom, obstacleReaction k ψ.function u z) ≤ C ∧
        (∫ z in continuation Q₀.domain Q₀.bottom, ‖G z‖ ^ p.val) ≤ C ∧
        ∀ z ∈ Q₀.domain.carrier ×ˢ Ioo Q₀.bottom (Q₀.bottom + δ), u z = 0 := by
  obtain ⟨η, hη01, hηone⟩ :=
    Analysis.Internal.PotentialTheory.exists_smoothTest_cutoff (isOpen_cylinder Q₀) hK hKQ
  have hηK : K ⊆ interior {z | η.val z = 1} :=
    subset_interior_iff_mem_nhdsSet.mpr hηone
  obtain ⟨C, hC⟩ := Internal.penaltyUniformMassEnergy hn p hp ν Λ ν₁ A Q₀ a ha η.val
    η.property.1 η.property.2.1 η.property.2.2 hη01
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, Q₀.bottom + δ ≤ z.2 := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, zero_lt_one, fun z hz => (h ▸ hz).elim⟩
    · obtain ⟨z, hz, hzmin⟩ := hK.exists_isMinOn h continuous_snd.continuousOn
      refine ⟨z.2 - Q₀.bottom, sub_pos.mpr (hKQ hz).2.1, fun y hy => ?_⟩
      have hzy : z.2 ≤ y.2 := hzmin hy
      linarith only [hzy]
  have hτ : Q₀.bottom < Q₀.bottom + δ := lt_add_of_pos_right _ hδ
  refine ⟨max C 0, δ, le_max_right _ _, hδ, ?_⟩
  intro ψ u G k hk hψ hψK hψa hu hzero huc hub
  let index : PositiveIndex := ⟨k, hk⟩
  have havg : Tendsto (initialSquareAverage Q₀.domain.carrier Q₀.bottom u)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hrange : range (Subtype.val : {δ : ℝ // 0 < δ} → ℝ) ∈ 𝓝[>] (0 : ℝ) := by
      change range (Subtype.val : Ioi (0 : ℝ) → ℝ) ∈ 𝓝[>] (0 : ℝ)
      rw [Subtype.range_coe]
      exact self_mem_nhdsWithin
    have h := hzero.2.2
    change Tendsto ((initialSquareAverage Q₀.domain.carrier Q₀.bottom u) ∘ Subtype.val)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) at h
    rwa [← tendsto_map'_iff, map_comap_of_mem hrange] at h
  have hRay : HasPenaltyRay p A Q₀ ψ index u G := by
    intro T hT
    have hsub : spaceTimeCylinder Q₀.domain.carrier Q₀.bottom T ⊆
        continuation Q₀.domain Q₀.bottom := fun _ hz => ⟨hz.1, hz.2.1⟩
    have hOpen : IsOpen (spaceTimeCylinder Q₀.domain.carrier Q₀.bottom T) :=
      Q₀.domain.isOpen.prod isOpen_Ioo
    have hslab : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder Q₀.domain.carrier Q₀.bottom T)
        u G (penaltySource index ψ.function u) := hu.restrict hOpen hsub
    have hside := outer_penalty_lateral_profile p A Q₀.domain hslab hzero
    have hcap : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder Q₀.domain.carrier Q₀.bottom T),
        |u z| ≤ a :=
      (ae_restrict_mem hOpen.measurableSet).mono fun z hz =>
        (abs_of_nonneg (hub z (hsub hz)).1).trans_le (hub z (hsub hz)).2
    obtain ⟨P, hP⟩ := Internal.bounded_slab_pivot p Q₀.domain hT (ν := ν) (Λ := Λ) hslab hside a hcap
    exact ⟨hslab, hside, P,
      PParabolic.Internal.TierC.ParabolicCapacityEqSup.hpath_initial_eq_zero_of_square_average
        hT u P (hP.mono fun _ ht => ht.symm) havg, hP⟩
  obtain ⟨_, hmass, _, henergy, _⟩ := hC ψ hψ hψa (hψK.trans hηK) index u G hRay
  refine ⟨hmass.trans (le_max_left _ _), henergy.trans (le_max_left _ _), ?_⟩
  obtain ⟨v, _, _, huniq, _, _, hstrip, _⟩ :=
    Internal.penaltyContinuation hn p hp ν Λ ν₁ A Q₀ a ha.le ψ hψ hψa (hψK.trans hKQ) index
  let S := Q₀.domain.carrier ×ˢ Ioo Q₀.bottom (Q₀.bottom + δ)
  have hS : IsOpen S := Q₀.domain.isOpen.prod isOpen_Ioo
  have hSsub : S ⊆ continuation Q₀.domain Q₀.bottom := fun _ hz => ⟨hz.1, hz.2.1⟩
  have huv : u =ᵐ[volume.restrict S] v :=
    ae_restrict_of_ae_restrict_of_subset hSsub (huniq u ⟨G, hRay⟩)
  have hvzero := (hstrip (Q₀.bottom + δ) hτ (fun z hz => hδK z (hψK hz))).1
  have huzero : u =ᵐ[volume.restrict S] (fun _ => 0) := huv.trans hvzero
  exact Measure.eqOn_open_of_ae_eq huzero hS (huc.mono hSsub) continuousOn_const

/-- The nonnegative reaction gives the homogeneous supersolution inequality. -/
private theorem penalty_is_weak_supersolution {n : ℕ} (p : Exponent) (A : StructureOperator n)
    {Q : Set (Space n × ℝ)} {ψ u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {N : ℕ} (hw : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A Q u G (obstacleReaction N ψ u)) :
    _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A Q u G := by
  refine ⟨⟨hw.1.isOpen, hw.1.localBochnerSobolev, hw.1.coherent, hw.1.integrableTests, MemLp.zero⟩,
    fun φ hφ => ?_⟩
  rw [hw.2 φ]
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  exact integral_nonneg fun z =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (le_max_right (ψ z - u z) 0)) (hφ z)

/-- A fixed plateau tests the reaction on its entire compact carrier. -/
private theorem penalty_reaction_mass_bound {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {Q : Set (Space n × ℝ)} (hQ : IsOpen Q)
    {ψ : Space n × ℝ → ℝ} (hcψ : HasCompactSupport ψ) (hsupp : tsupport ψ ⊆ Q)
    {a : ℝ} (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
      (N : ℕ), _root_.PParabolic.Coefficient.IsWeakSolutionWith p A Q u G (obstacleReaction N ψ u) →
      (∀ z ∈ Q, u z ∈ Icc 0 a) → (∫ z in Q, obstacleReaction N ψ u z) ≤ C := by
  let K := tsupport ψ
  have hK : IsCompact K := hcψ
  obtain ⟨C, hC, hmass⟩ :=
    Internal.boundedRieszEnergyMassOnCompact p (ν := ν) (Λ := Λ) A hQ ha K hK hsupp
  obtain ⟨χ, _, hχ⟩ := Analysis.Internal.PotentialTheory.exists_smoothTest_cutoff hQ hK hsupp
  have hχ1 : ∀ z ∈ K, χ.val z = 1 := subset_of_mem_nhdsSet hχ
  refine ⟨C, hC, fun u G N hw hu => ?_⟩
  let f := obstacleReaction N ψ u
  have hzero (z : Space n × ℝ) (hz : z ∈ Q) (hzK : z ∉ K) : f z = 0 := by
    have hψ0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport hzK
    have hzle : ψ z ≤ u z := hψ0.symm ▸ (hu z hz).1
    simp only [f, obstacleReaction, max_eq_right (sub_nonpos.mpr hzle), mul_zero]
  let V := Q \ K
  have hV : IsOpen V := hQ.sdiff hK.isClosed
  have hfree : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A V u G := by
    have hwV := hw.restrict hV sdiff_subset
    refine ⟨⟨hV, hwV.1.localBochnerSobolev, hwV.1.coherent, hwV.1.integrableTests, MemLp.zero⟩,
      fun φ => ?_⟩
    rw [hwV.2 φ]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hV.measurableSet] with z hz
    simp only [show obstacleReaction N ψ u z = 0 from hzero z hz.1 hz.2, zero_mul, Pi.zero_apply]
  obtain ⟨μ, hμ⟩ := (existsUnique_rieszMeasureWith (penalty_is_weak_supersolution p A hw)).exists
  have htest : (∫ z in Q, f z) = ∫ z in Q, f z * χ.val z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
    by_cases hzK : z ∈ K
    · rw [hχ1 z hzK, mul_one]
    · rw [hzero z hz hzK, zero_mul]
  change (∫ z in Q, f z) ≤ C
  rw [htest, ← hw.2 χ, hμ.2.2.2 χ, obstacle_mass_eq_cutoff hK χ hχ1 μ
    (hμ.support_subset_of_weakSolution hK.isClosed ⟨G, hfree⟩)]
  have hb : ∀ᵐ z ∂volume.restrict Q, ‖u z‖ ≤ a := by
    filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
    exact (Real.norm_of_nonneg (hu z hz).1).trans_le (hu z hz).2
  exact (le_add_of_nonneg_left (integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg (G z)) _)).trans
    (hmass u G μ hμ hb)

open Regularity.LocalEnergy.Degenerate (measureToPointCylinder)
open Regularity.Internal.LocalEnergy.Degenerate
  (measureToPointBackwardCube measureToPointCenteredFactor measureToPointCenteredFactor_bounds)

private theorem centered_penalty_cylinder_eq {n : ℕ} (p : Exponent) (z : Space n × ℝ)
    {r : ℝ} (hr : 0 < r) :
    measureToPointCylinder z.1 z.2 r p = Metric.ball z.1 r ×ˢ Metric.ball z.2 (r ^ p.val) := by
  ext y
  simp only [measureToPointCylinder, measureToPointBackwardCube, mem_prod, mem_ofPred_eq,
    Metric.mem_ball, Real.dist_eq, dist_pi_lt_iff hr, mem_Ioo, Real.rpow_eq_pow, abs_lt]
  constructor <;> rintro ⟨hs, hl, hu⟩ <;> exact ⟨hs, by linarith, by linarith⟩

/-- A fixed cutoff mass bound makes the low set small on an interior cylinder
on which the obstacle exceeds the tested level by a fixed amount. -/
private theorem penalty_small_low_set {n : ℕ} {Q S : Set (Space n × ℝ)}
    (hS : IsOpen S) (hSQ : S ⊆ Q) {z₀ : Space n × ℝ} (hz₀ : z₀ ∈ S)
    (hSfin : volume S ≠ ∞)
    {ψ : Space n × ℝ → ℝ} {M d β C : ℝ} (hd : 0 < d) (hβ : 0 < β)
    (hψ : ∀ z ∈ S, M + d ≤ ψ z) :
    ∃ N : ℕ, 0 < N ∧ ∀ (u : Space n × ℝ → ℝ),
      Integrable (obstacleReaction N ψ u) (volume.restrict Q) →
      (∫ z in Q, obstacleReaction N ψ u z) ≤ C →
      volume {y | y ∈ S ∧ u y ≤ M} ≤ ENNReal.ofReal β * volume S := by
  let m := (ENNReal.ofReal β * volume S).toReal
  have hSpos : 0 < volume S := hS.measure_pos volume ⟨z₀, hz₀⟩
  have hm : 0 < m := ENNReal.toReal_pos
    (mul_ne_zero (ENNReal.ofReal_pos.mpr hβ).ne' hSpos.ne')
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSfin)
  obtain ⟨k, hk⟩ := exists_nat_gt (C / (d * m))
  let N := k + 1
  have hN : 0 < N := Nat.succ_pos k
  have hlarge : C < ((N : ℝ) * d) * m := by
    have hk' : C / (d * m) < (N : ℝ) := hk.trans_le (by exact_mod_cast Nat.le_succ k)
    calc
      C < (N : ℝ) * (d * m) := (div_lt_iff₀ (mul_pos hd hm)).mp hk'
      _ = ((N : ℝ) * d) * m := (mul_assoc ..).symm
  refine ⟨N, hN, fun u hf hmass => ?_⟩
  let f := obstacleReaction N ψ u
  let E := {y | y ∈ S ∧ u y ≤ M}
  have hEf : E ⊆ {y | (N : ℝ) * d ≤ f y} := by
    intro y hy
    have hy' : d ≤ ψ y - u y := by linarith only [hψ y hy.1, hy.2]
    exact mul_le_mul_of_nonneg_left (hy'.trans (le_max_left _ _)) (Nat.cast_nonneg N)
  have hf0 : ∀ y, 0 ≤ f y := fun _ => mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _)
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict S)
    (ae_of_all _ hf0) (hf.mono_measure (Measure.restrict_mono_set _ hSQ)) ((N : ℝ) * d)
  have hmark' : ((N : ℝ) * d) * (volume E).toReal ≤ ∫ y in S, f y := by
    rw [measureReal_def, Measure.restrict_apply' hS.measurableSet] at hmark
    change ((N : ℝ) * d) * _ ≤ _ at hmark
    apply le_trans _ hmark
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg N) hd.le)
    exact ENNReal.toReal_mono (ne_of_lt ((measure_mono inter_subset_right).trans_lt hSfin.lt_top))
      (measure_mono fun y hy => ⟨hEf hy, hy.1⟩)
  have hInt : (∫ y in S, f y) ≤ ∫ y in Q, f y :=
    integral_mono_measure (Measure.restrict_mono_set _ hSQ) (ae_of_all _ hf0) hf
  by_contra! hbad
  have hbad' : m < (volume E).toReal := (ENNReal.toReal_lt_toReal
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSfin)
    (ne_of_lt ((measure_mono (show E ⊆ S from fun _ hy => hy.1)).trans_lt hSfin.lt_top))).mpr hbad
  have hpos : 0 < (N : ℝ) * d := mul_pos (Nat.cast_pos.mpr hN) hd
  exact (not_lt_of_ge ((hmark'.trans hInt).trans hmass))
    (hlarge.trans (mul_lt_mul_of_pos_left hbad' hpos))

/-- Uniform proximity to the obstacle locally follows from the structural
lower-level iteration, using the reaction mass to control its first low set. -/
private theorem penalty_pointwise_contact {n : ℕ} (hn : 2 ≤ n) (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [hA : IsPStructure p ν Λ A]
    {Q : Set (Space n × ℝ)} (hQ : IsOpen Q) (hQfin : volume Q ≠ ∞)
    {ψ : Space n × ℝ → ℝ} (hψ : Continuous ψ)
    {u : ℕ → Space n × ℝ → ℝ} {G : ℕ → Space n × ℝ → HilbertVec n}
    (hw : ∀ N, 0 < N → _root_.PParabolic.Coefficient.IsWeakSolutionWith p A Q (u N) (G N) (obstacleReaction N ψ (u N)))
    (hu : ∀ N, 0 < N → ContinuousOn (u N) Q)
    (hu0 : ∀ N, 0 < N → ∀ z ∈ Q, 0 ≤ u N z)
    (C : ℝ) (hmass : ∀ N, 0 < N → (∫ y in Q, obstacleReaction N ψ (u N) y) ≤ C)
    (h : ℝ) (hh : 0 < h) (z : Space n × ℝ) (hz : z ∈ Q) :
    ∃ N : ℕ, 0 < N ∧ ψ z < u N z + h := by
  by_cases hsmall : ψ z ≤ h / 2
  · exact ⟨1, Nat.one_pos, by linarith only [hsmall, hh, hu0 1 Nat.one_pos z hz]⟩
  let M := ψ z - h / 4
  let d := h / 8
  let θ := (ψ z - h / 2) / M
  have hM : 0 < M := by dsimp [M]; linarith only [not_le.mp hsmall, hh]
  have hd : 0 < d := div_pos hh (by norm_num)
  have hθ : 0 < θ := div_pos (sub_pos.mpr (not_le.mp hsmall)) hM
  have hθ1 : θ < 1 := (div_lt_one hM).mpr (by dsimp [M]; linarith only [hh])
  obtain ⟨β, hβ, _, hlevel⟩ :=
    Harnack.exists_centered_lower_iteration n hn p hA.ν_pos hA.Λ_pos θ M hθ hθ1 hM
  have hzU : z ∈ Q ∩ ψ ⁻¹' Ioi (M + d) :=
    ⟨hz, by change M + d < ψ z; dsimp [M, d]; linarith only [hh]⟩
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.mp
    (hQ.inter (isOpen_Ioi.preimage hψ)) z hzU
  let r := min (ρ / 2) 1
  have hr : 0 < r := lt_min (div_pos hρ (by norm_num)) zero_lt_one
  have hrρ : r < ρ := (min_le_left _ _).trans_lt (by linarith only [hρ])
  have hrp : r ^ p.val ≤ r := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge hr (min_le_right _ _) p.one_lt.le :
        r ^ p.val ≤ r ^ (1 : ℝ))
  let S := measureToPointCylinder z.1 z.2 r p
  have hSball : S = Metric.ball z.1 r ×ˢ Metric.ball z.2 (r ^ p.val) :=
    centered_penalty_cylinder_eq p z hr
  have hS : IsOpen S := hSball ▸ Metric.isOpen_ball.prod Metric.isOpen_ball
  have hzS : z ∈ S := by
    rw [hSball]
    exact ⟨Metric.mem_ball_self hr, Metric.mem_ball_self (Real.rpow_pos_of_pos hr _)⟩
  have hScl : closure S ⊆ Q ∩ ψ ⁻¹' Ioi (M + d) := by
    apply (closure_minimal (t := Metric.closedBall z r) ?_ Metric.isClosed_closedBall).trans
    · exact (Metric.closedBall_subset_ball hrρ).trans hρU
    · rw [hSball]
      intro y hy
      exact Metric.mem_closedBall.mpr (by
        rw [Prod.dist_eq]
        exact max_le (Metric.mem_ball.mp hy.1).le ((Metric.mem_ball.mp hy.2).le.trans hrp))
  have hSQ : S ⊆ Q := subset_closure.trans (hScl.trans inter_subset_left)
  have hSfin : volume S ≠ ∞ := ne_of_lt ((measure_mono hSQ).trans_lt hQfin.lt_top)
  obtain ⟨N, hN, hNsmall⟩ := penalty_small_low_set hS hSQ hzS hSfin hd hβ
    (fun y hy => (hScl (subset_closure hy)).2.le)
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQfin
  have hf := ((hw N hN).1.source_memLp.mono_exponent (show (1 : ℝ≥0∞) ≤ ∞ from le_top))
  have hbad := hNsmall (u N) (memLp_one_iff_integrable.mp hf) (hmass N hN)
  have hsuper := penalty_is_weak_supersolution p A (hw N hN)
  have hfloor : ∀ᵐ y ∂volume.restrict S, (0 : ℝ) ≤ u N y :=
    (ae_restrict_mem hS.measurableSet).mono fun y hy => hu0 N hN y (hSQ hy)
  have hlow := hlevel A Q hQ z.1 z.2 r 0 hr (hScl.trans inter_subset_left) (u N) (G N)
    hsuper hfloor (by simpa only [zero_add] using hbad)
  let r' := measureToPointCenteredFactor p * r
  let S' := measureToPointCylinder z.1 z.2 r' p
  have hr' : 0 < r' := mul_pos (measureToPointCenteredFactor_bounds p).1 hr
  have hS'ball : S' = Metric.ball z.1 r' ×ˢ Metric.ball z.2 (r' ^ p.val) :=
    centered_penalty_cylinder_eq p z hr'
  have hS' : IsOpen S' := hS'ball ▸ Metric.isOpen_ball.prod Metric.isOpen_ball
  have hzS' : z ∈ S' := by
    rw [hS'ball]
    exact ⟨Metric.mem_ball_self hr', Metric.mem_ball_self (Real.rpow_pos_of_pos hr' _)⟩
  have hfactor : measureToPointCenteredFactor p ≤ 1 :=
    (measureToPointCenteredFactor_bounds p).2.le.trans (by norm_num)
  have hr'r : r' ≤ r := mul_le_of_le_one_left hr.le hfactor
  have hS'Q : S' ⊆ Q := by
    rw [hS'ball]
    exact (Set.prod_mono (Metric.ball_subset_ball hr'r)
      (Metric.ball_subset_ball (Real.rpow_le_rpow hr'.le hr'r p.pos.le))).trans (hSball ▸ hSQ)
  have heq : EqOn (fun y => max (θ * M) (u N y)) (u N) S' :=
    Measure.eqOn_open_of_ae_eq
      (hlow.mono fun _ hy => max_eq_right (by simpa only [zero_add] using hy))
      hS' (ContinuousOn.sup continuousOn_const ((hu N hN).mono hS'Q)) ((hu N hN).mono hS'Q)
  have hzlow := (le_max_left (θ * M) (u N z)).trans (heq hzS').le
  rw [show θ * M = ψ z - h / 2 from div_mul_cancel₀ _ hM.ne'] at hzlow
  exact ⟨N, hN, by linarith only [hzlow, hh]⟩

set_option linter.unusedVariables false in
/-- The actual smooth-obstacle penalties have a common modulus on the closed slab. -/
theorem smoothPenaltyUniformModulus {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (ψ : (Space n × ℝ) → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hψ : ∀ z, ψ z ∈ Icc 0 a) (hcψ : HasCompactSupport ψ)
    (hsupp : tsupport ψ ⊆ spaceTimeCylinder (euclideanBall R) b c)
    (hψs : ContDiff ℝ (⊤ : ℕ∞) ψ) (uN : ℕ → (Space n × ℝ) → ℝ) :
    let D : Set (Space n) := euclideanBall R
    let Q := spaceTimeCylinder D b c
    let B := closure D ×ˢ Icc b c
    (∀ N : ℕ, 0 < N → ∃ (G : (Space n × ℝ) → HilbertVec n) (P : HPath D b c),
      _root_.PParabolic.Coefficient.IsWeakSolutionWith p A Q (uN N) G (obstacleReaction N ψ (uN N)) ∧
      HasZeroLateralProfileOn p (Analysis.isOpen_euclideanBall R) (Ioo b c) (uN N) G ∧
      HasInitialTrace P hbc.le 0 ∧
      (∀ᵐ t ∂volume.restrict (Icc b c), ∀ ht : t ∈ Icc b c, IsIdentifiedSlice (uN N) P ⟨t,ht⟩)) →
    (∀ N : ℕ, 0 < N → ContinuousOn (uN N) B) →
    (∀ N : ℕ, 0 < N → ∀ z ∈ Q, uN N z ∈ Icc 0 a) →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (N : ℕ), 0 < N → ∀ z ∈ B, ∀ y ∈ B, dist z y < δ → |uN N z - uN N y| < ε := by
  classical
  intro D Q B hdata hcont hcap ε hε
  have hD : IsOpen D := Analysis.isOpen_euclideanBall R
  have hDb : Bornology.IsBounded D := Analysis.isBounded_euclideanBall R
  have hQ : IsOpen Q := hD.prod isOpen_Ioo
  have hB : IsCompact B :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hDb.closure).prod isCompact_Icc
  have hcl : closure Q = B := by rw [show Q = D ×ˢ Ioo b c from rfl, closure_prod_eq, closure_Ioo hbc.ne]
  have hQB : Q ⊆ B := hcl ▸ subset_closure
  have hQfin : volume Q ≠ ∞ := ((measure_mono hQB).trans_lt hB.measure_lt_top).ne
  have hμ : cylinderMeasure D b c = volume.restrict Q := Measure.prod_restrict D (Ioo b c)
  have hQcont (N : ℕ) (hN : 0 < N) : ContinuousOn (uN N) Q := (hcont N hN).mono hQB
  choose G P hsol hside hinit htrace using hdata
  let G' (N : ℕ) : Space n × ℝ → HilbertVec n := if hN : 0 < N then G N hN else 0
  have hw (N : ℕ) (hN : 0 < N) :
      _root_.PParabolic.Coefficient.IsWeakSolutionWith p A Q (uN N) (G' N) (obstacleReaction N ψ (uN N)) := by
    simpa only [G', dif_pos hN] using hsol N hN
  have hside' (N : ℕ) (hN : 0 < N) :
      HasZeroLateralProfileOn p hD (Ioo b c) (uN N) (G' N) := by
    simpa only [G', dif_pos hN] using hside N hN
  have hE (N : ℕ) (hN : 0 < N) : HasEnergyOn p D b c (uN N) (G' N) := by
    obtain ⟨Z, hZ, hrep⟩ := hside' N hN
    let incl := FunctionSpaces.ZeroTraceClass.toSobolev p hD
    exact hasEnergyOn_of_profile hD hDb (fun t => incl (Z t))
      (incl.toContinuousLinearMap.comp_memLp' hZ)
      (hμ.symm ▸ (hw N hN).1.localBochnerSobolev.1) (hμ.symm ▸ (hw N hN).1.coherent.1) hrep
  have hcompare (M N : ℕ) (hM : 0 < M) (hN : 0 < N) (k : ℝ) (hk : 0 ≤ k)
      (hsource : ∀ z ∈ Q, uN N z + k < uN M z →
        obstacleReaction M ψ (uN M) z ≤ obstacleReaction N ψ (uN N) z) :
      ∀ z ∈ B, uN M z ≤ uN N z + k := by
    let v := fun z => uN N z + k
    have hW := hw M hM
    have hV := (hw N hN).add_const k
    have hnonneg : ∀ᵐ z ∂volume.restrict Q, 0 ≤ v z :=
      (ae_restrict_mem hQ.measurableSet).mono fun z hz => add_nonneg (hcap N hN z hz).1 hk
    have hs := (ae_restrict_mem (μ := volume) hQ.measurableSet).mono fun z hz => hsource z hz
    have hae := slab_compare_on_positive_set_local hn p (ν := ν) (Λ := Λ) A hD hDb hbc
      ⟨hW.1, fun φ _ => (hW.2 φ).le⟩ ⟨hV.1, fun φ _ => (hV.2 φ).ge⟩
      (hE M hM) (HasEnergyOn.Internal.add_const_bounded hDb (hE N hN) k)
      (hside' M hM) (hinit M hM) (htrace M hM) hnonneg hs
    have hvc : ContinuousOn v B := (hcont N hN).add continuousOn_const
    have heq : EqOn (fun z => max (uN M z) (v z)) v Q :=
      Measure.eqOn_open_of_ae_eq (hae.mono fun _ hz => max_eq_right hz) hQ
        (ContinuousOn.sup (hQcont M hM) (hvc.mono hQB)) (hvc.mono hQB)
    have hle : ∀ z ∈ Q, uN M z ≤ v z := fun z hz =>
      (le_max_left (uN M z) (v z)).trans (heq hz).le
    rw [← hcl]
    exact le_on_closure hle (hcl.symm ▸ hcont M hM) (hcl.symm ▸ hvc)
  have horder (M N : ℕ) (hM : 0 < M) (hMN : M ≤ N) (z : Space n × ℝ) (hz : z ∈ B) :
      uN M z ≤ uN N z := by
    have hN := hM.trans_le hMN
    have hs (y : Space n × ℝ) (_hy : y ∈ Q) (hy' : uN N y + 0 < uN M y) :
        obstacleReaction M ψ (uN M) y ≤ obstacleReaction N ψ (uN N) y := by
      exact mul_le_mul (by exact_mod_cast hMN)
        (max_le_max_right _ (sub_le_sub_left (by simpa only [add_zero] using hy'.le) _))
        (le_max_right _ _) (Nat.cast_nonneg _)
    simpa only [add_zero] using hcompare M N hM hN 0 le_rfl hs z hz
  obtain ⟨C, _, hmass⟩ := penalty_reaction_mass_bound p (ν := ν) (Λ := Λ) A hQ hcψ hsupp ha
  let k := ε / 3
  have hk : 0 < k := div_pos hε (by norm_num)
  let U (N : {N : ℕ // 0 < N}) := Q ∩ (fun z => uN N z + k - ψ z) ⁻¹' Ioi 0
  have hU (N : {N : ℕ // 0 < N}) : IsOpen (U N) :=
    (((hQcont N N.property).add continuousOn_const).sub hψs.continuous.continuousOn).isOpen_inter_preimage
      hQ isOpen_Ioi
  have hcover : tsupport ψ ⊆ ⋃ N, U N := by
    intro z hz
    obtain ⟨N, hN, hNz⟩ := penalty_pointwise_contact hn p (ν := ν) (Λ := Λ) A
      hQ hQfin hψs.continuous hw hQcont (fun N hN y hy => (hcap N hN y hy).1)
      C (fun N hN => hmass (uN N) (G' N) N (hw N hN) (hcap N hN)) k hk z (hsupp hz)
    exact mem_iUnion.mpr ⟨⟨N, hN⟩, hsupp hz, sub_pos.mpr hNz⟩
  -- Monotonicity promotes a finite cover of the obstacle support to one index.
  obtain ⟨F, hF⟩ := hcψ.elim_finite_subcover U hU hcover
  let M := F.sup Subtype.val + 1
  have hM : 0 < M := Nat.succ_pos _
  have hmajor (z : Space n × ℝ) (hz : z ∈ Q) : ψ z ≤ uN M z + k := by
    by_cases hzK : z ∈ tsupport ψ
    · obtain ⟨N, hNF, hzN⟩ := mem_iUnion₂.mp (hF hzK)
      have hNM : N.val ≤ M := (Finset.le_sup (f := Subtype.val) hNF).trans (Nat.le_succ _)
      exact (sub_pos.mp hzN.2).le.trans (add_le_add (horder N M N.property hNM z (hQB hz)) le_rfl)
    · rw [image_eq_zero_of_notMem_tsupport hzK]
      exact add_nonneg (hcap M hM z hz).1 hk.le
  -- Above the shifted majorant the larger penalty has zero reaction.
  have htail (N : ℕ) (hMN : M ≤ N) (z : Space n × ℝ) (hz : z ∈ B) :
      uN M z ≤ uN N z ∧ uN N z ≤ uN M z + k := by
    refine ⟨horder M N hM hMN z hz, hcompare N M (hM.trans_le hMN) hM k hk.le ?_ z hz⟩
    intro y hy hy'
    have hzero : ψ y - uN N y ≤ 0 := sub_nonpos.mpr ((hmajor y hy).trans hy'.le)
    simpa only [obstacleReaction, max_eq_right hzero, mul_zero] using
      (mul_nonneg (Nat.cast_nonneg M) (le_max_right (ψ y - uN M y) 0))
  let I := {N : ℕ // N ∈ Finset.Icc 1 M}
  let : Fintype I := (Finset.finite_toSet (Finset.Icc 1 M)).fintype
  let : Nonempty I := ⟨⟨M, Finset.mem_Icc.mpr ⟨hM, le_rfl⟩⟩⟩
  have hfinite (N : I) := Metric.uniformContinuousOn_iff.mp
    (hB.uniformContinuousOn_of_continuous (hcont N (Finset.mem_Icc.mp N.property).1)) k hk
  choose δ hδ hbound using hfinite
  obtain ⟨i, hi⟩ := Finite.exists_min δ
  refine ⟨δ i, hδ i, fun N hN z hz y hy hzy => ?_⟩
  have hosc (j : ℕ) (hj : 0 < j) (hjM : j ≤ M) :
      |uN j z - uN j y| < k := by
    let l : I := ⟨j, Finset.mem_Icc.mpr ⟨hj, hjM⟩⟩
    simpa only [Real.dist_eq] using hbound l z hz y hy (hzy.trans_le (hi l))
  by_cases hNM : N ≤ M
  · exact (hosc N hN hNM).trans (by dsimp [k]; linarith only [hε])
  have hMosc := abs_lt.mp (hosc M hM le_rfl)
  have htz := htail N (le_of_not_ge hNM) z hz
  have hty := htail N (le_of_not_ge hNM) y hy
  apply abs_lt.mpr
  constructor <;> dsimp only [k] at * <;> linarith only [hMosc.1, hMosc.2, htz.1, htz.2, hty.1, hty.2, hε]

/-- Identify the closed values of a finite-slab solution by finite-slab uniqueness. -/
private theorem finite_penalty_closed_values {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (ref : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a)
    (ψ : ObstacleDatum ref.domain ref.bottom) (hψ : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a) (hsupp : tsupport ψ.function ⊆ cylinder ref)
    (k : Internal.PositiveIndex) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hu : Internal.HasZeroSlabSolution p A ref.domain ref.bottom_lt_top u G
      (Internal.penaltySource k ψ.function u))
    (hpos : ∀ z ∈ cylinder ref, 0 ≤ u z)
    (hc : ContinuousOn u (closure ref.domain.carrier ×ˢ Icc ref.bottom ref.top)) :
    Internal.HasClosedZeroValues ref.domain ref.bottom ref.top u := by
  let Q := cylinder ref
  let B := closure ref.domain.carrier ×ˢ Icc ref.bottom ref.top
  have hQ : IsOpen Q := ref.domain.isOpen.prod isOpen_Ioo
  have hQB : Q ⊆ B := Set.prod_mono subset_closure Ioo_subset_Icc_self
  have hcl : closure Q = B := by
    rw [show Q = ref.domain.carrier ×ˢ Ioo ref.bottom ref.top from rfl, closure_prod_eq,
      closure_Ioo ref.bottom_lt_top.ne]
  obtain ⟨w, H, hray, _, hsource, _, _, _⟩ :=
    Internal.penaltyContinuation hn p hp ν Λ ν₁ A ref a ha ψ hψ hψa hsupp k
  obtain ⟨v, hvae, hv, _, _⟩ := Internal.penaltyClosedHorizonContinuity
    hn p hp ν Λ ν₁ A ref a ha ψ hψ hψa hsupp k w H hray ref.top ref.bottom_lt_top
  obtain ⟨r, _, huniq⟩ :=
    Internal.penaltyBoundedReaction hn p hp ν Λ ν₁ A ref a ha ψ hψ hψa hsupp k ref.top ref.bottom_lt_top
  have hclip (d : Space n × ℝ → ℝ) (F : Space n × ℝ → HilbertVec n)
      (hd : Internal.HasZeroSlabSolution p A ref.domain ref.bottom_lt_top d F (Internal.penaltySource k ψ.function d))
      (hdpos : ∀ᵐ z ∂volume.restrict Q, 0 ≤ d z) :
      Internal.HasZeroSlabSolution p A ref.domain ref.bottom_lt_top d F (Internal.clippedSource k ψ.function d) := by
    apply Internal.penalty_slab_congr (ν := ν) (Λ := Λ) hd .rfl .rfl
    filter_upwards [hdpos] with z hz
    simp only [Internal.penaltySource, Internal.clippedSource, max_eq_left hz]
  have hwpos : ∀ᵐ z ∂volume.restrict Q, 0 ≤ w z := by
    have hsub : Q ⊆ continuation ref.domain ref.bottom := fun _ hz => ⟨hz.1, hz.2.1⟩
    filter_upwards [ae_mono (Measure.restrict_mono_set _ hsub) hsource] with z hz
    have hk : (0 : ℝ) < k.val := by exact_mod_cast k.property
    have hle : max (ψ.function z - w z) 0 ≤ ψ.function z := le_of_mul_le_mul_left hz.2.1 hk
    have hdiff := (le_max_left (ψ.function z - w z) 0).trans hle
    linarith only [hdiff]
  have hueq : u =ᵐ[volume.restrict Q] v :=
    (huniq u ⟨G, hclip u G hu ((ae_restrict_mem hQ.measurableSet).mono fun z hz => hpos z hz)⟩).trans
      ((huniq w ⟨H, hclip w H (hray ref.top ref.bottom_lt_top) hwpos⟩).symm.trans
        (Filter.EventuallyEq.symm hvae))
  have heq : EqOn u v B :=
    (Measure.eqOn_open_of_ae_eq hueq hQ (hc.mono hQB) (hv.1.mono hQB)).of_subset_closure
      hc hv.1 hQB hcl.ge
  refine ⟨hc, fun x hx => (heq ⟨hx, left_mem_Icc.mpr ref.bottom_lt_top.le⟩).trans (hv.2.1 x hx), ?_⟩
  exact fun x hx t ht => (heq ⟨frontier_subset_closure hx, ht⟩).trans (hv.2.2 x hx t ht)

/-- Use weak Bochner compactness on the interior-time subtype for the
profile measured on the real open interval. -/
private theorem penalty_time_weak_limit {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : Exponent) {b c : ℝ} (hbc : b < c)
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (s : ℕ → Lp X p.q (volume.restrict (Ioo b c)))
    (C : ℝ) (hC : ∀ j, ‖s j‖ ≤ C) :
    ∃ (w : Lp X p.q (volume.restrict (Ioo b c))) (σ : ℕ → ℕ),
      StrictMono σ ∧
        ∀ L : StrongDual ℝ (Lp X p.q (volume.restrict (Ioo b c))),
          Tendsto (fun j => L (s (σ j))) atTop (𝓝 (L w)) := by
  let κ : Measure ℝ := volume.restrict (Ioo b c)
  let I := Time b c
  let incl : I → ℝ := Subtype.val
  let inv : ℝ → I := Equation.Internal.timeSubtypeRepresentative hbc
  have hi : MeasurePreserving incl (timeMeasure b c) κ := measurePreserving_subtype_coe measurableSet_Ioo
  have hr : MeasurePreserving inv κ (timeMeasure b c) :=
    Equation.Internal.measurePreserving_timeSubtypeRepresentative hbc
  let R := Lp.compMeasurePreservingₗᵢ ℝ incl hi (E := X) (p := p.q)
  let S := (Lp.compMeasurePreservingₗᵢ ℝ inv hr (E := X) (p := p.q)).toContinuousLinearMap
  have hSR (g : Lp X p.q κ) : S (R g) = g := by
    change Lp.compMeasurePreserving inv hr (Lp.compMeasurePreserving incl hi g) = g
    rw [← Lp.compMeasurePreserving_comp_apply]
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving g (hi.comp hr),
      ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := b) (b := c))] with t ht htI
    have ht' : incl (inv t) = t := by simp [incl, inv, Equation.Internal.timeSubtypeRepresentative, htI]
    exact ht.trans (congrArg (fun t : ℝ => g t) ht')
  obtain ⟨w₀, σ, hσ, _, hweak, _⟩ :=
    FunctionSpaces.Internal.BochnerFoundations.exists_time_bochner_weak_subsequence hbc p
      hX (fun j => R (s j)) ⟨C, fun j => by rw [R.norm_map]; exact hC j⟩
  refine ⟨S w₀, σ, hσ, fun L => ?_⟩
  exact (hweak (L.comp S)).congr (fun j => congrArg L (hSR (s (σ j))))

/-- The value projection of the weak Bochner limit agrees with the strong
limit of the projected profiles. -/
private theorem penalty_weak_projection_eq {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (V : X →L[ℝ] Y) (s : ℕ → X) (w : X) (y : Y) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hweak : ∀ L : StrongDual ℝ X, Tendsto (fun j => L (s (σ j))) atTop (𝓝 (L w)))
    (hstrong : Tendsto (fun j => V (s j)) atTop (𝓝 y)) :
    V w = y := by
  apply (NormedSpace.inclusionInDoubleDualLi ℝ (E := Y)).injective
  apply ContinuousLinearMap.ext
  intro L
  change L (V w) = L y
  have hw := hweak (L.comp V)
  have hy := (L.continuous.tendsto y).comp (hstrong.comp hσ.tendsto_atTop)
  exact tendsto_nhds_unique hw hy

/-- The joint gradient of a zero-trace profile agrees with the coherent
gradient of the same weak supersolution. -/
private theorem zero_lateral_of_joint_penalty_profile {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (w : ℝ → ZeroTraceClass p hD)
    (hw : MemLp w p.q (volume.restrict (Ioo b c)))
    {u : Space n × ℝ → ℝ} {H G : Space n × ℝ → HilbertVec n}
    (hu : AEStronglyMeasurable u (cylinderMeasure D b c))
    (hH : AEStronglyMeasurable H (cylinderMeasure D b c))
    {A : StructureOperator n} (hweakU : _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A (spaceTimeCylinder D b c) u G)
    (hrep : ∀ᵐ t ∂volume.restrict (Ioo b c),
      ((w t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] (fun x => u (x,t)) ∧
      ((w t).val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D] (fun x => H (x,t))) :
    HasZeroLateralProfileOn p hD (Ioo b c) u G := by
  let inclSob := FunctionSpaces.ZeroTraceClass.toSobolev p hD
  have hE : HasEnergyOn p D b c u H :=
    hasEnergyOn_of_profile hD hDb (fun t => inclSob (w t))
      (inclSob.toContinuousLinearMap.comp_memLp' hw) hu hH hrep
  have heq := hweakU.1.gradient_ae_eq (HasEnergyOn.Internal.toLocalEnergy hE).open_carriers.2
  have hm : cylinderMeasure D b c = volume.restrict (spaceTimeCylinder D b c) :=
    Measure.prod_restrict D (Ioo b c)
  have he : H =ᵐ[cylinderMeasure D b c] G := hm.symm ▸ Filter.EventuallyEq.symm heq
  refine ⟨w, hw, ?_⟩
  filter_upwards [hrep, ae_spatial_sections he] with t ht ht'
  exact ⟨ht.1, Filter.EventuallyEq.trans ht.2 ht'⟩

set_option maxHeartbeats 600000 in
/-- Weak Bochner closure keeps the zero-lateral profile of the same coherent limit. -/
private theorem zero_lateral_of_penalty_limit {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (hbc : b < c)
    (uN : ℕ → Space n × ℝ → ℝ) (GN : ℕ → Space n × ℝ → HilbertVec n)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hside : ∀ j, HasZeroLateralProfileOn p hD (Ioo b c) (uN j) (GN j))
    (huN : ∀ j, AEStronglyMeasurable (uN j) (cylinderMeasure D b c))
    (hGN : ∀ j, AEStronglyMeasurable (GN j) (cylinderMeasure D b c))
    (hu : AEStronglyMeasurable u (cylinderMeasure D b c))
    {A : StructureOperator n} (hweakU : _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A (spaceTimeCylinder D b c) u G)
    (hcap : ∃ a : ℝ, ∀ j, ∀ᵐ z ∂cylinderMeasure D b c, ‖uN j z‖ ≤ a)
    (hbound : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ j, eLpNorm (GN j) p.q (cylinderMeasure D b c) ≤ C)
    (hlim : ∀ᵐ z ∂cylinderMeasure D b c, Tendsto (fun j => uN j z) atTop (𝓝 (u z))) :
    HasZeroLateralProfileOn p hD (Ioo b c) u G := by
  let μ := spatialMeasure D
  let κ : Measure ℝ := volume.restrict (Ioo b c)
  let m := μ.prod κ
  change (∀ j, AEStronglyMeasurable (uN j) m) at huN
  change (∀ j, AEStronglyMeasurable (GN j) m) at hGN
  change AEStronglyMeasurable u m at hu
  change (∃ a : ℝ, ∀ j, ∀ᵐ z ∂m, ‖uN j z‖ ≤ a) at hcap
  change (∃ C : ℝ≥0∞, C < ∞ ∧ ∀ j, eLpNorm (GN j) p.q m ≤ C) at hbound
  change (∀ᵐ z ∂m, Tendsto (fun j => uN j z) atTop (𝓝 (u z))) at hlim
  let X := ZeroTraceClass p hD
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure κ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure m := inferInstanceAs (IsFiniteMeasure (μ.prod κ))
  obtain ⟨a, ha⟩ := hcap
  obtain ⟨C, hC, hCj⟩ := hbound
  choose w hw hrep using hside
  let s (j : ℕ) : Lp X p.q κ := (hw j).toLp (w j)
  obtain ⟨V, J, hVsec, hJsec, _, hproj⟩ :=
    Internal.exists_zeroTrace_joint_projections p hD hDb (ν := κ)
  have hvalue (j : ℕ) : (V (s j) : Space n × ℝ → ℝ) =ᵐ[m] uN j := by
    apply FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections
      (Lp.aestronglyMeasurable _) (huN j)
    filter_upwards [hVsec (s j), (hw j).coeFn_toLp, hrep j] with t hv hs ht
    filter_upwards [hv, ht.1] with x hx hx'
    exact hx.trans ((congrArg (fun w : X => w.val.fst x) hs).trans hx')
  have hgrad (j : ℕ) : (J (s j) : Space n × ℝ → HilbertVec n) =ᵐ[m] GN j := by
    apply FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections
      (Lp.aestronglyMeasurable _) (hGN j)
    filter_upwards [hJsec (s j), (hw j).coeFn_toLp, hrep j] with t hg hs ht
    filter_upwards [hg, ht.2] with x hx hx'
    exact hx.trans ((congrArg (fun w : X => w.val.snd x) hs).trans hx')
  have hvb (j : ℕ) : ∀ᵐ z ∂m, ‖V (s j) z‖ ≤ a := by
    filter_upwards [hvalue j, ha j] with z hz hz'
    exact hz ▸ hz'
  have hvlim : ∀ᵐ z ∂m, Tendsto (fun j => V (s j) z) atTop (𝓝 (u z)) := by
    filter_upwards [ae_all_iff.mpr hvalue, hlim] with z hz hl
    exact hl.congr (fun j => (hz j).symm)
  have hul : MemLp u p.q m := MemLp.of_bound hu a (by
    filter_upwards [ae_all_iff.mpr hvb, hvlim] with z hb hl
    exact le_of_tendsto' hl.norm hb)
  have hvstrong : Tendsto (fun j => V (s j)) atTop (𝓝 (hul.toLp u)) := by
    apply Lp.tendsto_Lp_of_tendsto_eLpNorm u hul
    exact FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      p.q_ne_zero p.q_lt_top.ne (fun j => Lp.aestronglyMeasurable (V (s j))) hul
      (memLp_const a) (fun j => (hvb j).mono fun _ hz => hz.trans (le_abs_self a)) hvlim
  let B := eLpNorm (fun _ : Space n × ℝ => a) p.q m
  have hB : B ≠ ∞ := (memLp_const a).eLpNorm_ne_top
  have hsBound : ∀ j, ‖s j‖ ≤ (B + C).toReal := by
    intro j
    rw [Lp.norm_def]
    apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hB, hC.ne⟩)
    exact (hproj (s j)).trans (add_le_add
      (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ((hvb j).mono fun _ hz => hz.trans (le_abs_self a)))
      ((eLpNorm_congr_ae (hgrad j)).le.trans (hCj j)))
  obtain ⟨wLim, σ, hσ, hweak⟩ := penalty_time_weak_limit p hbc
    (FunctionSpaces.Evolution.zero_trace_bidual_surjective p hD) s _ hsBound
  have hwV : V wLim = hul.toLp u :=
    penalty_weak_projection_eq V s wLim (hul.toLp u) σ hσ hweak hvstrong
  have hwu : (V wLim : Space n × ℝ → ℝ) =ᵐ[m] u := by
    rw [hwV]
    exact hul.coeFn_toLp
  have hwrep : ∀ᵐ t ∂κ,
      ((wLim t).val.fst : Space n → ℝ) =ᵐ[μ] (fun x => u (x,t)) ∧
      ((wLim t).val.snd : Space n → HilbertVec n) =ᵐ[μ] (fun x => J wLim (x,t)) := by
    filter_upwards [ae_spatial_sections hwu, hVsec wLim, hJsec wLim] with t hu' hv' hj'
    exact ⟨(Filter.EventuallyEq.symm hv').trans hu', Filter.EventuallyEq.symm hj'⟩
  exact zero_lateral_of_joint_penalty_profile p hD hDb wLim (Lp.memLp wLim)
    hu (Lp.aestronglyMeasurable (J wLim)) hweakU hwrep

/-- The nonnegative contact deficit vanishes by the uniform reaction mass bound. -/
private theorem penalty_limit_contact {n : ℕ} {Q : Set (Space n × ℝ)} (hQ : IsOpen Q)
    [IsFiniteMeasure (volume.restrict Q)] (ψ u : Space n × ℝ → ℝ)
    (v : ℕ → Space n × ℝ → ℝ) (a C : ℝ) (ha : 0 ≤ a)
    (hψ : ∀ z, ψ z ∈ Icc 0 a) (hψcont : Continuous ψ)
    (hucont : ContinuousOn u Q) (hvcont : ∀ j, ContinuousOn (v j) Q)
    (hvb : ∀ j z, z ∈ Q → v j z ∈ Icc 0 a)
    (hub : ∀ z ∈ Q, u z ∈ Icc 0 a)
    (hlim : ∀ z ∈ Q, Tendsto (fun j => v j z) atTop (𝓝 (u z)))
    (hmass : ∀ j, (∫ z in Q, obstacleReaction (j+1) ψ (v j) z) ≤ C) :
    ∀ z ∈ Q, ψ z ≤ u z := by
  let r (j : ℕ) (z : Space n × ℝ) := max (ψ z - v j z) 0
  let rLim (z : Space n × ℝ) := max (ψ z - u z) 0
  have hrcont (j : ℕ) : ContinuousOn (r j) Q :=
    ContinuousOn.sup (hψcont.continuousOn.sub (hvcont j)) continuousOn_const
  have hrLimcont : ContinuousOn rLim Q :=
    ContinuousOn.sup (hψcont.continuousOn.sub hucont) continuousOn_const
  have hrbound (j : ℕ) : ∀ᵐ z ∂volume.restrict Q, ‖r j z‖ ≤ a := by
    filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le ((sub_le_self _ (hvb j z hz).1).trans (hψ z).2) ha
  have hrlim : ∀ᵐ z ∂volume.restrict Q, Tendsto (fun j => r j z) atTop (𝓝 (rLim z)) :=
    (ae_restrict_mem hQ.measurableSet).mono fun z hz =>
      (tendsto_const_nhds.sub (hlim z hz)).max tendsto_const_nhds
  have hrIntegralLimit := tendsto_integral_of_dominated_convergence (fun _ => a)
    (fun j => (hrcont j).aestronglyMeasurable hQ.measurableSet) (integrable_const _) hrbound hrlim
  have hrtest (j : ℕ) : ((j : ℝ) + 1) * (∫ z in Q, r j z) ≤ C := by
    rw [← integral_const_mul]
    simpa only [obstacleReaction, Nat.cast_add, Nat.cast_one, r] using hmass j
  have hsmall : Tendsto (fun j => ∫ z in Q, r j z) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => integral_nonneg fun _ => le_max_right _ _)
      (g := fun j : ℕ => C / ((j : ℝ) + 1))
    · intro j
      exact (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hrtest j)
    · exact tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hr0 : (∫ z in Q, rLim z) = 0 := tendsto_nhds_unique hrIntegralLimit hsmall
  have hrint : Integrable rLim (volume.restrict Q) := by
    apply (integrable_const a).mono' (hrLimcont.aestronglyMeasurable hQ.measurableSet)
    filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le ((sub_le_self _ (hub z hz).1).trans (hψ z).2) ha
  have hrzero : rLim =ᵐ[volume.restrict Q] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => le_max_right _ _) hrint).mp hr0
  intro z hz
  have he := Measure.eqOn_open_of_ae_eq hrzero hQ hrLimcont continuousOn_const hz
  exact sub_nonpos.mp ((le_max_left (ψ z - u z) 0).trans (le_of_eq he))

/-- A compact subset of strict noncontact has an open neighborhood on
which the actual reaction eventually vanishes. -/
private theorem penalty_eventually_free {n : ℕ} (p : Exponent) (A : StructureOperator n)
    {Q : Set (Space n × ℝ)} (hQ : IsOpen Q) (ψ u : Space n × ℝ → ℝ)
    (v : ℕ → Space n × ℝ → ℝ) (F : ℕ → Space n × ℝ → HilbertVec n)
    (hψcont : Continuous ψ) (hucont : ContinuousOn u Q)
    (hvuni : TendstoUniformlyOn v u atTop Q)
    (hsolv : ∀ j, _root_.PParabolic.Coefficient.IsWeakSolutionWith p A Q (v j) (F j) (obstacleReaction (j+1) ψ (v j))) :
    ∀ K ⊆ noncontact Q ψ u, IsCompact K → ∃ O : Set (Space n × ℝ),
      IsOpen O ∧ K ⊆ O ∧ O ⊆ noncontact Q ψ u ∧
        ∀ᶠ j in atTop, _root_.PParabolic.Coefficient.IsWeakSolutionWith p A O (v j) (F j) := by
  let V := noncontact Q ψ u
  have hVQ : V ⊆ Q := inter_subset_left
  intro K hKV hK
  obtain ⟨ε, hε, hgap⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ K, ε < u z - ψ z := by
    by_cases hne : K.Nonempty
    · obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne
        ((hucont.sub hψcont.continuousOn).mono (hKV.trans hVQ))
      have hzpos : 0 < u z - ψ z := sub_pos.mpr (hKV hz).2
      exact ⟨(u z - ψ z) / 2, by positivity, fun y hy =>
        (by linarith only [hzpos] : (u z - ψ z) / 2 < u z - ψ z).trans_le (hmin hy)⟩
    · exact ⟨1, zero_lt_one, fun z hz => (hne ⟨z, hz⟩).elim⟩
  let O := Q ∩ (fun z => u z - ψ z) ⁻¹' Ioi ε
  have hO : IsOpen O :=
    (hucont.sub hψcont.continuousOn).isOpen_inter_preimage hQ isOpen_Ioi
  have hOV : O ⊆ V := fun z hz => ⟨hz.1, sub_pos.mp (hε.trans hz.2)⟩
  refine ⟨O, hO, fun z hz => ⟨hVQ (hKV hz), hgap z hz⟩, hOV, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hvuni ε hε] with j hj
  have hw := (hsolv j).restrict hO (hOV.trans hVQ)
  refine ⟨⟨hO, hw.1.localBochnerSobolev, hw.1.coherent, hw.1.integrableTests, MemLp.zero⟩, fun φ => ?_⟩
  rw [hw.2 φ]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
  have hjz : |u z - v j z| < ε := by simpa only [Real.dist_eq] using hj z hz.1
  have hgapz : ε < u z - ψ z := hz.2
  have hzero : ψ z - v j z ≤ 0 := by linarith only [(abs_lt.mp hjz).2, hgapz]
  simp only [obstacleReaction, max_eq_right hzero, mul_zero, Pi.zero_apply, zero_mul]

/-- Closed uniform convergence, zero data, and the signed local noncontact
equation for the same smooth-obstacle limit in the smooth-obstacle construction. -/
theorem smoothPenaltyClosedLimit {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (ψ : (Space n × ℝ) → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hψ : ∀ z, ψ z ∈ Icc 0 a) (hcψ : HasCompactSupport ψ)
    (hsupp : tsupport ψ ⊆ spaceTimeCylinder (euclideanBall R) b c)
    (hψs : ContDiff ℝ (⊤ : ℕ∞) ψ) (uN : ℕ → (Space n × ℝ) → ℝ) :
    let D : Set (Space n) := euclideanBall R
    let Q := spaceTimeCylinder D b c
    let B := closure D ×ˢ Icc b c
    (∀ N : ℕ, 0 < N → ∃ (G : (Space n × ℝ) → HilbertVec n) (P : HPath D b c),
      _root_.PParabolic.Coefficient.IsWeakSolutionWith p A Q (uN N) G (obstacleReaction N ψ (uN N)) ∧
      HasZeroLateralProfileOn p (Analysis.isOpen_euclideanBall R) (Ioo b c) (uN N) G ∧
      HasInitialTrace P hbc.le 0 ∧
      (∀ᵐ t ∂volume.restrict (Icc b c), ∀ ht : t ∈ Icc b c, IsIdentifiedSlice (uN N) P ⟨t,ht⟩)) →
    (∀ N : ℕ, 0 < N → ContinuousOn (uN N) B) →
    (∀ N : ℕ, 0 < N → ∀ z ∈ Q, 0 ≤ uN N z ∧ uN N z ≤ uN (N+1) z ∧ uN N z ≤ a) →
    (∃ C : ℝ, ∀ N : ℕ, 0 < N → ∃ G : (Space n × ℝ) → HilbertVec n,
      _root_.PParabolic.Coefficient.IsWeakSolutionWith p A Q (uN N) G (obstacleReaction N ψ (uN N)) ∧
      (∫ z in Q, obstacleReaction N ψ (uN N) z) ≤ C ∧ (∫ z in Q, ‖G z‖ ^ p.val) ≤ C) →
    ∃ u : (Space n × ℝ) → ℝ,
      TendstoUniformlyOn uN u atTop B ∧ ContinuousOn u B ∧
      (∀ z ∈ B, u z ∈ Icc 0 a ∧ ψ z ≤ u z) ∧
      (∀ z ∈ parabolicBoundary D b c, u z = 0) ∧
      (∃ G : (Space n × ℝ) → HilbertVec n, _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A Q u G ∧
        HasZeroLateralProfileOn p (Analysis.isOpen_euclideanBall R) (Ioo b c) u G ∧
        _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (noncontact Q ψ u) u G) := by
  classical
  intro D Q B hdata hcont horder hmasses
  have hD : IsOpen D := Analysis.isOpen_euclideanBall R
  have hDb : Bornology.IsBounded D := Analysis.isBounded_euclideanBall R
  have hQ : IsOpen Q := hD.prod isOpen_Ioo
  have hB : IsCompact B := hDb.isCompact_closure.prod isCompact_Icc
  have hcl : closure Q = B := by
    rw [show Q = D ×ˢ Ioo b c from rfl, closure_prod_eq, closure_Ioo hbc.ne]
  have hQB : Q ⊆ B := hcl ▸ subset_closure
  have hm : cylinderMeasure D b c = volume.restrict Q := Measure.prod_restrict D (Ioo b c)
  let : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hQB).trans_lt hB.measure_lt_top).ne
  have hcap (N : ℕ) (hN : 0 < N) (z : Space n × ℝ) (hz : z ∈ Q) :
      uN N z ∈ Icc 0 a := ⟨(horder N hN z hz).1, (horder N hN z hz).2.2⟩
  let v (j : ℕ) := uN (j + 1)
  have hvcont (j : ℕ) : ContinuousOn (v j) B := hcont _ (Nat.succ_pos j)
  have hcloseLe {f g : Space n × ℝ → ℝ} (hf : ContinuousOn f B) (hg : ContinuousOn g B)
      (hle : ∀ z ∈ Q, f z ≤ g z) : ∀ z ∈ B, f z ≤ g z := by
    intro z hz
    exact le_on_closure hle (hcl.symm ▸ hf) (hcl.symm ▸ hg) (hcl.symm ▸ hz)
  have hvb (j : ℕ) (z : Space n × ℝ) (hz : z ∈ B) : v j z ∈ Icc 0 a :=
    ⟨hcloseLe continuousOn_const (hvcont j) (fun y hy => (hcap _ (Nat.succ_pos j) y hy).1) z hz,
      hcloseLe (hvcont j) continuousOn_const (fun y hy => (hcap _ (Nat.succ_pos j) y hy).2) z hz⟩
  have hvmono (z : Space n × ℝ) (hz : z ∈ B) : Monotone (fun j => v j z) :=
    monotone_nat_of_le_succ fun j =>
      hcloseLe (hvcont j) (hvcont (j + 1)) (fun y hy => (horder _ (Nat.succ_pos j) y hy).2.1) z hz
  let u (z : Space n × ℝ) := ⨆ j, v j z
  have hlim (z : Space n × ℝ) (hz : z ∈ B) : Tendsto (fun j => v j z) atTop (𝓝 (u z)) :=
    tendsto_atTop_ciSup (hvmono z hz) ⟨a, by rintro _ ⟨j, rfl⟩; exact (hvb j z hz).2⟩
  have hub (z : Space n × ℝ) (hz : z ∈ B) : u z ∈ Icc 0 a :=
    ⟨ge_of_tendsto' (hlim z hz) (fun j => (hvb j z hz).1),
      le_of_tendsto' (hlim z hz) (fun j => (hvb j z hz).2)⟩
  have hmod := smoothPenaltyUniformModulus hn p hp ν Λ ν₁ A R hR b c hbc
    ψ a ha hψ hcψ hsupp hψs uN hdata hcont hcap
  have hucont : ContinuousOn u B := by
    rw [Metric.continuousOn_iff]
    intro z hz ε hε
    obtain ⟨δ, hδ, hδ'⟩ := hmod (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun y hy hdist => ?_⟩
    have hle : dist (u y) (u z) ≤ ε / 2 :=
      le_of_tendsto' ((hlim y hy).dist (hlim z hz)) (fun j => by
        rw [Real.dist_eq]
        exact (hδ' (j+1) (Nat.succ_pos j) y hy z hz hdist).le)
    exact hle.trans_lt (by linarith only [hε])
  have hvuni : TendstoUniformlyOn v u atTop B :=
    Monotone.tendstoUniformlyOn_of_forall_tendsto hB hvcont hvmono hucont hlim
  have huni : TendstoUniformlyOn uN u atTop B := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨j, hj⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hvuni ε hε)
    exact eventually_atTop.mpr ⟨j+1, fun N hN z hz => by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ N from (Nat.le_add_left 1 j).trans hN)
      exact hj i (by omega) z hz⟩
  choose GN PN hsol hside hinit htrace using hdata
  let F (j : ℕ) := GN (j + 1) (Nat.succ_pos j)
  have hsolv (j : ℕ) : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A Q (v j) (F j) (obstacleReaction (j+1) ψ (v j)) :=
    hsol _ (Nat.succ_pos j)
  have hsidev (j : ℕ) : HasZeroLateralProfileOn p hD (Ioo b c) (v j) (F j) :=
    hside _ (Nat.succ_pos j)
  let Dref : ReferenceDomain n := ReferenceDomain.ofBall R hR
  let ref : ReferenceCylinder n := ⟨Dref, b, c, hbc⟩
  let ψref : ObstacleDatum ref.domain ref.bottom := ⟨ψ, fun z => (hψ z).1,
    ⟨a, by rintro _ ⟨z, rfl⟩; exact (hψ z).2⟩, hcψ,
    hsupp.trans (fun _ hz => ⟨hz.1, hz.2.1⟩)⟩
  have hvzero (j : ℕ) : Internal.HasClosedZeroValues Dref b c (v j) := by
    let k : Internal.PositiveIndex := ⟨j+1, Nat.succ_pos j⟩
    have hP : ∀ᵐ t ∂timeMeasure b c, IsIdentifiedSlice (v j) (PN (j+1) (Nat.succ_pos j)) (Time.toClosed t) := by
      have ht := htrace (j+1) (Nat.succ_pos j)
      rw [← restrict_Ioo_eq_restrict_Icc] at ht
      have ht' : ∀ᵐ t ∂timeMeasure b c, ∀ htI : t.val ∈ Icc b c,
          IsIdentifiedSlice (v j) (PN (j+1) (Nat.succ_pos j)) ⟨t.val, htI⟩ :=
        ae_timeMeasure_iff.mpr ht
      exact ht'.mono fun t htI => htI (Ioo_subset_Icc_self t.property)
    exact finite_penalty_closed_values hn p hp ν Λ ν₁ A ref a ha ψref hψs.continuous
      (fun z => (hψ z).2) hsupp k (v j) (F j)
      ⟨hsolv j, hsidev j, PN _ (Nat.succ_pos j), hinit _ (Nat.succ_pos j), hP⟩
      (fun z hz => (hcap _ (Nat.succ_pos j) z hz).1) (hvcont j)
  have hboundary (z : Space n × ℝ) (hz : z ∈ parabolicBoundary D b c) : u z = 0 := by
    rcases hz with hz | hz
    · have hzt : z.2 = b := hz.2
      have hzB : z ∈ B := ⟨hz.1, by rw [hzt]; exact left_mem_Icc.mpr hbc.le⟩
      refine tendsto_nhds_unique (hlim z hzB) (tendsto_const_nhds.congr fun j => Eq.symm ?_)
      change v j (z.1, z.2) = 0
      rw [hzt]
      exact (hvzero j).2.1 z.1 hz.1
    · exact tendsto_nhds_unique (hlim z ⟨frontier_subset_closure hz.1, hz.2⟩)
        (tendsto_const_nhds.congr fun j => ((hvzero j).2.2 z.1 hz.1 z.2 hz.2).symm)
  obtain ⟨C, hC⟩ := hmasses
  have hmass (j : ℕ) : (∫ z in Q, obstacleReaction (j+1) ψ (v j) z) ≤ C :=
    let ⟨_, _, hreaction, _⟩ := hC (j+1) (Nat.succ_pos j)
    hreaction
  have hcontact : ∀ z ∈ B, ψ z ≤ u z :=
    hcloseLe hψs.continuous.continuousOn hucont
      (penalty_limit_contact hQ ψ u v a C ha hψ hψs.continuous (hucont.mono hQB)
        (fun j => (hvcont j).mono hQB) (fun j z hz => hvb j z (hQB hz))
        (fun z hz => hub z (hQB hz)) (fun z hz => hlim z (hQB hz)) hmass)
  let V := noncontact Q ψ u
  have hV : IsOpen V := by
    have hopen : IsOpen (Q ∩ (fun z => u z - ψ z) ⁻¹' Ioi 0) :=
      ((hucont.mono hQB).sub hψs.continuous.continuousOn).isOpen_inter_preimage hQ isOpen_Ioi
    convert hopen using 1
    ext z
    simp only [V, noncontact, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioi, sub_pos]
  have hVQ : V ⊆ Q := inter_subset_left
  have hvSup (j : ℕ) : _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A Q (v j) (F j) :=
    penalty_is_weak_supersolution p A (hsolv j)
  have hvCap (j : ℕ) : ∀ᵐ z ∂volume.restrict Q, v j z ∈ Icc 0 a :=
    (ae_restrict_mem hQ.measurableSet).mono fun z hz => hvb j z (hQB hz)
  obtain ⟨G, hsuper, _, _, hsolution⟩ :=
    finiteSignedFluxLimit hn p hp ν Λ ν₁ A Q hQ a ha v F u hvSup hvCap
      (hvuni.mono hQB).tendstoLocallyUniformlyOn V hV hVQ
      (penalty_eventually_free p A hQ ψ u v F hψs.continuous (hucont.mono hQB)
        (hvuni.mono hQB) hsolv)
  have hGlp (j : ℕ) : MemLp (F j) p.q (volume.restrict Q) :=
    hm ▸ Internal.slab_gradient_memLp p (ν := ν) (Λ := Λ) Dref (hsolv j) (hsidev j)
  have henergy (j : ℕ) : (∫ z in Q, ‖F j z‖ ^ p.val) ≤ C := by
    obtain ⟨H, hw, _, hE⟩ := hC (j+1) (Nat.succ_pos j)
    have heq := (hsolv j).1.gradient_ae_eq hw.1.coherent
    have hintegral : (∫ z in Q, ‖F j z‖ ^ p.val) = ∫ z in Q, ‖H z‖ ^ p.val :=
      integral_congr_ae (heq.fun_comp fun g => ‖g‖ ^ p.val)
    exact hintegral.trans_le hE
  have hFbound (j : ℕ) : eLpNorm (F j) p.q (volume.restrict Q) ≤ ENNReal.ofReal (C ^ p.val⁻¹) := by
    rw [(hGlp j).eLpNorm_eq_integral_rpow_norm p.q_ne_zero p.q_lt_top.ne, p.q_toReal]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) (henergy j) (inv_nonneg.mpr p.pos.le))
  have hzeroLateral := zero_lateral_of_penalty_limit p hD hDb hbc v F u G hsidev
    (fun j => hm.symm ▸ (hsolv j).1.localBochnerSobolev.1)
    (fun j => hm.symm ▸ (hGlp j).aestronglyMeasurable) (hm.symm ▸ hsuper.1.localBochnerSobolev.1) hsuper
    ⟨a, fun j => hm.symm ▸ (hvCap j).mono fun _ hz => by
      rw [Real.norm_of_nonneg hz.1]
      exact hz.2⟩
    ⟨_, ENNReal.ofReal_lt_top, fun j => hm.symm ▸ hFbound j⟩
    (hm.symm ▸ (ae_restrict_mem hQ.measurableSet).mono fun z hz => hlim z (hQB hz))
  exact ⟨u, huni, hucont, fun z hz => ⟨hub z hz, hcontact z hz⟩, hboundary, G, hsuper,
    hzeroLateral, hsolution⟩

/-- The smooth energy obstacle solution on a finite ball is the closed uniform
limit of its zero-data penalties and the least weak majorant in the slab class. -/
theorem smoothWeakObstacle {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (ψ : (Space n × ℝ) → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hψ : ∀ z, ψ z ∈ Icc 0 a) (hcψ : HasCompactSupport ψ)
    (hsupp : tsupport ψ ⊆ spaceTimeCylinder (euclideanBall R) b c)
    (hψs : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    let D : Set (Space n) := euclideanBall R
    let Q := spaceTimeCylinder D b c
    let B := closure D ×ˢ Icc b c
    ∃ (uN : ℕ → (Space n × ℝ) → ℝ) (u : (Space n × ℝ) → ℝ),
      (∀ N : ℕ, 0 < N → ∃ (G : (Space n × ℝ) → HilbertVec n) (P : HPath D b c),
        _root_.PParabolic.Coefficient.IsWeakSolutionWith p A Q (uN N) G (obstacleReaction N ψ (uN N)) ∧
        HasZeroLateralProfileOn p (Analysis.isOpen_euclideanBall R) (Ioo b c) (uN N) G ∧
        HasInitialTrace P hbc.le 0 ∧
        (∀ᵐ t ∂volume.restrict (Icc b c), ∀ ht : t ∈ Icc b c, IsIdentifiedSlice (uN N) P ⟨t,ht⟩)) ∧
      (∀ N : ℕ, 0 < N → ContinuousOn (uN N) B ∧
        ∀ z ∈ B, 0 ≤ uN N z ∧ uN N z ≤ uN (N+1) z ∧ uN N z ≤ a) ∧
      TendstoUniformlyOn uN u atTop B ∧ ContinuousOn u B ∧
      (∀ z ∈ B, u z ∈ Icc 0 a ∧ ψ z ≤ u z) ∧
      (∀ z ∈ parabolicBoundary D b c, u z = 0) ∧
      (∃ G : (Space n × ℝ) → HilbertVec n, _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A Q u G ∧
        HasZeroLateralProfileOn p (Analysis.isOpen_euclideanBall R) (Ioo b c) u G ∧
        _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (noncontact Q ψ u) u G) ∧
      (∀ v : (Space n × ℝ) → ℝ, Coefficient.IsWeakSupersolution p A Q v →
        slabSobolev p (Analysis.isOpen_euclideanBall R) b c v →
        (∀ᵐ z ∂volume.restrict Q, 0 ≤ v z ∧ ψ z ≤ v z) →
        ∀ᵐ z ∂volume.restrict Q, u z ≤ v z) := by
  classical
  intro D Q B
  let Dref : ReferenceDomain n := ReferenceDomain.ofBall R hR
  let ref : ReferenceCylinder n := ⟨Dref, b, c, hbc⟩
  let Ω := continuation Dref b
  have hQΩ : Q ⊆ Ω := fun _ hz => ⟨hz.1, hz.2.1⟩
  have hQ : IsOpen Q := (Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hQB : Q ⊆ B := Set.prod_mono subset_closure Ioo_subset_Icc_self
  have hcl : closure Q = B := by
    rw [show Q = D ×ˢ Ioo b c from rfl, closure_prod_eq, closure_Ioo hbc.ne]
  let ψref : ObstacleDatum ref.domain ref.bottom := ⟨ψ, fun z => (hψ z).1,
    ⟨a, by rintro _ ⟨z, rfl⟩; exact (hψ z).2⟩, hcψ, hsupp.trans hQΩ⟩
  have hψa : ∀ z, ψref.function z ≤ a := fun z => (hψ z).2
  have hrays (k : Internal.PositiveIndex) := Internal.penaltyContinuation hn p hp ν Λ ν₁ A ref a ha
    ψref hψs.continuous hψa hsupp k
  choose w F hray _ hsource _ using hrays
  have hclosed (k : Internal.PositiveIndex) := Internal.penaltyClosedHorizonContinuity
    hn p hp ν Λ ν₁ A ref a ha ψref hψs.continuous hψa hsupp k (w k) (F k) (hray k) c hbc
  choose v heq hv hcap hslice using hclosed
  have hae (k : Internal.PositiveIndex) : v k =ᵐ[volume.restrict Q] w k := heq k
  have hsv (k : Internal.PositiveIndex) : Internal.HasZeroSlabSolution p A Dref hbc (v k) (F k)
      (Internal.penaltySource k ψ (v k)) := by
    apply Internal.penalty_slab_congr (ν := ν) (Λ := Λ) (hray k c hbc) (hae k).symm .rfl
    filter_upwards [hae k] with z hz
    simp only [Internal.penaltySource, hz]
    rfl
  have hclip (k : Internal.PositiveIndex) : Internal.HasZeroSlabSolution p A Dref hbc (v k) (F k)
      (Internal.clippedSource k ψ (v k)) := by
    apply Internal.penalty_slab_congr (ν := ν) (Λ := Λ) (hsv k) .rfl .rfl
    filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
    simp only [Internal.penaltySource, Internal.clippedSource, max_eq_left (hcap k z (hQB hz)).1]
  let next (k : Internal.PositiveIndex) : Internal.PositiveIndex := ⟨k.val + 1, Nat.succ_pos k.val⟩
  have hstep (k : Internal.PositiveIndex) : ∀ z ∈ B, v k z ≤ v (next k) z := by
    have hle : (fun z => max (v k z) (v (next k) z)) =ᵐ[volume.restrict Q] v (next k) :=
      (Internal.penaltyOrder hn p hp ν Λ ν₁ A ref a ha ψref hψs.continuous hψa hsupp k c hbc
        (v k) (v (next k)) (F k) (F (next k)) (hclip k) (hclip (next k))).mono
        fun _ hz => max_eq_right hz.2.1
    have hck : ContinuousOn (v k) B := (hv k).1
    have hcn : ContinuousOn (v (next k)) B := (hv (next k)).1
    have horder := Measure.eqOn_open_of_ae_eq hle hQ ((hck.mono hQB).sup (hcn.mono hQB))
      (hcn.mono hQB)
    have hleQ (z : Space n × ℝ) (hz : z ∈ Q) : v k z ≤ v (next k) z :=
      max_eq_right_iff.mp (horder hz)
    exact hcl ▸ le_on_closure hleQ (hcl.symm ▸ hck) (hcl.symm ▸ hcn)
  let uN (N : ℕ) : Space n × ℝ → ℝ := if hN : 0 < N then v ⟨N, hN⟩ else 0
  have hdata (N : ℕ) (hN : 0 < N) : ∃ (G : (Space n × ℝ) → HilbertVec n) (P : HPath D b c),
      _root_.PParabolic.Coefficient.IsWeakSolutionWith p A Q (uN N) G (obstacleReaction N ψ (uN N)) ∧
      HasZeroLateralProfileOn p (Analysis.isOpen_euclideanBall R) (Ioo b c) (uN N) G ∧
      HasInitialTrace P hbc.le 0 ∧
      (∀ᵐ t ∂volume.restrict (Icc b c), ∀ ht : t ∈ Icc b c, IsIdentifiedSlice (uN N) P ⟨t,ht⟩) := by
    let k : Internal.PositiveIndex := ⟨N, hN⟩
    rw [show uN N = v k from dif_pos hN]
    obtain ⟨P, hP₀, hP⟩ := (hray k c hbc).2.2
    exact ⟨F k, P, (hsv k).1, (hsv k).2.1, hP₀,
      Eventually.of_forall fun t ht => hslice k P hP ⟨t, ht⟩⟩
  have hbounds (N : ℕ) (hN : 0 < N) : ContinuousOn (uN N) B ∧
      ∀ z ∈ B, 0 ≤ uN N z ∧ uN N z ≤ uN (N+1) z ∧ uN N z ≤ a := by
    simp only [uN, dif_pos hN, dif_pos (Nat.succ_pos N)]
    exact ⟨(hv ⟨N, hN⟩).1, fun z hz =>
      ⟨(hcap ⟨N, hN⟩ z hz).1, hstep ⟨N, hN⟩ z hz, (hcap ⟨N, hN⟩ z hz).2⟩⟩
  -- One cutoff bounds the reaction and gradient energy at every positive index.
  obtain ⟨η, hη01, hηone⟩ :=
    Analysis.Internal.PotentialTheory.exists_smoothTest_cutoff hQ hcψ.isCompact hsupp
  have hηψ : tsupport ψ ⊆ interior {z | η.val z = 1} :=
    subset_interior_iff_mem_nhdsSet.mpr hηone
  obtain ⟨C, hC⟩ := Internal.penaltyUniformMassEnergy hn p hp ν Λ ν₁ A ref (a+1)
    (lt_add_of_le_of_pos ha zero_lt_one) η.val η.property.1 η.property.2.1 η.property.2.2 hη01
  have hmasses : ∃ C : ℝ, ∀ N : ℕ, 0 < N → ∃ G : (Space n × ℝ) → HilbertVec n,
      _root_.PParabolic.Coefficient.IsWeakSolutionWith p A Q (uN N) G (obstacleReaction N ψ (uN N)) ∧
      (∫ z in Q, obstacleReaction N ψ (uN N) z) ≤ C ∧ (∫ z in Q, ‖G z‖ ^ p.val) ≤ C := by
    refine ⟨C, fun N hN => ?_⟩
    let k : Internal.PositiveIndex := ⟨N, hN⟩
    rw [show uN N = v k from dif_pos hN]
    obtain ⟨hfi, hfC, hGi, hGC, _⟩ := hC ψref hψs.continuous
      (fun z => (hψa z).trans (le_add_of_nonneg_right zero_le_one)) hηψ k (w k) (F k) (hray k)
    refine ⟨F k, (hsv k).1, ?_, ?_⟩
    · have hfeq : (∫ z in Q, obstacleReaction N ψ (v k) z) =
          ∫ z in Q, Internal.penaltySource k ψref.function (w k) z := by
        apply integral_congr_ae
        exact (hae k).mono fun z hz =>
          congrArg (fun s : ℝ => (N : ℝ) * max (ψ z - s) 0) hz
      rw [hfeq]
      exact (setIntegral_mono_set hfi ((hsource k).mono fun _ hz => hz.1)
        (Eventually.of_forall hQΩ)).trans hfC
    · exact (setIntegral_mono_set hGi
        (Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg (F k z)) _)
        (Eventually.of_forall hQΩ)).trans hGC
  obtain ⟨u, huni, hcont, hcontact, hboundary, hweak⟩ :=
    smoothPenaltyClosedLimit hn p hp ν Λ ν₁ A R hR b c hbc ψ a ha hψ hcψ hsupp hψs uN
      hdata (fun N hN => (hbounds N hN).1)
      (fun N hN z hz => (hbounds N hN).2 z (hQB hz)) hmasses
  refine ⟨uN, u, hdata, hbounds, huni, hcont, hcontact, hboundary, hweak, ?_⟩
  intro vMajor hMajor hSlab hψMajor
  have hcomp (j : ℕ) : ∀ᵐ z ∂volume.restrict Q, uN (j+1) z ≤ vMajor z := by
    obtain ⟨G, P, hsol, hside, hinit, hP⟩ := hdata (j+1) (Nat.succ_pos j)
    exact smoothPenaltyBelowWeakMajorant hn p hp ν Λ ν₁ A R hR b c hbc ψ a ha hψ hcψ hsupp
      hψs (j+1) (Nat.succ_pos j) (uN (j+1)) vMajor G P hsol hside hinit hP hMajor hSlab hψMajor
  filter_upwards [ae_restrict_mem hQ.measurableSet, ae_all_iff.mpr hcomp] with z hz hlez
  have hlim := huni.tendsto_at (hQB hz)
  exact le_of_tendsto' (hlim.comp (tendsto_add_atTop_nat 1)) hlez

open Analysis.Internal.SpatialLpMollification (sequenceRadius tendsto_sequenceRadius)
open Equation.Internal.LocalEnergy.Weak.Density
  (jointSmooth jointSmooth_support_eventually jointSmooth_nonneg contDiff_jointSmooth
    spaceTimeCoordinate spaceTimeCoordinate_symmPullback_memLp)

/-- A tail of the normalized joint mollifiers has one compact carrier. -/
private theorem continuous_obstacle_mollifiers {n : ℕ} (p : Exponent)
    {Q : Set (Space n × ℝ)} (hQ : IsOpen Q) {ψ : Space n × ℝ → ℝ} {a : ℝ}
    (hψ : ∀ z, ψ z ∈ Icc 0 a) (hcψ : HasCompactSupport ψ) (hsupp : tsupport ψ ⊆ Q)
    (hψc : Continuous ψ) :
    ∃ (K : Set (Space n × ℝ)) (ψj : ℕ → (Space n × ℝ) → ℝ),
      IsCompact K ∧ K ⊆ Q ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψj j) ∧ tsupport (ψj j) ⊆ K ∧
        ∀ z, ψj j z ∈ Icc 0 a) ∧ TendstoUniformly ψj ψ atTop ∧
      (∀ O, IsOpen O → tsupport ψ ⊆ O → ∀ᶠ j in atTop, tsupport (ψj j) ⊆ O) := by
  obtain ⟨K, hK, hψK, hKQ⟩ := exists_compact_between hcψ.isCompact hQ hsupp
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (jointSmooth_support_eventually hcψ (interior K) isOpen_interior hψK).2
  let r := fun j : ℕ => sequenceRadius (j + N)
  let ψj := fun j => jointSmooth (r j) ψ
  have hψjK (j : ℕ) : tsupport (ψj j) ⊆ K :=
    (hN (j + N) (Nat.le_add_left N j)).trans interior_subset
  have hLp : MemLp ψ p.q volume := hψc.memLp_of_hasCompactSupport hcψ
  have hcon := Equation.Internal.tendstoUniformlyOn_jointSmooth_of_continuousOn
    isOpen_univ hK (subset_univ K) hLp hψc.continuousOn
    (tendsto_sequenceRadius.comp (tendsto_add_atTop_nat N))
  refine ⟨K, ψj, hK, hKQ, fun j => ⟨contDiff_jointSmooth p hLp (r j), hψjK j, ?_⟩, ?_, ?_⟩
  · intro z
    have hz := jointSmooth_nonneg (r j) (fun y => (hψ y).1) z
    have hbound := Analysis.Internal.spatial_mollification_preserves_ae_abs_bound p
      (spaceTimeCoordinate_symmPullback_memLp hLp)
      (Eventually.of_forall fun y =>
        (abs_of_nonneg (hψ (spaceTimeCoordinate.symm y)).1).trans_le
          (hψ (spaceTimeCoordinate.symm y)).2) (r j) (spaceTimeCoordinate z)
    exact ⟨hz, (le_abs_self _).trans hbound⟩
  · rw [Metric.tendstoUniformlyOn_iff] at hcon
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hcon ε hε] with j hj z
    by_cases hz : z ∈ K
    · exact hj z hz
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hψjK j h)),
        image_eq_zero_of_notMem_tsupport (fun h => hz (interior_subset (hψK h))), dist_self]
      exact hε
  · intro O hO hψO
    exact (tendsto_add_atTop_nat N).eventually
      (jointSmooth_support_eventually hcψ O hO hψO).2

/-- A constant shift stays in the finite-slab comparison class of
the smooth-obstacle construction. -/
private theorem continuous_obstacle_slab_add_const {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b c : ℝ}
    {v : Space n × ℝ → ℝ} (hv : slabSobolev p hD b c v) (d : ℝ) :
    slabSobolev p hD b c (fun z => v z + d) := by
  have hμ : cylinderMeasure D b c = volume.restrict (spaceTimeCylinder D b c) :=
    Measure.prod_restrict D (Ioo b c)
  obtain ⟨G, hG⟩ := (Equation.Internal.SobolevFoundations.local_profile_iff_energy
    p hD hDb b c v (hμ.symm ▸ hv.1)).mp hv.2
  have hE : HasEnergyOn p D b c (fun z => v z + d) G := by
    simpa only [Pi.zero_apply, add_zero] using HasEnergyOn.Internal.add_raw hD hDb hG
      (Equation.Internal.Comparison.constant_energy p hDb b c d)
  have hm := hE.1.aestronglyMeasurable
  exact ⟨hμ ▸ hm, (Equation.Internal.SobolevFoundations.local_profile_iff_energy
    p hD hDb b c (fun z => v z + d) hm).mpr ⟨G, hE⟩⟩

/-- In dimension at least two and the Wiener exponent range, approximate a continuous nonnegative
bounded obstacle supported compactly inside the ball cylinder by smooth obstacles supported in
one compact subset. The approximating structural solutions satisfy their signed noncontact
equations and converge uniformly on the closed cylinder to a continuous majorant with zero
parabolic data. -/
private theorem continuous_obstacle_uniform_limit_with_equations {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (ψ : (Space n × ℝ) → ℝ) (a : ℝ) (ha : 0 ≤ a) (hψ : ∀ z, ψ z ∈ Icc 0 a)
    (hcψ : HasCompactSupport ψ) (hsupp : tsupport ψ ⊆ spaceTimeCylinder (euclideanBall R) b c)
    (hψc : Continuous ψ) :
    let D : Set (Space n) := euclideanBall R
    let Q := spaceTimeCylinder D b c
    let B := closure D ×ˢ Icc b c
    ∃ (K : Set (Space n × ℝ)) (ψj uj : ℕ → (Space n × ℝ) → ℝ) (u : (Space n × ℝ) → ℝ),
      IsCompact K ∧ K ⊆ Q ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψj j) ∧
        tsupport (ψj j) ⊆ K ∧ (∀ z, ψj j z ∈ Icc 0 a) ∧
        ContinuousOn (uj j) B ∧ (∀ z ∈ B, uj j z ∈ Icc 0 a ∧ ψj j z ≤ uj j z) ∧
        (∀ z ∈ parabolicBoundary D b c, uj j z = 0) ∧
        (∃ G : (Space n × ℝ) → HilbertVec n,
          _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A Q (uj j) G ∧
          HasZeroLateralProfileOn p (Analysis.isOpen_euclideanBall R) (Ioo b c) (uj j) G ∧
          _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (noncontact Q (ψj j) (uj j)) (uj j) G) ∧
        (∀ v : (Space n × ℝ) → ℝ,
          Coefficient.IsWeakSupersolution p A Q v →
          slabSobolev p (Analysis.isOpen_euclideanBall R) b c v →
          (∀ᵐ z ∂volume.restrict Q, 0 ≤ v z ∧ ψj j z ≤ v z) →
          ∀ᵐ z ∂volume.restrict Q, uj j z ≤ v z)) ∧
      TendstoUniformly ψj ψ atTop ∧
      (∀ j k, ∀ z ∈ B, |uj j z - uj k z| ≤ sSup (Set.range fun y => |ψj j y - ψj k y|)) ∧
      TendstoUniformlyOn uj u atTop B ∧ ContinuousOn u B ∧
      (∀ z ∈ B, u z ∈ Icc 0 a ∧ ψ z ≤ u z) ∧
      (∀ z ∈ parabolicBoundary D b c, u z = 0) ∧
      (∀ O, IsOpen O → tsupport ψ ⊆ O → ∀ᶠ j in atTop, tsupport (ψj j) ⊆ O) := by
  classical
  intro D Q B
  have hD : IsOpen D := Analysis.isOpen_euclideanBall R
  have hDb : Bornology.IsBounded D := Analysis.isBounded_euclideanBall R
  have hQ : IsOpen Q := hD.prod isOpen_Ioo
  have hQB : Q ⊆ B := Set.prod_mono subset_closure Ioo_subset_Icc_self
  have hcl : closure Q = B := by
    rw [show Q = D ×ˢ Ioo b c from rfl, closure_prod_eq, closure_Ioo hbc.ne]
  obtain ⟨K, ψj, hK, hKQ, hψj, hψuni, hsuppTail⟩ :=
    continuous_obstacle_mollifiers p hQ hψ hcψ hsupp hψc
  have hw (j : ℕ) := smoothWeakObstacle hn p hp ν Λ ν₁ A R hR b c hbc
    (ψj j) a ha (hψj j).2.2 (hK.of_isClosed_subset (isClosed_tsupport _) (hψj j).2.1)
    ((hψj j).2.1.trans hKQ) (hψj j).1
  choose _ uj _ _ _ hcont hcap hboundary hweak hleast using hw
  have hprofile (k : ℕ) (d : ℝ) : slabSobolev p hD b c (fun z => uj k z + d) := by
    obtain ⟨G, hG, hside, _⟩ := hweak k
    exact continuous_obstacle_slab_add_const p hD hDb
      (obstacle_slab_sobolev_of_zero_lateral p hD hG.1.localBochnerSobolev.1 hside) d
  let gap (j k : ℕ) := Set.range fun y => |ψj j y - ψj k y|
  have hgap (j k : ℕ) : BddAbove (gap j k) := by
    refine ⟨a, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hj := (hψj j).2.2 y
    have hk := (hψj k).2.2 y
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_sub hj.2 hk.1).trans_eq (sub_zero a),
        (sub_le_sub hk.2 hj.1).trans_eq (sub_zero a)⟩
  have hgapBound (j k : ℕ) (y : Space n × ℝ) : |ψj j y - ψj k y| ≤ sSup (gap j k) :=
    le_csSup (hgap j k) ⟨y, rfl⟩
  have horder (j k : ℕ) : ∀ z ∈ B, uj j z ≤ uj k z + sSup (gap j k) := by
    let d := sSup (gap j k)
    have hd : 0 ≤ d := (abs_nonneg _).trans (hgapBound j k 0)
    obtain ⟨G, hG, _, _⟩ := hweak k
    have hshift := (constantShift p A Q hQ (uj k) (fun _ => 0) d).1.mp ⟨G, hG⟩
    have hae : ∀ᵐ z ∂volume.restrict Q, uj j z ≤ uj k z + d := by
      apply hleast j (fun z => uj k z + d) hshift (hprofile k d)
      filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
      have hk := hcap k z (hQB hz)
      have hside : ψj j z ≤ d + ψj k z :=
        sub_le_iff_le_add.mp ((le_abs_self _).trans (hgapBound j k z))
      exact ⟨add_nonneg hk.1.1 hd, by
        simpa only [add_comm d (uj k z)] using hside.trans (add_le_add_right hk.2 d)⟩
    have hcshift : ContinuousOn (fun z => uj k z + d) B := (hcont k).add continuousOn_const
    have heq := Measure.eqOn_open_of_ae_eq (hae.mono fun _ h => max_eq_right h) hQ
      (((hcont j).mono hQB).sup (hcshift.mono hQB)) (hcshift.mono hQB)
    have hle (z : Space n × ℝ) (hz : z ∈ Q) : uj j z ≤ uj k z + d :=
      max_eq_right_iff.mp (heq hz)
    exact hcl ▸ le_on_closure hle (hcl.symm ▸ hcont j) (hcl.symm ▸ hcshift)
  have hest (j k : ℕ) (z : Space n × ℝ) (hz : z ∈ B) :
      |uj j z - uj k z| ≤ sSup (gap j k) := by
    have hsym : gap k j = gap j k := by simp only [gap, abs_sub_comm (ψj k _) (ψj j _)]
    rw [abs_sub_le_iff]
    constructor
    · exact sub_le_iff_le_add.mpr (by simpa only [add_comm (uj k z)] using horder j k z hz)
    · exact sub_le_iff_le_add.mpr (by
        simpa only [hsym, add_comm (uj j z)] using horder k j z hz)
  have hcauchy : UniformCauchySeqOn uj atTop B := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendstoUniformly_iff.mp hψuni (ε / 4) (by positivity))
    refine ⟨N, fun j hj k hk z hz => ?_⟩
    have hd : sSup (gap j k) ≤ ε / 2 := by
      refine csSup_le (show (gap j k).Nonempty from ⟨_, ⟨0, rfl⟩⟩) ?_
      rintro _ ⟨y, rfl⟩
      have hjy := hN j hj y
      have hky := hN k hk y
      change |ψj j y - ψj k y| ≤ ε / 2
      rw [← Real.dist_eq]
      linarith only [dist_triangle_left (ψj j y) (ψj k y) (ψ y), hjy, hky]
    rw [Real.dist_eq]
    exact ((hest j k z hz).trans hd).trans_lt (by linarith only [hε])
  let u := fun z => limUnder atTop (fun j => uj j z)
  have hu : TendstoUniformlyOn uj u atTop B :=
    hcauchy.tendstoUniformlyOn_of_tendsto fun _ hz => (hcauchy.cauchySeq hz).tendsto_limUnder
  refine ⟨K, ψj, uj, u, hK, hKQ, ?_, hψuni, hest, hu,
    hu.continuousOn (Eventually.of_forall hcont).frequently, ?_, ?_, hsuppTail⟩
  · exact fun j => ⟨(hψj j).1, (hψj j).2.1, (hψj j).2.2, hcont j, hcap j, hboundary j,
      hweak j, hleast j⟩
  · intro z hz
    exact ⟨isClosed_Icc.mem_of_tendsto (hu.tendsto_at hz)
        (Eventually.of_forall fun j => (hcap j z hz).1),
      le_of_tendsto_of_tendsto' (hψuni.tendsto_at z) (hu.tendsto_at hz)
        (fun j => (hcap j z hz).2)⟩
  · intro z hz
    have hzB : z ∈ B := by
      rcases hz with h | h
      · exact ⟨h.1, h.2.symm ▸ left_mem_Icc.mpr hbc.le⟩
      · exact ⟨frontier_subset_closure h.1, h.2⟩
    exact tendsto_nhds_unique (hu.tendsto_at hzB)
      (tendsto_const_nhds.congr (fun j => (hboundary j z hz).symm))

/-- The least solutions for smooth approximants converge uniformly
on the closed cylinder to a continuous majorant with zero parabolic data. -/
theorem continuousObstacleUniformLimit {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (ψ : (Space n × ℝ) → ℝ) (a : ℝ) (ha : 0 ≤ a) (hψ : ∀ z, ψ z ∈ Icc 0 a)
    (hcψ : HasCompactSupport ψ) (hsupp : tsupport ψ ⊆ spaceTimeCylinder (euclideanBall R) b c)
    (hψc : Continuous ψ) :
    let D : Set (Space n) := euclideanBall R
    let Q := spaceTimeCylinder D b c
    let B := closure D ×ˢ Icc b c
    ∃ (K : Set (Space n × ℝ)) (ψj uj : ℕ → (Space n × ℝ) → ℝ) (u : (Space n × ℝ) → ℝ),
      IsCompact K ∧ K ⊆ Q ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψj j) ∧
        tsupport (ψj j) ⊆ K ∧ (∀ z, ψj j z ∈ Icc 0 a) ∧
        ContinuousOn (uj j) B ∧ (∀ z ∈ B, uj j z ∈ Icc 0 a ∧ ψj j z ≤ uj j z) ∧
        (∀ z ∈ parabolicBoundary D b c, uj j z = 0) ∧
        (∃ G : (Space n × ℝ) → HilbertVec n,
          _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A Q (uj j) G ∧
          HasZeroLateralProfileOn p (Analysis.isOpen_euclideanBall R) (Ioo b c) (uj j) G) ∧
        (∀ v : (Space n × ℝ) → ℝ,
          Coefficient.IsWeakSupersolution p A Q v →
          slabSobolev p (Analysis.isOpen_euclideanBall R) b c v →
          (∀ᵐ z ∂volume.restrict Q, 0 ≤ v z ∧ ψj j z ≤ v z) →
          ∀ᵐ z ∂volume.restrict Q, uj j z ≤ v z)) ∧
      TendstoUniformly ψj ψ atTop ∧
      (∀ j k, ∀ z ∈ B, |uj j z - uj k z| ≤ sSup (Set.range fun y => |ψj j y - ψj k y|)) ∧
      TendstoUniformlyOn uj u atTop B ∧ ContinuousOn u B ∧
      (∀ z ∈ B, u z ∈ Icc 0 a ∧ ψ z ≤ u z) ∧
      (∀ z ∈ parabolicBoundary D b c, u z = 0) := by
  intro D Q B
  obtain ⟨K, ψj, uj, u, hK, hKQ, hj, hψuni, hest, hu, hucont, hcap, hboundary, _⟩ :=
    continuous_obstacle_uniform_limit_with_equations hn p hp ν Λ ν₁ A R hR b c hbc ψ a ha hψ hcψ hsupp hψc
  refine ⟨K, ψj, uj, u, hK, hKQ, fun j => ?_, hψuni, hest, hu, hucont, hcap, hboundary⟩
  obtain ⟨hs, hS, hba, hc, hbu, hbd, hw, hleast⟩ := hj j
  exact ⟨hs, hS, hba, hc, hbu, hbd, hw.imp fun _ h => ⟨h.1, h.2.1⟩, hleast⟩

open Analysis.Comparison (lowerRegularization)

/-- Uniform convergence preserves a positive obstacle gap on a neighborhood of each
compact subset of strict noncontact. -/
private theorem continuous_obstacle_eventually_noncontact {n : ℕ} {Q : Set (Space n × ℝ)}
    (hQ : IsOpen Q) {ψ u : Space n × ℝ → ℝ} {ψj uj : ℕ → Space n × ℝ → ℝ}
    (hψ : Continuous ψ) (hu : ContinuousOn u Q)
    (hψuni : TendstoUniformly ψj ψ atTop) (huuni : TendstoUniformlyOn uj u atTop Q)
    (K : Set (Space n × ℝ)) (hK : K ⊆ noncontact Q ψ u) (hKc : IsCompact K) :
    ∃ O : Set (Space n × ℝ), IsOpen O ∧ K ⊆ O ∧ O ⊆ noncontact Q ψ u ∧
      ∀ᶠ j in atTop, O ⊆ noncontact Q (ψj j) (uj j) := by
  have hKQ : K ⊆ Q := hK.trans inter_subset_left
  obtain ⟨ε, hε, hgap⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ K, ε < u z - ψ z := by
    by_cases hne : K.Nonempty
    · obtain ⟨z, hz, hmin⟩ := hKc.exists_isMinOn hne
        ((hu.sub hψ.continuousOn).mono hKQ)
      have hzpos : 0 < u z - ψ z := sub_pos.mpr (hK hz).2
      exact ⟨(u z - ψ z) / 2, by positivity, fun y hy =>
        (half_lt_self hzpos).trans_le (hmin hy)⟩
    · exact ⟨1, zero_lt_one, fun z hz => (hne ⟨z, hz⟩).elim⟩
  let O := Q ∩ (fun z => u z - ψ z) ⁻¹' Ioi ε
  have hO := (hu.sub hψ.continuousOn).isOpen_inter_preimage hQ (isOpen_Ioi (a := ε))
  refine ⟨O, hO, fun z hz => ⟨hKQ hz, hgap z hz⟩,
    fun z hz => ⟨hz.1, sub_pos.mp (hε.trans hz.2)⟩, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp huuni (ε / 2) (half_pos hε),
    Metric.tendstoUniformly_iff.mp hψuni (ε / 2) (half_pos hε)] with j huj hψj z hz
  have hg : ε < u z - ψ z := hz.2
  have hdu : |u z - uj j z| < ε / 2 := by simpa only [Real.dist_eq] using huj z hz.1
  have hdψ : |ψ z - ψj j z| < ε / 2 := by simpa only [Real.dist_eq] using hψj z
  exact ⟨hz.1, by
    change ψj j z < uj j z
    linarith only [hg, (abs_lt.mp hdu).2, (abs_lt.mp hdψ).1]⟩

/-- Weak comparison with a uniformly vanishing constant added to the competitor. -/
private theorem continuous_obstacle_weak_least {n : ℕ} (p : Exponent) (A : StructureOperator n)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b c : ℝ}
    {ψ u : Space n × ℝ → ℝ} {ψj uj : ℕ → Space n × ℝ → ℝ} {a : ℝ}
    (hψ : ∀ z, ψ z ∈ Icc 0 a) (hψj : ∀ j z, ψj j z ∈ Icc 0 a)
    (hψuni : TendstoUniformly ψj ψ atTop)
    (huuni : TendstoUniformlyOn uj u atTop (spaceTimeCylinder D b c))
    (hmin : ∀ j (v : Space n × ℝ → ℝ), Coefficient.IsWeakSupersolution p A (spaceTimeCylinder D b c) v →
      slabSobolev p hD b c v →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), 0 ≤ v z ∧ ψj j z ≤ v z) →
      ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), uj j z ≤ v z)
    (v : Space n × ℝ → ℝ) (hv : Coefficient.IsWeakSupersolution p A (spaceTimeCylinder D b c) v)
    (hvs : slabSobolev p hD b c v)
    (hvp : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), 0 ≤ v z ∧ ψ z ≤ v z) :
    ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), u z ≤ v z := by
  let Q := spaceTimeCylinder D b c
  have hQ : IsOpen Q := hD.prod isOpen_Ioo
  let gap (j : ℕ) := range fun z => |ψj j z - ψ z|
  let δ (j : ℕ) := sSup (gap j)
  have hδ_le (j : ℕ) (z : Space n × ℝ) : |ψj j z - ψ z| ≤ δ j := by
    have hb : BddAbove (gap j) := by
      refine ⟨a, ?_⟩
      rintro _ ⟨y, rfl⟩
      exact abs_sub_le_iff.mpr
        ⟨(sub_le_sub (hψj j y).2 (hψ y).1).trans_eq (sub_zero a),
          (sub_le_sub (hψ y).2 (hψj j y).1).trans_eq (sub_zero a)⟩
    exact le_csSup hb ⟨z, rfl⟩
  have hδ₀ (j : ℕ) : 0 ≤ δ j := (abs_nonneg _).trans (hδ_le j 0)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro l hl
      exact Eventually.of_forall fun j => hl.trans_le (hδ₀ j)
    · intro ε hε
      filter_upwards [Metric.tendstoUniformly_iff.mp hψuni (ε / 2) (half_pos hε)] with j hj
      apply lt_of_le_of_lt _ (half_lt_self hε)
      apply csSup_le (show (gap j).Nonempty from ⟨_, ⟨0, rfl⟩⟩)
      rintro _ ⟨z, rfl⟩
      simpa only [Real.dist_eq, abs_sub_comm (ψj j z) (ψ z)] using (hj z).le
  have hj (j : ℕ) : ∀ᵐ z ∂volume.restrict Q, uj j z ≤ v z + δ j := by
    apply hmin j _ ((constantShift p A Q hQ v (fun _ => 0) (δ j)).1.mp hv)
      (continuous_obstacle_slab_add_const p hD hDb hvs (δ j))
    filter_upwards [hvp] with z hz
    refine ⟨add_nonneg hz.1 (hδ₀ j), ?_⟩
    have hgap := (le_abs_self (ψj j z - ψ z)).trans (hδ_le j z)
    exact (sub_le_iff_le_add'.mp hgap).trans (add_le_add_left hz.2 _)
  filter_upwards [ae_all_iff.mpr hj, ae_restrict_mem hQ.measurableSet] with z hz hzQ
  exact le_of_tendsto_of_tendsto' (huuni.tendsto_at hzQ)
    (by simpa only [add_zero] using tendsto_const_nhds.add hδ) hz

/-- On an open set a continuous weak supersolution agrees pointwise with the
essential lower representative in the comparison bridge. -/
private theorem continuous_obstacle_superparabolic {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    {U : Set (Space n × ℝ)} (hU : IsOpen U) {u : Space n × ℝ → ℝ}
    (hu : ContinuousOn u U) (a : ℝ) (ha : ∀ z ∈ U, |u z| ≤ a)
    (hw : Coefficient.IsWeakSupersolution p A U u) :
    Coefficient.IsSuperparabolic p A U (fun z => (u z : EReal)) := by
  classical
  have hb : Internal.locallyBoundedValues U u := fun z _ =>
    ⟨a, eventually_mem_nhdsWithin.mono fun y hy => ha y hy⟩
  obtain ⟨_, _, _, _, hcmp⟩ := (weakToComparison hn p hp ν Λ ν₁ A U hU u hb).1 hw
  have hrep (z : Space n × ℝ) (hz : z ∈ U) :
      (@dite EReal (z ∈ U) (Classical.propDecidable _)
        (fun hz => essLiminf U u ⟨z, hz⟩) (fun _ => 0)) = (u z : EReal) := by
    rw [dif_pos hz]
    exact Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt U hU u ⟨z, hz⟩
      ((hu z hz).continuousAt (hU.mem_nhds hz))
  refine ⟨hU, (continuous_coe_real_ereal.comp_continuousOn hu).lowerSemicontinuousOn,
    fun z _ => EReal.coe_ne_bot _, subset_closure.trans (closure_mono ?_), ?_⟩
  · exact fun z hz => ⟨hz, EReal.coe_ne_top _⟩
  · intro l r s t hlr hst hbox q hq hpar hbd z hz
    change (q z : EReal) ≤ (u z : EReal)
    rw [← hrep z (hbox (subset_closure hz))]
    refine hcmp l r s t hlr hst hbox q hq hpar (fun y hy => ?_) z hz
    dsimp only
    rw [hrep y (hbox (Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box
      l r s t hst hy))]
    exact hbd y hy

/-- At the interior frontier of noncontact the limit touches the obstacle.
Before the terminal time the remaining frontier lies on the zero parabolic data. -/
private theorem continuous_obstacle_pointwise_least {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b c : ℝ}
    {ψ u : Space n × ℝ → ℝ} (a : ℝ) :
    let Q := spaceTimeCylinder D b c
    let B := closure D ×ˢ Icc b c
    let V := noncontact Q ψ u
    ContinuousOn u B → (∀ z ∈ B, u z ∈ Icc 0 a ∧ ψ z ≤ u z) →
    (∀ z ∈ parabolicBoundary D b c, u z = 0) →
    IsOpen V → Coefficient.IsWeakSolution p A V u →
    ∀ v ∈ Internal.pointwiseMajorants p A Q ψ, ∀ z ∈ Q, (u z : EReal) ≤ v z := by
  intro Q B V hu hcap hbd hV hsol v hv
  have hQV : V ⊆ Q := inter_subset_left
  have hQB : Q ⊆ B := prod_mono subset_closure Ioo_subset_Icc_self
  have hVB := hQV.trans hQB
  have hQb : Bornology.IsBounded Q := hDb.prod (Metric.isBounded_Ioo b c)
  obtain ⟨G, hG⟩ := hsol
  have hneg : Coefficient.IsWeakSolution p A V (fun y => -u y) := by
    simpa only [zero_sub] using
      (constantReflection p ν Λ A V hV u G (fun y => (u y : EReal)) 0).2.2.1.mp ⟨G, hG⟩
  have hnegSup : Coefficient.IsWeakSupersolution p A V (fun y => -u y) := by
    obtain ⟨H, hH⟩ := hneg
    exact ⟨H, hH.1, fun φ _ => (hH.2 φ).ge⟩
  have hSub : Coefficient.IsSubparabolic p A V (fun y => (u y : EReal)) := by
    change Coefficient.IsSuperparabolic p A V (fun y => -(u y : EReal))
    simpa only [Pi.neg_apply, EReal.coe_neg] using continuous_obstacle_superparabolic hn p hp ν Λ ν₁ A hV (hu.mono hVB).neg a
      (fun z hz => by
        have h := (hcap z (hVB hz)).1
        simpa only [Pi.neg_apply, abs_neg, abs_of_nonneg h.1] using h.2)
      hnegSup
  have hUpper : UpperSemicontinuousOn (fun y => (u y : EReal)) B := (continuous_coe_real_ereal.comp_continuousOn hu).upperSemicontinuousOn
  have hfront (ζ) (hζ : ζ ∈ frontier V) (hζc : ζ.2 < c) :
      ⊥ < liminf v (𝓝[V] ζ) ∧ limsup (fun y => (u y : EReal)) (𝓝[V] ζ) < ⊤ ∧
        limsup (fun y => (u y : EReal)) (𝓝[V] ζ) ≤ liminf v (𝓝[V] ζ) := by
    have hζB : ζ ∈ B := closure_minimal hVB (isClosed_closure.prod isClosed_Icc) hζ.1
    have huLim := upperSemicontinuousWithinAt_iff_limsup_le.mp ((hUpper ζ hζB).mono hVB)
    have hvLim : (0 : EReal) ≤ liminf v (𝓝[V] ζ) :=
      le_liminf_of_le (by isBoundedDefault)
        (eventually_mem_nhdsWithin.mono fun y hy => (hv.2 y (hQV hy)).1)
    refine ⟨(EReal.bot_lt_coe 0).trans_le hvLim, huLim.trans_lt (EReal.coe_lt_top _), huLim.trans ?_⟩
    by_cases hζQ : ζ ∈ Q
    · have hnotV : ζ ∉ V := (hV.frontier_eq ▸ hζ).2
      have htouch : u ζ ≤ ψ ζ := le_of_not_gt fun h => hnotV ⟨hζQ, h⟩
      have hvLsc : LowerSemicontinuousWithinAt v V ζ := (hv.1.1 ζ hζQ).mono hQV
      exact (EReal.coe_le_coe_iff.mpr htouch).trans ((hv.2 ζ hζQ).2.trans hvLsc.le_liminf)
    · have hζside : ζ ∈ parabolicBoundary D b c := by
        by_cases ht : ζ.2 = b
        · exact Or.inl ⟨hζB.1, ht⟩
        · have hbζ : b < ζ.2 := lt_of_le_of_ne hζB.2.1 (Ne.symm ht)
          have hx : ζ.1 ∉ D := fun hx => hζQ ⟨hx, hbζ, hζc⟩
          have hxfront : ζ.1 ∈ frontier D := by
            rw [hD.frontier_eq]
            exact ⟨hζB.1, hx⟩
          exact Or.inr ⟨hxfront, hζB.2⟩
      simpa only [hbd ζ hζside, EReal.coe_zero] using hvLim
  intro z hz
  by_cases hzV : z ∈ V
  · exact stoppedOpenSetComparison hn p hp ν Λ ν₁ A V hV (hQb.subset hQV) c v
      (fun y => (u y : EReal)) ⟨hV, hv.1.restrict hV hQV⟩ hSub hfront z hzV hz.2.2
  · exact (EReal.coe_le_coe_iff.mpr (le_of_not_gt fun h => hzV ⟨hz, h⟩)).trans (hv.2 z hz).2

/-- The continuous finite-ball obstacle solution realizes both
comparison minima and the two pointwise reductions. -/
theorem finiteBallObstacleMinimality {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (ψ : (Space n × ℝ) → ℝ) (a : ℝ) (ha : 0 ≤ a) (hψ : ∀ z, ψ z ∈ Icc 0 a)
    (hcψ : HasCompactSupport ψ) (hsupp : tsupport ψ ⊆ spaceTimeCylinder (euclideanBall R) b c)
    (hψc : Continuous ψ) :
    let D : Set (Space n) := euclideanBall R
    let Q := spaceTimeCylinder D b c
    let B := closure D ×ˢ Icc b c
    ∃ u : (Space n × ℝ) → ℝ,
      ContinuousOn u B ∧ (∀ z ∈ B, u z ∈ Icc 0 a ∧ ψ z ≤ u z) ∧
      (∀ z ∈ parabolicBoundary D b c, u z = 0) ∧
      (∃ G : (Space n × ℝ) → HilbertVec n,
        _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A Q u G ∧
        HasZeroLateralProfileOn p (Analysis.isOpen_euclideanBall R) (Ioo b c) u G ∧
        _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (noncontact Q ψ u) u G) ∧
      Coefficient.IsWeakSolution p A (Q \ tsupport ψ) u ∧
      (∀ v : (Space n × ℝ) → ℝ, Coefficient.IsWeakSupersolution p A Q v →
        slabSobolev p (Analysis.isOpen_euclideanBall R) b c v →
        (∀ᵐ z ∂volume.restrict Q, 0 ≤ v z ∧ ψ z ≤ v z) →
        ∀ᵐ z ∂volume.restrict Q, u z ≤ v z) ∧
      (∀ v : (Space n × ℝ) → EReal, v ∈ Internal.pointwiseMajorants p A Q ψ →
        ∀ z ∈ Q, (u z : EReal) ≤ v z) ∧
      (∀ z ∈ Q, Internal.pointwiseReduction p A Q ψ z = (u z : EReal) ∧
        lowerRegularization Q (Internal.pointwiseReduction p A Q ψ) z = (u z : EReal)) := by
  classical
  intro D Q B
  have hD : IsOpen D := Analysis.isOpen_euclideanBall R
  have hDb : Bornology.IsBounded D := Analysis.isBounded_euclideanBall R
  have hQ : IsOpen Q := hD.prod isOpen_Ioo
  have hQB : Q ⊆ B := prod_mono subset_closure Ioo_subset_Icc_self
  have hm : cylinderMeasure D b c = volume.restrict Q := Measure.prod_restrict D (Ioo b c)
  obtain ⟨K, ψj, uj, u, hK, hKQ, hj, hψuni, _, huni, hu, hcap, hbd, htail⟩ :=
    continuous_obstacle_uniform_limit_with_equations hn p hp ν Λ ν₁ A R hR b c hbc ψ a ha hψ hcψ hsupp hψc
  have huw := huni.mono hQB
  have huQ := hu.mono hQB
  have hjCap (j : ℕ) : ∀ᵐ z ∂volume.restrict Q, uj j z ∈ Icc 0 a := by
    obtain ⟨_, _, _, _, hcapj, _, _, _⟩ := hj j
    exact (ae_restrict_mem hQ.measurableSet).mono fun z hz => (hcapj z (hQB hz)).1
  have hjWeak (j : ℕ) : ∃ F : Space n × ℝ → HilbertVec n,
      _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A Q (uj j) F ∧
      HasZeroLateralProfileOn p hD (Ioo b c) (uj j) F ∧
      _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (noncontact Q (ψj j) (uj j)) (uj j) F := by
    obtain ⟨_, _, _, _, _, _, hw, _⟩ := hj j
    exact hw
  choose F hsuper hside hsol using hjWeak
  let V := noncontact Q ψ u
  have hV : IsOpen V := by
    convert (huQ.sub hψc.continuousOn).isOpen_inter_preimage hQ (isOpen_Ioi (a := (0 : ℝ))) using 1
    ext z
    simp only [V, noncontact, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioi, Pi.sub_apply, sub_pos]
  obtain ⟨G, hG, _, htest, hsolution⟩ :=
    finiteSignedFluxLimit hn p hp ν Λ ν₁ A Q hQ a ha uj F u hsuper hjCap
      huw.tendstoLocallyUniformlyOn V hV inter_subset_left (by
        intro L hL hLc
        obtain ⟨O, hO, hLO, hOV, hOj⟩ :=
          continuous_obstacle_eventually_noncontact hQ hψc huQ hψuni huw L hL hLc
        exact ⟨O, hO, hLO, hOV, hOj.mono fun j ho => (hsol j).restrict hO ho⟩)
  obtain ⟨C, _, hEnergy⟩ :=
    smooth_obstacle_family_energy_on_supports hn p hp ν Λ ν₁ A R hR b c hbc a ha K hK hKQ ψj uj hj
  choose H μ hμ hsupport _ _ hpower using hEnergy
  have hFH (j : ℕ) : F j =ᵐ[volume.restrict Q] H j :=
    (hsuper j).1.gradient_ae_eq (hμ j).1.coherent
  have hFmem (j : ℕ) : MemLp (F j) p.q (volume.restrict Q) := by
    obtain ⟨w, hw, hrep⟩ := hside j
    let incl := FunctionSpaces.ZeroTraceClass.toSobolev p hD
    have hE : HasEnergyOn p D b c (uj j) (F j) :=
      hasEnergyOn_of_profile hD hDb (fun t => incl (w t)) (incl.toContinuousLinearMap.comp_memLp' hw)
        (hm.symm ▸ (hsuper j).1.localBochnerSobolev.1) (hm.symm ▸ (hsuper j).1.coherent.1) hrep
    exact hm ▸ hE.gradient_memLp
  have hFbound (j : ℕ) : eLpNorm (F j) p.q (volume.restrict Q) ≤ ENNReal.ofReal (C ^ p.val⁻¹) := by
    have hE : (∫ z in Q, ‖F j z‖ ^ p.val) ≤ C :=
      (integral_congr_ae ((hFH j).fun_comp fun g => ‖g‖ ^ p.val)).trans_le (hpower j)
    rw [(hFmem j).eLpNorm_eq_integral_rpow_norm p.q_ne_zero p.q_lt_top.ne, p.q_toReal]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) hE (inv_nonneg.mpr p.pos.le))
  have hzeroLateral := zero_lateral_of_penalty_limit p hD hDb hbc uj F u G hside
    (fun j => hm.symm ▸ (hsuper j).1.localBochnerSobolev.1)
    (fun j => hm.symm ▸ (hFmem j).aestronglyMeasurable) (hm.symm ▸ hG.1.localBochnerSobolev.1) hG
    ⟨a, fun j => hm.symm ▸ (hjCap j).mono fun _ hz => by
      rw [Real.norm_of_nonneg hz.1]
      exact hz.2⟩
    ⟨_, ENNReal.ofReal_lt_top, fun j => hm.symm ▸ hFbound j⟩
    (hm.symm ▸ (ae_restrict_mem hQ.measurableSet).mono fun z hz => huw.tendsto_at hz)
  let W := Q \ tsupport ψ
  have hW : IsOpen W := hQ.sdiff (isClosed_tsupport ψ)
  have hWQ : W ⊆ Q := sdiff_subset
  have hOff : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A W u G := by
    refine ⟨hG.1.restrict hW hWQ, fun φ => ?_⟩
    let φQ := smoothTestOfSubset hWQ φ
    have hψφ : tsupport ψ ⊆ (tsupport φ.val)ᶜ := fun z hz hφ => (φ.property.2.2 hφ).2 hz
    have hvanish : ∀ᶠ j in atTop, (∫ z in Q, weakIntegrand A (uj j) (F j) φQ z) = 0 := by
      filter_upwards [htail _ (isClosed_tsupport _).isOpen_compl hψφ] with j hjφ
      calc
        _ = ∫ z in Q, weakIntegrand A (uj j) (H j) φQ z := by
          apply integral_congr_ae
          filter_upwards [hFH j] with z hz
          simp only [weakIntegrand, hz]
        _ = ∫ z : Q, φQ.val z.val ∂μ j := (hμ j).2.2.2 φQ
        _ = ∫ _ : Q, (0 : ℝ) ∂μ j := by
          apply integral_congr_ae
          filter_upwards [Measure.support_mem_ae (μ := μ j)] with z hz
          exact image_eq_zero_of_notMem_tsupport (hjφ (hsupport j hz))
        _ = 0 := integral_zero _ _
    rw [integral_weakIntegrand_of_subset hWQ φ]
    simp only [Pi.zero_apply, zero_mul, integral_zero]
    exact tendsto_nhds_unique_of_eventuallyEq (htest φQ) tendsto_const_nhds hvanish
  have hWeakLeast := continuous_obstacle_weak_least p A hD hDb hψ
    (fun j => (hj j).2.2.1) hψuni huw (fun j => by
      obtain ⟨_, _, _, _, _, _, _, hmin⟩ := hj j
      exact hmin)
  have hLeast := continuous_obstacle_pointwise_least hn p hp ν Λ ν₁ A hD hDb (b := b) (c := c) a
    hu hcap hbd hV ⟨G, hsolution⟩
  have hSuper := continuous_obstacle_superparabolic hn p hp ν Λ ν₁ A hQ huQ a
    (fun z hz => by
      have h := (hcap z (hQB hz)).1
      simpa only [abs_of_nonneg h.1] using h.2) ⟨G, hG⟩
  have hmajor : (fun z => (u z : EReal)) ∈ Internal.pointwiseMajorants p A Q ψ :=
    ⟨hSuper.2, fun z hz => ⟨EReal.coe_le_coe_iff.mpr (hcap z (hQB hz)).1.1,
      EReal.coe_le_coe_iff.mpr (hcap z (hQB hz)).2⟩⟩
  have hredLower (z : Space n × ℝ) (hz : z ∈ Q) :
      (u z : EReal) ≤ Internal.pointwiseReduction p A Q ψ z :=
    le_iInf fun v => hLeast v.val v.property z hz
  have hredUpper (z : Space n × ℝ) : Internal.pointwiseReduction p A Q ψ z ≤ (u z : EReal) :=
    iInf_le_of_le ⟨_, hmajor⟩ le_rfl
  have henv := Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope
    Q hQ (Internal.pointwiseReduction p A Q ψ)
  refine ⟨u, hu, hcap, hbd, ⟨G, hG, hzeroLateral, hsolution⟩, ⟨G, hOff⟩,
    hWeakLeast, hLeast, fun z hz => ⟨le_antisymm (hredUpper z) (hredLower z hz), ?_⟩⟩
  exact le_antisymm ((henv.2.1 z hz).trans (hredUpper z))
    (henv.2.2 _ (continuous_coe_real_ereal.comp_continuousOn huQ).lowerSemicontinuousOn hredLower z hz)

-- The inner set is open.
set_option linter.unusedVariables false in
/-- Cut off increasing continuous minorants and take their
least finite-ball obstacle potentials below the shifted comparison majorant. -/
theorem localObstacleReplacements {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (u : (Space n × ℝ) → ℝ)
    (hu : Coefficient.IsSuperparabolic p A U (fun z => (u z : EReal)))
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (hQ' : closure (euclideanBall (n := n) R) ×ˢ Icc b c ⊆ U)
    (Q₀ : Set (Space n × ℝ)) (hQ₀ : IsOpen Q₀) (hcompact : IsCompact (closure Q₀))
    (hfit : closure Q₀ ⊆ spaceTimeCylinder (euclideanBall R) b c)
    (m M : ℝ) (hbound : ∀ z ∈ closure (euclideanBall (n := n) R) ×ˢ Icc b c, u z ∈ Icc m M) :
    let D : Set (Space n) := euclideanBall R
    let Q := spaceTimeCylinder D b c
    let B := closure D ×ˢ Icc b c
    ∃ ψj uj : ℕ → (Space n × ℝ) → ℝ,
      (∀ j, Continuous (ψj j) ∧ HasCompactSupport (ψj j) ∧ tsupport (ψj j) ⊆ Q ∧
        ContinuousOn (uj j) B ∧ Coefficient.IsWeakSupersolution p A Q (uj j) ∧
        (∀ z ∈ Q, 0 ≤ ψj j z ∧ ψj j z ≤ uj j z ∧ uj j z ≤ u z - m ∧ uj j z ≤ uj (j+1) z) ∧
        ∀ z ∈ Q, (uj j z : EReal) = lowerRegularization Q (Internal.pointwiseReduction p A Q (ψj j)) z) ∧
      ∀ z ∈ Q₀, Tendsto (fun j => uj j z) atTop (𝓝 (u z - m)) := by
  classical
  intro D Q B
  have hQ : IsOpen Q := (Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hQB : Q ⊆ B := prod_mono subset_closure Ioo_subset_Icc_self
  have hB : IsCompact B := (Analysis.isBounded_euclideanBall R).isCompact_closure.prod isCompact_Icc
  have hzero : (0 : Space n) ∈ D := by
    change spatialLength (0 : Space n) < R
    simpa [Analysis.spatialLength_eq_norm] using hR
  have hbottom : ((0 : Space n), b) ∈ B := ⟨subset_closure hzero, left_mem_Icc.mpr hbc.le⟩
  let w : Space n × ℝ → ℝ := fun z => u z - m
  have hwSuper : Coefficient.IsSuperparabolic p A U (fun z => (w z : EReal)) := by
    simpa only [w, sub_eq_add_neg, EReal.coe_add] using
      (constantShift p A U hU u (fun z => (u z : EReal)) (-m)).2.2.2.1.mp hu
  have hwLsc : LowerSemicontinuousOn w B := by
    intro z hz a ha
    simpa only [EReal.coe_lt_coe_iff] using
      (hwSuper.2.1.mono hQ') z hz (a : EReal) (EReal.coe_lt_coe_iff.mpr ha)
  have hwBound (z) (hz : z ∈ B) : 0 ≤ w z ∧ w z ≤ M - m :=
    ⟨sub_nonneg.mpr (hbound z hz).1, sub_le_sub_right (hbound z hz).2 m⟩
  have ha : 0 ≤ M - m := (hwBound _ hbottom).1.trans (hwBound _ hbottom).2
  obtain ⟨h, hh, hhlim, _⟩ :=
    Wiener.Comparison.exists_increasing_continuous_infimal_convolution_minorants_on_compact
      B hB ⟨_, hbottom⟩ w hwLsc (M - m) hwBound
  obtain ⟨χ, hχ, hχcompact, hχsupport, hχbound, hχone⟩ :=
    Analysis.Internal.exists_smooth_compact_cutoff hcompact hQ hfit
  let ψj : ℕ → Space n × ℝ → ℝ := fun j z => χ z * h j z
  have hψc (j : ℕ) : Continuous (ψj j) := hχ.continuous.mul (hh j).1
  have hψcompact (j : ℕ) : HasCompactSupport (ψj j) := hχcompact.mul_right
  have hψsupport (j : ℕ) : tsupport (ψj j) ⊆ Q := tsupport_mul_subset_left.trans hχsupport
  have hψcap (j : ℕ) (z) (hz : z ∈ Q) : 0 ≤ ψj j z ∧ ψj j z ≤ w z := by
    have hhj := (hh j).2 z (hQB hz)
    exact ⟨mul_nonneg (hχbound z).1 hhj.1, (mul_le_of_le_one_left hhj.1 (hχbound z).2).trans hhj.2⟩
  have hψbound (j : ℕ) (z) : ψj j z ∈ Icc 0 (M - m) := by
    by_cases hz : z ∈ Q
    · exact ⟨(hψcap j z hz).1, (hψcap j z hz).2.trans (hwBound z (hQB hz)).2⟩
    · have hzero : ψj j z = 0 := image_eq_zero_of_notMem_tsupport (fun hz' => hz (hψsupport j hz'))
      exact hzero.symm ▸ ⟨le_rfl, ha⟩
  have hψmono (j : ℕ) (z) (hz : z ∈ Q) : ψj j z ≤ ψj (j + 1) z :=
    mul_le_mul_of_nonneg_left ((hhlim z (hQB hz)).1 (Nat.le_succ j)) (hχbound z).1
  have hpot (j : ℕ) : ∃ v : Space n × ℝ → ℝ,
      ContinuousOn v B ∧ Coefficient.IsWeakSupersolution p A Q v ∧
      (∀ z ∈ Q, ψj j z ≤ v z ∧ v z ≤ w z) ∧
      ∀ z ∈ Q, Internal.pointwiseReduction p A Q (ψj j) z = (v z : EReal) ∧
        lowerRegularization Q (Internal.pointwiseReduction p A Q (ψj j)) z = (v z : EReal) := by
    obtain ⟨v, hvc, hcap, _, ⟨G, hG, _, _⟩, _, _, hleast, hred⟩ :=
      finiteBallObstacleMinimality hn p hp ν Λ ν₁ A R hR b c hbc
        (ψj j) (M - m) ha (hψbound j) (hψcompact j) (hψsupport j) (hψc j)
    have hwMajorant : (fun z => (w z : EReal)) ∈ Internal.pointwiseMajorants p A Q (ψj j) :=
      ⟨(hwSuper.restrict hQ (hQB.trans hQ')).2, fun z hz =>
        ⟨EReal.coe_nonneg.mpr (hwBound z (hQB hz)).1, EReal.coe_le_coe_iff.mpr (hψcap j z hz).2⟩⟩
    exact ⟨v, hvc, ⟨G, hG⟩, fun z hz =>
      ⟨(hcap z (hQB hz)).2, EReal.coe_le_coe_iff.mp (hleast _ hwMajorant z hz)⟩, hred⟩
  choose uj hcont hweak hcap hred using hpot
  refine ⟨ψj, uj, fun j => ⟨hψc j, hψcompact j, hψsupport j, hcont j, hweak j, ?_, ?_⟩, ?_⟩
  · intro z hz
    refine ⟨(hψcap j z hz).1, (hcap j z hz).1, (hcap j z hz).2, ?_⟩
    apply EReal.coe_le_coe_iff.mp
    rw [← (hred j z hz).1, ← (hred (j + 1) z hz).1]
    exact Internal.pointwiseReduction_mono (hψmono j) z
  · exact fun z hz => (hred j z hz).2.symm
  · intro z hz
    have hzQ := hfit (subset_closure hz)
    have hχz : χ z = 1 := subset_of_mem_nhdsSet hχone (subset_closure hz)
    have hψlim : Tendsto (fun j => ψj j z) atTop (𝓝 (w z)) := by
      simpa only [ψj, hχz, one_mul] using (hhlim z (hQB hzQ)).2
    exact hψlim.squeeze tendsto_const_nhds (fun j => (hcap j z hzQ).1) (fun j => (hcap j z hzQ).2)

open Coefficient.Internal (locallyBoundedValues)
open Equation.LocalEnergy.Scaling (affineSpaceTimeHomeomorph)
open Equation.Internal.LocalEnergy.Scaling (scaledValue)

/-- Pass to the bounded weak limit of the obstacle replacements
in a translated cylinder around the given point. -/
private theorem bounded_superparabolic_weak_near {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    {U : Set (Space n × ℝ)} (hU : IsOpen U) {u : Space n × ℝ → ℝ}
    (hb : locallyBoundedValues U u)
    (hu : Coefficient.IsSuperparabolic p A U (fun z => (u z : EReal)))
    (z : Space n × ℝ) (hz : z ∈ U) :
    ∃ V : Set (Space n × ℝ), IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧
      Coefficient.IsWeakSupersolution p A V u := by
  -- Unit scale factors translate the center while preserving the Wiener constants.
  let s : ℝ := 1 ^ (2 - p.val) * 1 ^ p.val
  have hs : 0 < s := by simp [s]
  let F := affineSpaceTimeHomeomorph z.1 z.2 (R := 1) zero_lt_one hs
  have hF0 : F 0 = z := by
    change (z.1 + (1 : ℝ) • (0 : Space n), z.2 + s * 0) = z
    simp
  let B := rescaledOperator p A z 1 1 zero_lt_one zero_lt_one
  let : IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) B :=
    coefficientScalingSameStructure hn p hp ν Λ ν₁ A z 1 1 zero_lt_one zero_lt_one
  let v : Space n × ℝ → ℝ := fun y => u (F y)
  have hv : Coefficient.IsSuperparabolic p B (F ⁻¹' U) (fun y => (v y : EReal)) := by
    refine ⟨hU.preimage F.continuous, ?_⟩
    have h := (Internal.intrinsicSuperparabolic p (ν := ν) (Λ := Λ) A z
      zero_lt_one zero_lt_one U (fun y => (u y : EReal))).mp hu.2
    change Internal.IsSuperparabolic p B (F ⁻¹' U) (fun y => ((1 : ℝ)⁻¹ : EReal) * (v y : EReal)) at h
    simpa only [inv_one, EReal.coe_one, one_mul] using h
  obtain ⟨M, hM⟩ := hb z hz
  have hbound : {y | |u y| ≤ M} ∩ U ∈ 𝓝 z := by
    rw [hU.nhdsWithin_eq hz] at hM
    exact inter_mem hM (hU.mem_nhds hz)
  have hpre : F ⁻¹' ({y | |u y| ≤ M} ∩ U) ∈ 𝓝 (0 : Space n × ℝ) :=
    F.continuous.continuousAt.preimage_mem_nhds (hF0.symm ▸ hbound)
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hpre
  let R := ε / 2
  have hR : 0 < R := half_pos hε
  let Q' := spaceTimeCylinder (euclideanBall (n := n) R) (-R) R
  have hQ' : IsOpen Q' := (Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hzeroQ' : (0 : Space n × ℝ) ∈ Q' := by
    refine ⟨?_, neg_lt_zero.mpr hR, hR⟩
    change spatialLength (0 : Space n) < R
    simpa [Analysis.spatialLength_eq_norm] using hR
  obtain ⟨L, hL, hzeroL, hLQ'⟩ :=
    exists_compact_between isCompact_singleton hQ' (singleton_subset_iff.mpr hzeroQ')
  let Q := interior L
  have hQ : IsOpen Q := isOpen_interior
  have hQL : closure Q ⊆ L := closure_minimal interior_subset hL.isClosed
  have hQc := hL.of_isClosed_subset isClosed_closure hQL
  have hfit : closure Q ⊆ Q' := hQL.trans hLQ'
  let K := closure (euclideanBall (n := n) R) ×ˢ Icc (-R) R
  have hK : K ⊆ Metric.ball 0 ε := by
    intro y hy
    have hball : euclideanBall (n := n) R ⊆ Metric.closedBall 0 R := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR.le]
      intro i
      have hx' : ‖HilbertVec.ofVec x‖ < R := by
        rw [← Analysis.spatialLength_eq_norm]
        exact hx
      exact (PiLp.norm_apply_le (HilbertVec.ofVec x) i).trans hx'.le
    have hx : ‖y.1‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        closure_minimal hball Metric.isClosed_closedBall hy.1
    have ht : ‖y.2‖ ≤ R := by
      rw [Real.norm_eq_abs, abs_le]
      exact hy.2
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    exact (max_le hx ht).trans_lt (half_lt_self hε)
  have hKU : K ⊆ F ⁻¹' U := fun y hy => (hεsub (hK hy)).2
  have hcap (y) (hy : y ∈ K) : v y ∈ Icc (-M) M :=
    abs_le.mp (hεsub (hK hy)).1
  have hM0 : 0 ≤ M := (abs_nonneg (u (F 0))).trans (hεsub (Metric.mem_ball_self hε)).1
  obtain ⟨_, uj, hj, hlim⟩ := localObstacleReplacements hn p hp ν Λ ν₁ B (F ⁻¹' U)
    (hU.preimage F.continuous) v hv R hR (-R) R (by linarith only [hR]) hKU Q hQ hQc hfit
    (-M) M hcap
  have hQK : Q ⊆ K := subset_closure.trans
    (hfit.trans (prod_mono subset_closure Ioo_subset_Icc_self))
  have hQQ : Q ⊆ spaceTimeCylinder (euclideanBall R) (-R) R := subset_closure.trans hfit
  have hweak (j : ℕ) : Coefficient.IsWeakSupersolution p B Q (uj j) :=
    (hj j).2.2.2.2.1.restrict hQ hQQ
  choose Gj hGj using hweak
  obtain ⟨G, hG, _⟩ := boundedSupersolutionFluxCompactness hn p hp ν Λ ν₁ B Q hQ
    (M - -M) (sub_nonneg.mpr ((neg_nonpos.mpr hM0).trans hM0)) uj Gj
    (fun y => v y - -M) hGj
    (fun j => (ae_restrict_mem hQ.measurableSet).mono fun y hy => by
      have hyj := (hj j).2.2.2.2.2.1 y (hQQ hy)
      exact ⟨hyj.1.trans hyj.2.1, hyj.2.2.1.trans (sub_le_sub_right (hcap y (hQK hy)).2 _)⟩)
    ((ae_restrict_mem hQ.measurableSet).mono fun y hy => hlim y hy)
  have hvWeak : Coefficient.IsWeakSupersolution p B Q v := by
    refine ⟨G, ?_⟩
    simpa only [sub_neg_eq_add, add_neg_cancel_right] using hG.add_const (-M)
  let V := F.symm ⁻¹' Q
  refine ⟨V, hQ.preimage F.symm.continuous, ?_, ?_, ?_⟩
  · change F.symm z ∈ Q
    rw [← hF0, F.symm_apply_apply]
    exact hzeroL (mem_singleton 0)
  · intro y hy
    have h := hKU (hQK hy)
    simpa only [mem_preimage, F.apply_symm_apply] using h
  · have htransport := isWeakSupersolution_affine_iff (p := p) (ν := ν) (Λ := Λ)
      (A := A) (U := V) (u := u) (f := 0) z (r := 1) (q := 1) (s := s)
      zero_lt_one zero_lt_one hs
    have hzero : positiveAffineSource z 1 1 s 0 zero_lt_one zero_lt_one hs = 0 := by
      funext y
      simp [positiveAffineSource, affineSource]
    have hVs : F ⁻¹' V = Q := by
      ext y
      change F.symm (F y) ∈ Q ↔ y ∈ Q
      rw [F.symm_apply_apply]
    change Coefficient.IsWeakSupersolution p
      (positiveTimedAffineOperator p A z 1 1 s zero_lt_one zero_lt_one hs) (F ⁻¹' V)
        (scaledValue z.1 z.2 1 s 1 u) (positiveAffineSource z 1 1 s 0 zero_lt_one zero_lt_one hs) ↔ _ at htransport
    rw [timedAffineOperator_intrinsic, hVs, hzero] at htransport
    have hvalue : scaledValue z.1 z.2 1 s 1 u = v := by
      funext y
      change (1 : ℝ)⁻¹ * v y = v y
      rw [inv_one, one_mul]
    rw [hvalue] at htransport
    exact htransport.mp hvWeak

/-- A locally bounded comparison superparabolic function has
a coherent weak supersolution realization for the same coefficient field. -/
theorem locallyBoundedSuperparabolicWeak {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (u : (Space n × ℝ) → ℝ)
    (hb : locallyBoundedValues U u)
    (hu : Coefficient.IsSuperparabolic p A U (fun z => (u z : EReal))) :
    Coefficient.IsWeakSupersolution p A U u := by
  classical
  choose V hV hzV hVU hsol using fun z : U =>
    bounded_superparabolic_weak_near hn p hp ν Λ ν₁ A hU hb hu z z.property
  choose G hG using hsol
  have hcover : U ⊆ ⋃ i, V i := fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hzV ⟨z, hz⟩⟩
  have hloc (z) (hz : z ∈ U) : ∃ W : Set (Space n × ℝ), W ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ W ∩ U, |u y| ≤ M := by
    obtain ⟨M, hM⟩ := hb z hz
    rw [hU.nhdsWithin_eq hz] at hM
    exact ⟨_, hM, M, fun y hy => hy.1⟩
  obtain ⟨H, hH, heq, _⟩ :=
    Obstacle.Internal.LocalEnergy.Weak.locally_bounded_energy_and_profiles_of_cover_source
      p hU u hloc V hV hVU hcover G (fun i => (hG i).1.rawEnergy)
  have hd : WeakData p A U u H 0 := WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hU hH MemLp.zero
  -- Apply test locality to the reflected pair with the glued gradient.
  have hneg : Coefficient.IsWeakSubsolutionWith p A U (-u) (-H) := by
    apply Internal.weakSign_of_open_cover
      (by simpa only [neg_zero] using hd.neg (ν := ν) (Λ := Λ)) V hV hVU hcover
    intro i φ hφ
    have hs := ((hG i).neg (ν := ν) (Λ := Λ)).2 φ hφ
    simp only [Pi.neg_apply, Pi.zero_apply, neg_zero, zero_mul, integral_zero] at hs
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hs
    filter_upwards [heq i] with y hy
    simp only [weakIntegrand, Pi.neg_apply, hy]
  refine ⟨H, ?_⟩
  simpa only [neg_neg, neg_zero] using hneg.neg (ν := ν) (Λ := Λ)

end PParabolic.Coefficient.Internal
