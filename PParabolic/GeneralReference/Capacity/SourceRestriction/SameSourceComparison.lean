/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Capacity.SourceRestriction.BoundedDensity
public import PParabolic.Capacity.Infrastructure.Necessity.SourceRestrictionComparison
public import PParabolic.Equation.Weak.AveragedResidual.BackwardAverage
public import PParabolic.Equation.Weak.AveragedResidual.Pairing

import PParabolic.Obstacle.Penalty.WeakMajorantPositivePart
import PParabolic.GeneralReference.Capacity.SourceRestriction.ZeroDataPaths
import PParabolic.Equation.Weak.Testing.CappedComparison
import PParabolic.Comparison.Energy.CappedResidual
import PParabolic.Existence.LocalEnergy.Weak.AveragedResidual.PositiveDifferencePath
import PParabolic.Equation.Weak.AveragedResidual.BackwardResidual
import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.OriginalSourceResidual
import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.ShiftedTestApproximation
import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.FullProductApproximation
import PParabolic.Equation.Weak.AveragedResidual.FixedWidthResidual
import PParabolic.Existence.LocalEnergy.Weak.AveragedResidual.AveragedDifferencePath
import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.WidthLimits

import PParabolic.Equation.Weak.CarrierAdapters
import Mathlib.Tactic
/-! Comparison steps for potentials with the same source. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace PParabolic.Internal.TierC.SourceRestriction

open PParabolic.Internal.TierC

private theorem compare_inner_eq_sum_mul {n : ℕ}
    (F G : PParabolic.HilbertVec n) :
    inner ℝ F G = ∑ i, F i * G i := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

/-- For the fixed path, subtract its compact-source weak equation from the raw equation on the inner cylinder. This gives the signed residual `1_K*f - f` on smooth tests, which feeds the capped positive-part argument for the same-source comparison. (manuscript, `s:source-restriction`) -/
theorem compare_same_source_signed_residual
    {n : ℕ} (p : PParabolic.Exponent)
    (A : PParabolic.GeneralReference.ReferenceCylinder n)
    (d : PParabolic.GeneralReference.CapacityDatum n)
    (hsub : PParabolic.GeneralReference.cylinder d.toReferenceCylinder ⊆
      PParabolic.GeneralReference.cylinder A)
    (u f : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
      A.domain.carrier A.bottom A.top u G)
    (hf : MemLp f ⊤ (volume.restrict
      (PParabolic.GeneralReference.cylinder A)))
    (heq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.GeneralReference.cylinder A),
      (∫ y in PParabolic.GeneralReference.cylinder A,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) =
      ∫ y in PParabolic.GeneralReference.cylinder A, f y * φ.val y)
    (v : PParabolic.Space n × ℝ → ℝ)
    (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hVsource : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.GeneralReference.cylinder d.toReferenceCylinder),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val)
        (volume.restrict (PParabolic.GeneralReference.cylinder d.toReferenceCylinder)) ∧
      (∫ y in PParabolic.GeneralReference.cylinder d.toReferenceCylinder,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val y) =
      ∫ y in d.compactSet, f y * φ.val y) :
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.GeneralReference.cylinder d.toReferenceCylinder),
      (∀ y, 0 ≤ φ.val y) →
      ∫ y in PParabolic.GeneralReference.cylinder d.toReferenceCylinder,
        -(v y - u y) *
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
          (∑ i, (PParabolic.Equation.pFlux p (H y) i -
            PParabolic.Equation.pFlux p (G y) i) *
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) -
          (d.compactSet.indicator f y - f y) * φ.val y = 0 := by
  classical
  let U := PParabolic.GeneralReference.cylinder d.toReferenceCylinder
  let K := d.compactSet
  let Q : PParabolic.Space n × ℝ → ℝ := fun y => v y - u y
  let F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    PParabolic.Equation.pFlux p (H y) - PParabolic.Equation.pFlux p (G y)
  let R : PParabolic.Space n × ℝ → ℝ := fun y => K.indicator f y - f y
  have hKU : K ⊆ U := by
    intro y hy
    exact d.subset hy
  have hKmeas : MeasurableSet K := d.isCompact.isClosed.measurableSet
  have hCyl : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      d.domain.carrier d.bottom d.top = volume.restrict U := by
    change PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        d.domain.carrier d.bottom d.top =
      volume.restrict (PParabolic.spaceTimeCylinder d.domain.carrier d.bottom d.top)
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  intro φ hφ
  let φA : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.GeneralReference.cylinder A) :=
    ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hsub⟩
  have hweakZero (y : PParabolic.Space n × ℝ) (hy : y ∉ U) :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φA.val y = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
      p u G φA.val (fun hs => hy (φ.property.2.2 hs))
  have hsourceZero (y : PParabolic.Space n × ℝ) (hy : y ∉ U) :
      f y * φA.val y = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun hs => hy (φ.property.2.2 hs)), mul_zero]
  have hweakSetEq :
      (∫ y in PParabolic.GeneralReference.cylinder A,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φA.val y) =
      ∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φA.val y := by
    calc
      _ = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φA.val y :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (by
          intro y hy
          exact hweakZero y (fun hz => hy (hsub hz)))
      _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero hweakZero).symm
  have hsourceSetEq :
      (∫ y in PParabolic.GeneralReference.cylinder A, f y * φA.val y) =
      ∫ y in U, f y * φA.val y := by
    calc
      _ = ∫ y, f y * φA.val y :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (by
          intro y hy
          exact hsourceZero y (fun hz => hy (hsub hz)))
      _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero hsourceZero).symm
  have hrawEq :
      (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) =
      ∫ y in U, f y * φ.val y := by
    have h := heq φA
    change (∫ y in U,
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) = _
    rw [← hweakSetEq, h, hsourceSetEq]
  have hRawIntData := PParabolic.Capacity.integrable_weak_test_of_restrict_capacityDatum p A d hsub u f G hu hf φ
  have hRawInt : Integrable
      (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
      (volume.restrict U) := by
    simpa only [hCyl] using hRawIntData.2.2.1
  have hSourceInt : Integrable (fun y => f y * φ.val y)
      (volume.restrict U) := by
    simpa only [hCyl] using hRawIntData.2.2.2
  have hVInt := (hVsource φ).1
  have hVeq := (hVsource φ).2
  have hKpair : Integrable
      (fun y => K.indicator (fun z => f z * φ.val z) y)
      (volume.restrict U) := by
    have hSourceIntK : IntegrableOn (fun y => f y * φ.val y) K volume :=
      IntegrableOn.mono_set hSourceInt hKU
    exact (IntegrableOn.integrable_indicator hSourceIntK hKmeas).mono_measure
      Measure.restrict_le_self
  have hRpair : Integrable (fun y => R y * φ.val y)
      (volume.restrict U) := by
    have hpoint : (fun y => R y * φ.val y) = fun y =>
        K.indicator (fun z => f z * φ.val z) y - f y * φ.val y := by
      funext y
      by_cases hy : y ∈ K <;> simp [R, hy]
    rw [hpoint]
    exact hKpair.sub hSourceInt
  have hIndicatorIntegral :
      (∫ y in U, K.indicator (fun z => f z * φ.val z) y) =
        ∫ y in K, f y * φ.val y := by
    rw [integral_indicator hKmeas, Measure.restrict_restrict_of_subset hKU]
  have hRIntegral :
      (∫ y in U, R y * φ.val y) =
        (∫ y in K, f y * φ.val y) - ∫ y in U, f y * φ.val y := by
    have hpoint : (fun y => R y * φ.val y) = fun y =>
        K.indicator (fun z => f z * φ.val z) y - f y * φ.val y := by
      funext y
      by_cases hy : y ∈ K <;> simp [R, hy]
    calc
      _ = ∫ y in U,
          (K.indicator (fun z => f z * φ.val z) y - f y * φ.val y) :=
            integral_congr_ae (Eventually.of_forall fun y => congrFun hpoint y)
      _ = (∫ y in U, K.indicator (fun z => f z * φ.val z) y) -
          ∫ y in U, f y * φ.val y := integral_sub hKpair hSourceInt
      _ = _ := by rw [hIndicatorIntegral]
  have hWeakDiff :
      (∫ y in U,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val y -
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) =
        ∫ y in U, R y * φ.val y := by
    rw [integral_sub hVInt hRawInt, hVeq, hrawEq, hRIntegral]
  have hpoint (y : PParabolic.Space n × ℝ) :
      -(Q y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
          (∑ i, F y i *
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) -
          R y * φ.val y =
        (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val y -
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) -
          R y * φ.val y := by
    calc
      _ = -(Q y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
          inner ℝ (F y)
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y) -
          R y * φ.val y := by
        rw [← compare_inner_eq_sum_mul]
      _ = (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val y -
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) -
          R y * φ.val y := by
        dsimp [Q, F]
        rw [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, inner_sub_left]
        ring
  calc
    _ = ∫ y in U,
        (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val y -
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) -
            R y * φ.val y :=
      integral_congr_ae (Eventually.of_forall fun y => by
        simpa [Q, F, R, K] using hpoint y)
    _ = (∫ y in U,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val y -
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) -
          ∫ y in U, R y * φ.val y := integral_sub (hVInt.sub hRawInt) hRpair
    _ = 0 := by rw [hWeakDiff, hRIntegral]; ring

/-- (manuscript, `s:source-restriction`): the exact signed
residual of the same path passes to the full fixed-width backward residual.
The energy fields are the inner restrictions supplied by the raw trace and
zero-data path outputs. -/
theorem compare_same_source_backward_residual
    {n : ℕ} (p : PParabolic.Exponent)
    (A : PParabolic.GeneralReference.ReferenceCylinder n)
    (d : PParabolic.GeneralReference.CapacityDatum n)
    (hsub : PParabolic.GeneralReference.cylinder d.toReferenceCylinder ⊆
      PParabolic.GeneralReference.cylinder A)
    (u f : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
      A.domain.carrier A.bottom A.top u G)
    (hU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
      d.domain.carrier d.bottom d.top u G)
    (hf : MemLp f ⊤ (volume.restrict
      (PParabolic.GeneralReference.cylinder A)))
    (heq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.GeneralReference.cylinder A),
      (∫ y in PParabolic.GeneralReference.cylinder A,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) =
      ∫ y in PParabolic.GeneralReference.cylinder A, f y * φ.val y)
    (v : PParabolic.Space n × ℝ → ℝ)
    (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
      d.domain.carrier d.bottom d.top v H)
    (hVsource : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.GeneralReference.cylinder d.toReferenceCylinder),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val)
        (volume.restrict (PParabolic.GeneralReference.cylinder d.toReferenceCylinder)) ∧
      (∫ y in PParabolic.GeneralReference.cylinder d.toReferenceCylinder,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val y) =
      ∫ y in d.compactSet, f y * φ.val y) :
    let μ := (volume.restrict d.domain.carrier).prod (volume : Measure ℝ)
    let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension
      d.bottom d.top (fun y => v y-u y)
    let F := fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension
      d.bottom d.top (fun y => (PParabolic.Equation.pFlux p (H y)-PParabolic.Equation.pFlux p (G y)) i)
    let R := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension
      d.bottom d.top (fun y => d.compactSet.indicator f y-f y)
    ∀ (h : ℝ), 0 < h →
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule
          (PParabolic.spaceTimeCylinder d.domain.carrier (d.bottom+h) d.top),
        (∀ y, 0 ≤ φ.val y) →
        let A := fun y : PParabolic.Space n × ℝ =>
          h⁻¹ * (Q y-Q (y.1,y.2-h)) * φ.val y +
            (∑ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
              (fun t => F i (y.1,t)) y.2 *
              PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) -
            PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
              (fun t => R (y.1,t)) y.2 * φ.val y
        Integrable A μ ∧ (∫ y, A y ∂μ) ≤ 0 := by
  classical
  let D := d.domain.carrier
  let b := d.bottom
  let T := d.top
  let U := PParabolic.GeneralReference.cylinder d.toReferenceCylinder
  let Q₀ : PParabolic.Space n × ℝ → ℝ := fun y => v y-u y
  let F₀ : Fin n → PParabolic.Space n × ℝ → ℝ := fun i y =>
    (PParabolic.Equation.pFlux p (H y)-PParabolic.Equation.pFlux p (G y)) i
  let R₀ : PParabolic.Space n × ℝ → ℝ := fun y => d.compactSet.indicator f y-f y
  let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T Q₀
  let F := fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (F₀ i)
  let R := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T R₀
  let μ := (volume.restrict D).prod (volume : Measure ℝ)
  have hCyl : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict U := by
    change PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T)
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr d.domain.geometry.2.2.1.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    inferInstanceAs (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T))))
  let : IsFiniteMeasure (volume.restrict U) := by rw [← hCyl]; infer_instance
  have hQinner : MemLp Q₀ p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    dsimp [Q₀]
    exact hV.value_memLp.sub hU.value_memLp
  have hFinner : MemLp (fun y => PParabolic.Equation.pFlux p (H y)-
      PParabolic.Equation.pFlux p (G y)) p.dual.q
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    (PParabolic.Equation.Internal.memLp_pFlux p hV.gradient_memLp).sub
      (PParabolic.Equation.Internal.memLp_pFlux p hU.gradient_memLp)
  have hfin : MemLp f ⊤ (volume.restrict U) :=
    hf.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hfdual : MemLp f p.dual.q (volume.restrict U) := hfin.mono_exponent le_top
  have hKmeas : MeasurableSet d.compactSet := d.isCompact.isClosed.measurableSet
  have hRrestrict : MemLp R₀ p.dual.q (volume.restrict U) := by
    dsimp [R₀]
    exact (hfdual.indicator hKmeas.nullMeasurableSet).sub hfdual
  have hRinner : MemLp R₀ p.dual.q
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    rw [hCyl]
    exact hRrestrict
  have hQmem : MemLp Q p.q μ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp Q₀ hQinner
  have hQintegrable : Integrable Q μ := by
    change Integrable ((Set.univ ×ˢ Ioo b T).indicator Q₀) μ
    apply (integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Ioo)).mpr
    change Integrable Q₀ (μ.restrict (Set.univ ×ˢ Ioo b T))
    rw [← Measure.prod_restrict (μ := volume.restrict D) (ν := volume)
      (s := Set.univ) (t := Ioo b T), Measure.restrict_univ]
    exact hQinner.integrable p.q_one_lt.le
  have hFmem : ∀ i, MemLp (F i) p.dual.q μ := by
    intro i
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp
      (F₀ i) (hFinner.eval_piLp i)
  have hRmem : MemLp R p.dual.q μ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp R₀ hRinner
  have hresLocal : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∀ y, 0 ≤ φ.val y) →
      (∫ y, -Q₀ y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
        (∑ i, F₀ i y * PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) -
          R₀ y * φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0 := by
    intro φ hφ
    have hsigned := compare_same_source_signed_residual p A d hsub u f G hu hf heq v H hVsource φ hφ
    rw [hCyl]
    exact le_of_eq (by simpa [Q₀, F₀, R₀] using hsigned)
  have hresFull := PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.zeroExtended_forced_residual
    Q₀ F₀ R₀ hresLocal
  have hQidem : PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T Q = Q := by
    funext y
    by_cases hy : y ∈ Set.univ ×ˢ Ioo b T <;>
      simp [Q, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, hy]
  have hFidem (i : Fin n) :
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (F i) = F i := by
    funext y
    by_cases hy : y ∈ Set.univ ×ˢ Ioo b T <;>
      simp [F, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, hy]
  have hRidem : PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T R = R := by
    funext y
    by_cases hy : y ∈ Set.univ ×ˢ Ioo b T <;>
      simp [R, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, hy]
  intro μ' Q' F' R' h hh φ hφ
  have hback := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.backwardDifference_forced_residual
    p Q F R hQmem hQintegrable hFmem hRmem hresFull hh φ hφ
  simpa only [Q, F, R, hQidem, hFidem, hRidem] using hback

private theorem compare_same_path
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (A : PParabolic.GeneralReference.ReferenceCylinder n)
    (d : PParabolic.GeneralReference.CapacityDatum n)
    (hsub : PParabolic.GeneralReference.cylinder d.toReferenceCylinder ⊆
      PParabolic.GeneralReference.cylinder A)
    (u f : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
      A.domain.carrier A.bottom A.top u G)
    (hf : MemLp f ⊤ (volume.restrict
      (PParabolic.GeneralReference.cylinder A)))
    (hf0 : ∀ᵐ y ∂volume.restrict
      (PParabolic.GeneralReference.cylinder A), 0 ≤ f y)
    (hub : ∀ᵐ y ∂volume.restrict
      (PParabolic.GeneralReference.cylinder A), 0 ≤ u y ∧ u y ≤ d.height)
    (heq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.GeneralReference.cylinder A),
      (∫ y in PParabolic.GeneralReference.cylinder A,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) =
      ∫ y in PParabolic.GeneralReference.cylinder A, f y * φ.val y)
    (v : PParabolic.Space n × ℝ → ℝ)
    (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (P : PParabolic.FunctionSpaces.Evolution.HPath
      d.domain.carrier d.bottom d.top)
    (z : PParabolic.FunctionSpaces.Evolution.Time d.bottom d.top →
      PParabolic.FunctionSpaces.DirichletSpace hn p d.domain.geometry.1
        d.domain.geometry.2.2.1)
    (hV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
      d.domain.carrier d.bottom d.top v H)
    (hV0 : ∀ᵐ y ∂volume.restrict
      (PParabolic.GeneralReference.cylinder d.toReferenceCylinder), 0 ≤ v y)
    (hP0 : P (PParabolic.FunctionSpaces.Evolution.initialTime d.bottom_lt_top) = 0)
    (hz : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure d.bottom d.top,
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
        (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hp) (z t) =
      P.interior t)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure d.bottom d.top,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.domain.carrier]
        P.interior t ∧
      (fun x => H (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.domain.carrier]
        (z t).gradientLp)
    (hVsource : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.GeneralReference.cylinder d.toReferenceCylinder),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val)
        (volume.restrict (PParabolic.GeneralReference.cylinder d.toReferenceCylinder)) ∧
      (∫ y in PParabolic.GeneralReference.cylinder d.toReferenceCylinder,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val y) =
      ∫ y in d.compactSet, f y * φ.val y) :
    ∀ᵐ y ∂volume.restrict
      (PParabolic.GeneralReference.cylinder d.toReferenceCylinder),
      v y ≤ u y ∧ u y ≤ d.height := by
  classical
  let D := d.domain.carrier
  let b := d.bottom
  let T := d.top
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let hpE := PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hp
  have ho : IsOpen D := d.domain.geometry.1
  have hb : Bornology.IsBounded D := d.domain.geometry.2.2.1
  have hbt : b < T := d.bottom_lt_top
  have hμvol : μ = volume.restrict
      (PParabolic.GeneralReference.cylinder d.toReferenceCylinder) := by
    dsimp [μ,D,b,T,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      PParabolic.GeneralReference.cylinder,PParabolic.spaceTimeCylinder]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T))))
  have hDsub : D ⊆ A.domain.carrier := by
    intro x hx
    have hmid : (b+T)/2 ∈ Ioo b T := by constructor <;> linarith only [hbt]
    exact (hsub (show (x,(b+T)/2) ∈
      PParabolic.GeneralReference.cylinder d.toReferenceCylinder from ⟨hx,hmid⟩)).1
  have htime : Ioo b T ⊆ Ioo A.bottom A.top := by
    obtain ⟨x,hx⟩ := d.domain.geometry.2.1.nonempty
    intro t ht
    exact (hsub (show (x,t) ∈
      PParabolic.GeneralReference.cylinder d.toReferenceCylinder from ⟨hx,ht⟩)).2
  have hU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u G :=
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict
      (h := hu) hDsub htime
  have hbounds := PParabolic.Capacity.ae_height_bounds_on_subcylinder A d hsub u hub
  have hu0 : ∀ᵐ y ∂μ, 0 ≤ u y := by
    rw [hμvol]
    exact hbounds.mono fun y hy => hy.1
  have hv0 : ∀ᵐ y ∂μ, 0 ≤ v y := by rw [hμvol]; exact hV0
  have hu0s := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr hu0)
  have hv0s := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr hv0)
  obtain ⟨zuRaw,hzuRaw,hzuRawsec⟩ :=
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile ho hb hU
  let zu := fun t : PParabolic.FunctionSpaces.Evolution.Time b T => zuRaw t.val
  have hzusec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((zu t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D] (fun x => u (x,t.val)) ∧
      ((zu t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D] (fun x => G (x,t.val)) := by
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hzuRawsec
  have huzero : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (zu t).val.fst x := by
    filter_upwards [hzusec,hu0s] with t ht hu0t
    filter_upwards [ht.1,hu0t] with x hx hpos
    rw [hx]
    exact hpos
  have hzvsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => v (x,t.val)) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D] (z t).scalarLp ∧
      (fun x => H (x,t.val)) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D] (z t).gradientLp := by
    filter_upwards [hshare,hz] with t ht hzt
    exact ⟨ht.1.trans ((Lp.ext_iff.mp hzt).symm.trans
      ((z t).toValueLp_ae hpE)),ht.2⟩
  let Q := fun y => v y-u y
  let GQ := fun y => H y-G y
  let F := fun y => PParabolic.Equation.pFlux p (H y)-
    PParabolic.Equation.pFlux p (G y)
  let R := fun y => d.compactSet.indicator f y-f y
  have hQE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Q GQ :=
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.sub_value_gradient
      (hU := hV) ho hb hU
  obtain ⟨w,hwsec⟩ :=
    PParabolic.Existence.Internal.LocalEnergy.Weak.Testing.exists_original_difference_positive_path
      hV hU z zu hzvsec hzusec huzero
  have hF : MemLp F p.dual.q μ :=
    (PParabolic.Equation.Internal.memLp_pFlux p hV.gradient_memLp).sub
      (PParabolic.Equation.Internal.memLp_pFlux p hU.gradient_memLp)
  have hfinner : MemLp f ⊤ μ := by
    rw [hμvol]
    exact hf.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hR : MemLp R p.dual.q μ :=
    ((hfinner.indicator d.isCompact.measurableSet.nullMeasurableSet).sub hfinner).mono_exponent le_top
  have hback := compare_same_source_backward_residual p A d hsub u f G
    hu hU hf heq v H hV hVsource
  have hdist := PParabolic.Comparison.Energy.signedCapDistribution_of_backward_residual hn p ho hb hbt
    zero_lt_one Q GQ F R hQE hF hR w hwsec hback
  have hdom : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        max (Q (x,t.val)) 0 ≤ P.interior t x := by
    filter_upwards [hu0s,hv0s,hshare] with t hut hvt hst
    filter_upwards [hut,hvt,hst.1] with x hux hvx hvP
    change max (v (x,t.val)-u (x,t.val)) 0 ≤ P.interior t x
    rw [← hvP]
    exact max_le (sub_le_self _ hux) hvx
  have hbottom := PParabolic.Equation.LocalEnergy.Weak.bottomCapAverage_of_zero_initial_path p D hb hbt zero_lt_one
    Q GQ hQE P hP0 hdom
  have hR0 : ∀ᵐ y ∂μ, R y ≤ 0 := by
    rw [hμvol]
    exact PParabolic.Capacity.indicator_source_residual_nonpos A d hsub f hf0
  have hflux0 : ∀ᵐ y ∂μ,
      0 ≤ inner ℝ (F y) (if 0 < Q y ∧ Q y < 1 then GQ y else 0) := by
    apply Eventually.of_forall
    intro y
    split_ifs
    · exact PParabolic.Equation.Internal.pFlux_monotone p (H y) (G y)
    · simp only [inner_zero_right,le_refl]
  have horder := PParabolic.Equation.LocalEnergy.Weak.ae_nonpos_of_signedCapDistribution D hbt zero_lt_one
    Q GQ F R hdist hbottom hR0 hflux0
  change ∀ᵐ y ∂μ, Q y ≤ 0 at horder
  rw [hμvol] at horder
  filter_upwards [horder,hbounds] with y hy hbnd
  exact ⟨sub_nonpos.mp hy,hbnd.2⟩

/-- (manuscript, `s:source-restriction`): retain the one
zero-data producer family and its global representatives, and append the
same-path almost-everywhere comparison on the inner cylinder. -/
theorem compare_same_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (A : PParabolic.GeneralReference.ReferenceCylinder n)
    (d : PParabolic.GeneralReference.CapacityDatum n)
    (hsub : PParabolic.GeneralReference.cylinder d.toReferenceCylinder ⊆
      PParabolic.GeneralReference.cylinder A)
    (u f : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
      A.domain.carrier A.bottom A.top u G)
    (hf : MemLp f ⊤ (volume.restrict
      (PParabolic.GeneralReference.cylinder A)))
    (hf0 : ∀ᵐ y ∂volume.restrict
      (PParabolic.GeneralReference.cylinder A), 0 ≤ f y)
    (hub : ∀ᵐ y ∂volume.restrict
      (PParabolic.GeneralReference.cylinder A), 0 ≤ u y ∧ u y ≤ d.height)
    (heq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.GeneralReference.cylinder A),
      (∫ y in PParabolic.GeneralReference.cylinder A,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) =
      ∫ y in PParabolic.GeneralReference.cylinder A, f y * φ.val y) :
    ∃ (P : ∀ T : ℝ, d.bottom < T →
          PParabolic.FunctionSpaces.Evolution.HPath d.domain.carrier d.bottom T)
      (z : ∀ (T : ℝ) (_hT : d.bottom < T),
          PParabolic.FunctionSpaces.Evolution.Time d.bottom T →
          PParabolic.FunctionSpaces.DirichletSpace hn p d.domain.geometry.1
            d.domain.geometry.2.2.1)
      (δ : ∀ (T : ℝ) (_hT : d.bottom < T),
          PParabolic.FunctionSpaces.Evolution.Time d.bottom T →
          PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
            d.domain.geometry.1 d.domain.geometry.2.2.1)
      (V : ∀ (T : ℝ) (_hT : d.bottom < T), PParabolic.Space n × ℝ → ℝ)
      (H : ∀ (T : ℝ) (_hT : d.bottom < T),
          PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (v : PParabolic.Space n × ℝ → ℝ)
      (gradV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ (T : ℝ) (hT : d.bottom < T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
          d.domain.geometry.1 d.domain.geometry.2.2.1
          (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hp)
          hT 0 (fun x t _ =>
            _root_.PParabolic.Capacity.sourceDensityVersion A d.compactSet f hf
              (x,t.val)) (P T hT)) ∧
      (∀ (T : ℝ) (hT : d.bottom < T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p
          d.domain.geometry.1 d.domain.geometry.2.2.1
          (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hp)
          (fun x t _ =>
            _root_.PParabolic.Capacity.sourceDensityVersion A d.compactSet f hf
              (x,t.val))
          (P T hT) (z T hT) (δ T hT)) ∧
      (∀ (T : ℝ) (hT : d.bottom < T),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
          d.domain.carrier d.bottom T (V T hT) (H T hT)) ∧
      (∀ (T : ℝ) (hT : d.bottom < T),
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure d.bottom T,
          (fun x => V T hT (x,t.val)) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure d.domain.carrier]
            (P T hT).interior t ∧
          (fun x => H T hT (x,t.val)) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure d.domain.carrier]
            ((z T hT t).gradientLp :
              PParabolic.Space n → PParabolic.HilbertVec n)) ∧
      (∀ (T₁ : ℝ) (h₁ : d.bottom < T₁) (T₂ : ℝ) (h₂ : d.bottom < T₂)
        (t : ℝ) (htb : d.bottom ≤ t) (ht₁ : t ≤ T₁) (ht₂ : t ≤ T₂),
        P T₁ h₁ ⟨t,htb,ht₁⟩ = P T₂ h₂ ⟨t,htb,ht₂⟩) ∧
      AEStronglyMeasurable v (volume.restrict
        (d.domain.carrier ×ˢ Ioi d.bottom)) ∧
      (∀ (T : ℝ) (hT : d.bottom < T),
        v =ᵐ[volume.restrict
          (PParabolic.spaceTimeCylinder d.domain.carrier d.bottom T)] V T hT) ∧
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
        (d.domain.carrier ×ˢ Ioi d.bottom) v ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
        (d.domain.carrier ×ˢ Ioi d.bottom) v gradV ∧
      (∀ (T : ℝ) (hT : d.bottom < T),
        gradV =ᵐ[volume.restrict
          (PParabolic.spaceTimeCylinder d.domain.carrier d.bottom T)] H T hT) ∧
      (∀ (T : ℝ) (_hT : d.bottom < T),
        ∀ᵐ y ∂volume.restrict
          (PParabolic.spaceTimeCylinder d.domain.carrier d.bottom T), 0 ≤ v y) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule
          (PParabolic.GeneralReference.cylinder d.toReferenceCylinder),
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v gradV φ.val)
          (volume.restrict
            (PParabolic.GeneralReference.cylinder d.toReferenceCylinder)) ∧
        (∫ y in PParabolic.GeneralReference.cylinder d.toReferenceCylinder,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v gradV φ.val y) =
          ∫ y in d.compactSet, f y * φ.val y) ∧
      ∀ᵐ y ∂volume.restrict
        (PParabolic.GeneralReference.cylinder d.toReferenceCylinder),
        v y ≤ u y ∧ u y ≤ d.height := by
  classical
  obtain ⟨P,z,δ,V,H,v,gradV,hsolution,hwitness,hEnergy,hSections,
      hcompatible,hvm,hVeq,hlocal,hcoherent,hGradEq,hvpos,hsource⟩ :=
    PParabolic.Internal.TierC.SourceRestriction.zero_data_paths hn p hp A d hsub u f G hu hf hf0 hub heq
  let D := d.domain.carrier
  let b := d.bottom
  let T := d.top
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  have hμvol : μ = volume.restrict
      (PParabolic.GeneralReference.cylinder d.toReferenceCylinder) := by
    dsimp [μ,D,b,T,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      PParabolic.GeneralReference.cylinder,PParabolic.spaceTimeCylinder]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  have hvrep : v =ᵐ[μ] V T d.bottom_lt_top := by
    rw [hμvol]
    exact hVeq T d.bottom_lt_top
  have hgrep : gradV =ᵐ[μ] H T d.bottom_lt_top := by
    rw [hμvol]
    exact hGradEq T d.bottom_lt_top
  have hVenergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v gradV :=
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
      (hEnergy T d.bottom_lt_top) hvrep.symm hgrep.symm
  have hvsections :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections
      (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr hvrep)
  have hgsections :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections
      (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr hgrep)
  have hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (P T d.bottom_lt_top).interior t ∧
      (fun x => gradV (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (z T d.bottom_lt_top t).gradientLp := by
    filter_upwards [hvsections,hgsections,hSections T d.bottom_lt_top] with t hv hg hfinite
    have hv' : (fun x => v (x,t.val)) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => V T d.bottom_lt_top (x,t.val)) := by
      filter_upwards [hv] with x hx
      simpa using hx
    have hg' : (fun x => gradV (x,t.val)) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => H T d.bottom_lt_top (x,t.val)) := by
      filter_upwards [hg] with x hx
      simpa using hx
    exact ⟨hv'.trans hfinite.1,hg'.trans hfinite.2⟩
  have hcomparison := compare_same_path hn p hp A d hsub u f G hu hf hf0 hub heq
    v gradV (P T d.bottom_lt_top) (z T d.bottom_lt_top) hVenergy
    (by simpa [D,b,T,PParabolic.GeneralReference.cylinder] using
      hvpos T d.bottom_lt_top)
    (hsolution T d.bottom_lt_top).1
    ((hwitness T d.bottom_lt_top).2.2.1) hshare hsource
  refine ⟨P,z,δ,V,H,v,gradV,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hcomparison⟩
  · exact hsolution
  · exact hwitness
  · exact hEnergy
  · exact hSections
  · exact hcompatible
  · exact hvm
  · exact hVeq
  · exact hlocal
  · exact hcoherent
  · exact hGradEq
  · exact hvpos
  · exact hsource

end PParabolic.Internal.TierC.SourceRestriction

end
