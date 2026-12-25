/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.LpDuality.InnerPairing
public import PParabolic.Analysis.EssentialLowerLimit
public import PParabolic.Analysis.SmoothApproximation.RangePreservingMollifier
public import PParabolic.Analysis.MovingTimeAverages
public import PParabolic.Analysis.SmoothCompactApproximation
public import PParabolic.Analysis.LpSections
public import PParabolic.Analysis.TestFunctions.SmoothTest
public import PParabolic.Analysis.EnergyDiagonal
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Analysis.LipschitzBoundary
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Seminorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Sequences
namespace Wiener
end Wiener

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener

theorem _root_.PParabolic.Analysis.Internal.mixed_memLp_locallyIntegrableOn {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    (hU : IsOpen U) {q : ℝ≥0∞} (hq : 1 ≤ q) {f : PParabolic.Space n × ℝ → ℝ}
    (hf : MemLp f q (volume.restrict U)) : LocallyIntegrableOn f U volume := by
  have hh := (hf.locallyIntegrable hq).locallyIntegrableOn U
  have hmeasure : volume.restrict U ≤ (volume.restrict U).restrict U := by
    rw [Measure.restrict_restrict hU.measurableSet]
    simp
  exact hh.mono_measure' hmeasure

theorem _root_.PParabolic.Analysis.Internal.weak_directional_derivative_zero_off_closed {n : ℕ}
    {U K : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U) (hK : IsClosed K)
    {f d : PParabolic.Space n × ℝ → ℝ} (w : PParabolic.Space n × ℝ)
    (hfK : ∀ᵐ z ∂volume.restrict U, z ∉ K → f z = 0)
    (hdloc : LocallyIntegrableOn d U volume)
    (hw : ∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ z, f z * fderiv ℝ φ z w ∂volume.restrict U) =
        -(∫ z, d z * φ z ∂volume.restrict U)) :
    ∀ᵐ z ∂volume.restrict U, z ∉ K → d z = 0 := by
  have hV : IsOpen (U \ K) := hU.sdiff hK
  have hd0 : ∀ᵐ z ∂volume, z ∈ U \ K → d z = 0 := by
    apply hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hdloc.mono_set sdiff_subset)
    intro φ hφ hc hs
    have hsU : tsupport φ ⊆ U := hs.trans sdiff_subset
    have hl : (∫ z, f z*fderiv ℝ φ z w ∂volume.restrict U) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hfK] with z hz
      change f z * fderiv ℝ φ z w = 0
      by_cases hzK : z ∈ K
      · have hzS : z ∉ tsupport φ := fun hh => (hs hh).2 hzK
        rw [fderiv_of_notMem_tsupport ℝ hzS,zero_apply,mul_zero]
      · rw [hz hzK,zero_mul]
    have he := hw φ hφ hc hsU
    rw [hl] at he
    have hr : (∫ z, d z*φ z ∂volume.restrict U) = 0 := by linarith only [he]
    have hout : ∀ z, z ∉ U → φ z*d z = 0 := by
      intro z hz
      rw [image_eq_zero_of_notMem_tsupport (fun hh => hz (hsU hh)),zero_mul]
    rw [show (fun z => φ z • d z) = (fun z => φ z*d z) by rfl,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
    simpa only [mul_comm] using hr
  rw [ae_restrict_iff' hU.measurableSet]
  filter_upwards [hd0] with z hz hzU hzK
  exact hz ⟨hzU,hzK⟩

private theorem weak_directional_derivative_zero_off_compact {n : ℕ}
    {U K : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U) (hK : IsCompact K)
    {f d : PParabolic.Space n × ℝ → ℝ} (w : PParabolic.Space n × ℝ)
    (hfK : ∀ᵐ z ∂volume.restrict U, z ∉ K → f z = 0)
    (hdloc : LocallyIntegrableOn d U volume)
    (hw : ∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ z, f z * fderiv ℝ φ z w ∂volume.restrict U) =
        -(∫ z, d z * φ z ∂volume.restrict U)) :
    ∀ᵐ z ∂volume.restrict U, z ∉ K → d z = 0 := by
  have hV : IsOpen (U \ K) := hU.sdiff hK.isClosed
  have hd0 : ∀ᵐ z ∂volume, z ∈ U \ K → d z = 0 := by
    apply hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hdloc.mono_set sdiff_subset)
    intro φ hφ hc hs
    have hsU : tsupport φ ⊆ U := hs.trans sdiff_subset
    have hl : (∫ z, f z*fderiv ℝ φ z w ∂volume.restrict U) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hfK] with z hz
      change f z * fderiv ℝ φ z w = 0
      by_cases hzK : z ∈ K
      · have hzS : z ∉ tsupport φ := fun hh => (hs hh).2 hzK
        rw [fderiv_of_notMem_tsupport ℝ hzS,zero_apply,mul_zero]
      · rw [hz hzK,zero_mul]
    have he := hw φ hφ hc hsU
    rw [hl] at he
    have hr : (∫ z, d z*φ z ∂volume.restrict U) = 0 := by linarith only [he]
    have hout : ∀ z, z ∉ U → φ z*d z = 0 := by
      intro z hz
      rw [image_eq_zero_of_notMem_tsupport (fun hh => hz (hsU hh)),zero_mul]
    rw [show (fun z => φ z • d z) = (fun z => φ z*d z) by rfl,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
    simpa only [mul_comm] using hr
  rw [ae_restrict_iff' hU.measurableSet]
  filter_upwards [hd0] with z hz hzU hzK
  exact hz ⟨hzU,hzK⟩

private theorem mixed_distributional_identity_restrict {n : ℕ}
    {U V : Set (PParabolic.Space n × ℝ)} (hVU : V ⊆ U)
    {f d : PParabolic.Space n × ℝ → ℝ} (w : PParabolic.Space n × ℝ)
    (hw : ∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ z, f z * fderiv ℝ φ z w ∂volume.restrict U) =
        -(∫ z, d z * φ z ∂volume.restrict U)) :
    ∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ V →
      (∫ z, f z * fderiv ℝ φ z w ∂volume.restrict V) =
        -(∫ z, d z * φ z ∂volume.restrict V) := by
  intro φ hφ hc hs
  have hsU := hs.trans hVU
  have hL (A : Set (PParabolic.Space n × ℝ)) (hA : tsupport φ ⊆ A) :
      (∫ z, f z * fderiv ℝ φ z w ∂volume.restrict A) =
        ∫ z, f z * fderiv ℝ φ z w := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hz (hA h)),zero_apply,mul_zero]
  have hR (A : Set (PParabolic.Space n × ℝ)) (hA : tsupport φ ⊆ A) :
      (∫ z, d z * φ z ∂volume.restrict A) = ∫ z, d z * φ z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hA h)),mul_zero]
  have he := hw φ hφ hc hsU
  rw [hL U hsU,hR U hsU] at he
  rw [hL V hs,hR V hs]
  exact he

theorem _root_.PParabolic.Analysis.Internal.eLpNorm_restrict_eq_of_ae_zero_off {α E : Type*}
    [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {U V : Set α} (hV : MeasurableSet V) (hVU : V ⊆ U)
    {f : α → E} (q : ℝ≥0∞)
    (hf : ∀ᵐ x ∂μ.restrict U, x ∉ V → f x = 0) :
    eLpNorm f q (μ.restrict U) = eLpNorm f q (μ.restrict V) := by
  have he : V.indicator f =ᵐ[μ.restrict U] f := by
    filter_upwards [hf] with x hx
    by_cases h : x ∈ V
    · exact indicator_of_mem h f
    · rw [indicator_of_notMem h, hx h]
  calc
    _ = eLpNorm (V.indicator f) q (μ.restrict U) := (eLpNorm_congr_ae he).symm
    _ = eLpNorm f q ((μ.restrict U).restrict V) :=
      eLpNorm_indicator_eq_eLpNorm_restrict hV.nullMeasurableSet
    _ = _ := by rw [Measure.restrict_restrict_of_subset hVU]

theorem _root_.PParabolic.Analysis.Internal.tendsto_eLpNorm_sub_of_diagonal_error {α E : Type*}
    [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {q : ℝ≥0∞} (hq : 1 ≤ q) {v u : ℕ → α → E} {f : α → E}
    {ε : ℕ → ℝ≥0∞} (hε : Tendsto ε atTop (𝓝 0))
    (hvu : ∀ k, AEStronglyMeasurable (fun x => v k x-u k x) μ)
    (huf : ∀ k, AEStronglyMeasurable (fun x => u k x-f x) μ)
    (hbound : ∀ k, eLpNorm (fun x => v k x-u k x) q μ ≤ ε k)
    (hu : Tendsto (fun k => eLpNorm (fun x => u k x-f x) q μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => v k x-f x) q μ) atTop (𝓝 0) := by
  have hlim : Tendsto (fun k => ε k + eLpNorm (fun x => u k x-f x) q μ)
      atTop (𝓝 0) := by simpa using hε.add hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le)
  intro k
  calc
    _ = eLpNorm ((fun x => v k x-u k x) + (fun x => u k x-f x)) q μ := by
      apply congrArg (fun r : α → E => eLpNorm r q μ)
      funext x
      exact (sub_add_sub_cancel (v k x) (u k x) (f x)).symm
    _ ≤ eLpNorm (fun x => v k x-u k x) q μ + eLpNorm (fun x => u k x-f x) q μ :=
      eLpNorm_add_le hq
    _ ≤ _ := add_le_add (hbound k) le_rfl

end Wiener
end
