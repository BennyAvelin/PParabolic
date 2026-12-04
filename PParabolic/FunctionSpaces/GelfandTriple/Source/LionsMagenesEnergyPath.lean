/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.SourceGraph
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.WidthFamily
public import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.SmoothEnergy
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.FunctionSpaces.TimeDependent.RealTimeReflection
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandSmoothApproximation
import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.CanonicalDual
import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.EnergyLimit
import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.Smoothing
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

/-! The abstract Lions--Magenes energy path used for the source graph triple. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff Convolution
open Wiener.Evolution ContinuousLinearMap
namespace Wiener.Resolutivity.Obstacle
private def sourceA3UnitKernel (t : ℝ) : ℝ := 2 * PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨1, by norm_num⟩ (2*t)
private def sourceA3Kernel (e : {r : ℝ // 0 < r}) (t : ℝ) : ℝ := e.val⁻¹ * sourceA3UnitKernel (e.val⁻¹*t)

private theorem sourceA3UnitKernel_support (t : ℝ) (ht : t ∈ Function.support sourceA3UnitKernel) : t ∈ Ioo (-1/2 : ℝ) (1/2 : ℝ) := by
  change sourceA3UnitKernel t ≠ 0 at ht
  have hk : 2*t ∈ Function.support (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨1, by norm_num⟩) := by
    change PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨1, by norm_num⟩ (2*t) ≠ 0
    intro h
    apply ht
    simp [sourceA3UnitKernel,h]
  rw [PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel] at hk
  have hk : -1 < 2*t ∧ 2*t < 1 := by simpa using hk
  exact ⟨by linarith, by linarith⟩

private theorem sourceA3Kernel_support (e : {r : ℝ // 0 < r}) (t : ℝ) (ht : t ∈ Function.support (sourceA3Kernel e)) : t ∈ Ioo (-e.val/2) (e.val/2) := by
  change sourceA3Kernel e t ≠ 0 at ht
  have hr : e.val⁻¹ * t ∈ Function.support sourceA3UnitKernel := by
    change sourceA3UnitKernel (e.val⁻¹*t) ≠ 0
    intro h
    apply ht
    simp [sourceA3Kernel,h]
  have hs := sourceA3UnitKernel_support (e.val⁻¹*t) hr
  have heq : e.val * (e.val⁻¹*t) = t := by
    calc
      e.val * (e.val⁻¹*t) = (e.val * e.val⁻¹) * t := by ring
      _ = t := by rw [mul_inv_cancel₀ e.property.ne', one_mul]
  constructor
  · have hh := mul_lt_mul_of_pos_left hs.1 e.property
    rw [heq] at hh
    linarith
  · have hh := mul_lt_mul_of_pos_left hs.2 e.property
    rw [heq] at hh
    linarith

private theorem sourceA3_integral_eq_interval_of_tsupport {k : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hs : tsupport k ⊆ Icc a b) :
    (∫ x, k x) = ∫ x in a..b, k x := by
  have hz : ∀ x ∉ Icc a b, k x = 0 := by
    intro x hx
    have hnot : x ∉ Function.support k := by
      intro hmem
      exact hx (hs (subset_closure hmem))
    have hzero : k x = 0 := by
      by_contra hne
      exact hnot (Function.mem_support.mpr hne)
    exact hzero
  calc
    (∫ x, k x) = ∫ x in Icc a b, k x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ = ∫ x in Ioc a b, k x := integral_Icc_eq_integral_Ioc
    _ = ∫ x in a..b, k x := (intervalIntegral.integral_of_le hab).symm


private theorem sourceA3Kernel_scaling (e : {r : ℝ // 0 < r}) (t : ℝ) :
    sourceA3Kernel e t = e.val⁻¹ * sourceA3UnitKernel (t/e.val) := by
  dsimp [sourceA3Kernel]
  congr 1
  rw [div_eq_mul_inv]
  ring_nf

private theorem sourceA3UnitKernel_integral : (∫ t, sourceA3UnitKernel t) = 1 := by
  have hsupport : tsupport sourceA3UnitKernel ⊆ Icc (-1/2 : ℝ) (1/2 : ℝ) := by
    apply closure_minimal ?_ isClosed_Icc
    intro t ht
    exact Icc_subset_Icc (by norm_num) (by norm_num) (Ioo_subset_Icc_self (sourceA3UnitKernel_support t ht))
  rw [sourceA3_integral_eq_interval_of_tsupport (by norm_num) hsupport]
  simp only [sourceA3UnitKernel]
  have hkernel : (∫ x in (-1 : ℝ)..1, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨1, by norm_num⟩ x) = 1 := by
    have hs : tsupport (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨1, by norm_num⟩) ⊆ Icc (-1 : ℝ) 1 := by
      apply closure_minimal ?_ isClosed_Icc
      rw [PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel]
      exact Ioo_subset_Icc_self
    rw [← sourceA3_integral_eq_interval_of_tsupport (by norm_num) hs]
    exact PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel ⟨1, by norm_num⟩
  rw [show (∫ x in (-1/2 : ℝ)..(1/2), 2*PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨1, by norm_num⟩ (2*x)) =
      2 * ∫ x in (-1/2 : ℝ)..(1/2),PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨1, by norm_num⟩ (2*x) by rw [intervalIntegral.integral_const_mul]]
  have hcomp' : (∫ x in (-1/2 : ℝ)..(1/2), PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨1, by norm_num⟩ (2*x)) =
      (2:ℝ)⁻¹ * ∫ x in (-1:ℝ)..1, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨1, by norm_num⟩ x := by
    rw [intervalIntegral.integral_comp_mul_left (f := PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨1, by norm_num⟩) (a := (-1/2 : ℝ)) (b := (1/2 : ℝ)) (c := (2 : ℝ)) (by norm_num)]
    norm_num [smul_eq_mul]
  rw [hcomp']
  norm_num [hkernel]


private theorem integral_sourceA3Kernel (e : {r : ℝ // 0 < r}) : (∫ t, sourceA3Kernel e t) = 1 := by
  have hs : tsupport (sourceA3Kernel e) ⊆ Icc (-e.val/2) (e.val/2) := by
    apply closure_minimal ?_ isClosed_Icc
    intro t ht
    exact Ioo_subset_Icc_self (sourceA3Kernel_support e t ht)
  rw [sourceA3_integral_eq_interval_of_tsupport (by linarith [e.property]) hs]
  unfold sourceA3Kernel
  rw [intervalIntegral.integral_const_mul]
  have hcomp' : (∫ x in (-e.val/2)..(e.val/2), sourceA3UnitKernel (e.val⁻¹*x)) =
      e.val * ∫ x in (-1/2:ℝ)..(1/2), sourceA3UnitKernel x := by
    rw [intervalIntegral.integral_comp_mul_left
      (f := sourceA3UnitKernel) (a := -e.val/2) (b := e.val/2)
      (c := e.val⁻¹) (inv_ne_zero e.property.ne')]
    have ha : e.val⁻¹ * (-e.val/2) = (-1/2 : ℝ) := by
      field_simp [e.property.ne']
    have hb : e.val⁻¹ * (e.val/2) = (1/2 : ℝ) := by
      field_simp [e.property.ne']
    rw [ha,hb]
    simp [smul_eq_mul]
  have hrhoHalf : (∫ x in (-1/2:ℝ)..(1/2), sourceA3UnitKernel x) = 1 := by
    calc
      _ = ∫ x, sourceA3UnitKernel x :=
        (sourceA3_integral_eq_interval_of_tsupport (by norm_num) (by
          apply closure_minimal ?_ isClosed_Icc
          intro t ht
          exact Ioo_subset_Icc_self (sourceA3UnitKernel_support t ht))).symm
      _ = 1 := sourceA3UnitKernel_integral
  rw [hcomp', hrhoHalf]
  field_simp [e.property.ne']

private def sourceA3UnitKernel_source_spec : Prop :=
    ContDiff ℝ (⊤ : ℕ∞) sourceA3UnitKernel ∧
    HasCompactSupport sourceA3UnitKernel ∧
    tsupport sourceA3UnitKernel ⊆ Ioo (-1 : ℝ) 1 ∧
    (∀ t, 0 ≤ sourceA3UnitKernel t) ∧
    (∫ t, sourceA3UnitKernel t) = 1

private theorem sourceA3UnitKernel_source_spec_proof : sourceA3UnitKernel_source_spec := by
  have hcont : ContDiff ℝ (⊤ : ℕ∞) sourceA3UnitKernel := by
    unfold sourceA3UnitKernel
    exact contDiff_const.mul ((PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel ⟨1, by norm_num⟩).comp
      (contDiff_const.mul contDiff_id))
  have hsupport : tsupport sourceA3UnitKernel ⊆ Icc (-1/2 : ℝ) (1/2 : ℝ) := by
    apply closure_minimal ?_ isClosed_Icc
    intro t ht
    exact Ioo_subset_Icc_self (sourceA3UnitKernel_support t ht)
  have hcompact : HasCompactSupport sourceA3UnitKernel := by
    apply IsCompact.of_isClosed_subset isCompact_Icc isClosed_closure
    exact closure_minimal (by
      intro t ht
      exact Ioo_subset_Icc_self (sourceA3UnitKernel_support t ht)) isClosed_Icc
  have hnonneg (t : ℝ) : 0 ≤ sourceA3UnitKernel t := by
    unfold sourceA3UnitKernel
    exact mul_nonneg (by norm_num)
      (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg ⟨1, by norm_num⟩ (2*t))
  exact ⟨hcont, hcompact, hsupport.trans (Icc_subset_Ioo (by norm_num) (by norm_num)),
    hnonneg, sourceA3UnitKernel_integral⟩

private theorem contDiff_sourceA3Kernel (e : {r : ℝ // 0 < r}) :
    ContDiff ℝ (⊤ : ℕ∞) (sourceA3Kernel e) := by
  have hρ := sourceA3UnitKernel_source_spec_proof.1
  unfold sourceA3Kernel
  exact contDiff_const.mul (hρ.comp (contDiff_const.mul contDiff_id))

private theorem sourceA3Kernel_nonneg (e : {r : ℝ // 0 < r}) (t : ℝ) :
    0 ≤ sourceA3Kernel e t := by
  unfold sourceA3Kernel
  exact mul_nonneg (inv_nonneg.mpr e.property.le)
    (sourceA3UnitKernel_source_spec_proof.2.2.2.1 _)

private theorem support_sourceA3Kernel (e : {r : ℝ // 0 < r}) :
    Function.support (sourceA3Kernel e) ⊆ Ioo (-e.val/2) (e.val/2) :=
  fun t ht => sourceA3Kernel_support e t ht

private theorem hasCompactSupport_sourceA3Kernel (e : {r : ℝ // 0 < r}) :
    HasCompactSupport (sourceA3Kernel e) := by
  apply IsCompact.of_isClosed_subset isCompact_Icc isClosed_closure
  exact closure_minimal ((support_sourceA3Kernel e).trans Ioo_subset_Icc_self) isClosed_Icc

private theorem sourceA3Kernel_tsupport (e : {r : ℝ // 0 < r}) :
    tsupport (sourceA3Kernel e) ⊆ Icc (-e.val/2) (e.val/2) := by
  apply closure_minimal ((support_sourceA3Kernel e).trans Ioo_subset_Icc_self) isClosed_Icc

private theorem sourceA3Kernel_properties (e : {r : ℝ // 0 < r}) :
    ContDiff ℝ (⊤ : ℕ∞) (sourceA3Kernel e) ∧
    HasCompactSupport (sourceA3Kernel e) ∧
    (∀ t, 0 ≤ sourceA3Kernel e t) ∧
    (∫ t, sourceA3Kernel e t) = 1 ∧
    tsupport (sourceA3Kernel e) ⊆ Icc (-e.val) e.val := by
  exact ⟨contDiff_sourceA3Kernel e, hasCompactSupport_sourceA3Kernel e,
    sourceA3Kernel_nonneg e, integral_sourceA3Kernel e,
    (sourceA3Kernel_tsupport e).trans (by
      intro t ht
      rcases ht with ⟨hl, hu⟩
      constructor <;> nlinarith [e.property])⟩


variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private def sourceA3Smoothing (e : {r : ℝ // 0 < r}) (f : ℝ → X) : ℝ → X :=
  sourceA3Kernel e ⋆[lsmul ℝ ℝ, volume] f

private theorem sourceA3Smoothing_eq_integral (e : {r : ℝ // 0 < r}) (f : ℝ → X) (t : ℝ) :
    sourceA3Smoothing e f t = ∫ s, sourceA3Kernel e s • f (t-s) := rfl

private theorem contDiff_sourceA3Smoothing [CompleteSpace X] (e : {r : ℝ // 0 < r})
    {f : ℝ → X} (hf : LocallyIntegrable f) :
    ContDiff ℝ (⊤ : ℕ∞) (sourceA3Smoothing e f) :=
  (hasCompactSupport_sourceA3Kernel e).contDiff_convolution_left (lsmul ℝ ℝ)
    (contDiff_sourceA3Kernel e) hf

private theorem sourceA3_width_smoothing_transport
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {b T : ℝ} (e : {r : ℝ // 0 < r}) {g : PParabolic.FunctionSpaces.Evolution.Time b T → X}
    (hg : Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    (∀ t, sourceA3Smoothing e (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g) t =
      ∫ s : PParabolic.FunctionSpaces.Evolution.Time b T, sourceA3Kernel e (t-s.val) • g s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    (∀ t, deriv (sourceA3Smoothing e (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g)) t =
      ∫ s : PParabolic.FunctionSpaces.Evolution.Time b T, deriv (sourceA3Kernel e) (t-s.val) • g s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  have hvalue (t : ℝ) : sourceA3Smoothing e (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g) t =
      ∫ s : PParabolic.FunctionSpaces.Evolution.Time b T, sourceA3Kernel e (t-s.val) • g s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    rw [sourceA3Smoothing, convolution_eq_swap]
    change (∫ s, sourceA3Kernel e (t-s) • PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g s) = _
    exact PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_weighted_zero_extension g
      (fun s => sourceA3Kernel e (t-s))
  have hderiv (t : ℝ) : deriv (sourceA3Smoothing e (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g)) t =
      ∫ s : PParabolic.FunctionSpaces.Evolution.Time b T, deriv (sourceA3Kernel e) (t-s.val) • g s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    have he : sourceA3Smoothing e (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g) =
        fun r => ∫ s : PParabolic.FunctionSpaces.Evolution.Time b T, sourceA3Kernel e (r-s.val) • g s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
      funext hvalue
    rw [he]
    exact (PParabolic.FunctionSpaces.Internal.Evolution.hasDerivAt_kernel_average hg
      (contDiff_sourceA3Kernel e) (hasCompactSupport_sourceA3Kernel e) t).deriv
  exact ⟨hvalue,hderiv⟩

private theorem sourceA3_width_smoothing_strong
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {b T : ℝ} (p : PParabolic.Exponent) {ι : Type*} {l : Filter ι}
    (e : ι → {r : ℝ // 0 < r})
    (he : Tendsto (fun i => (e i).val) l (𝓝 0))
    {g : PParabolic.FunctionSpaces.Evolution.Time b T → X} (hg : MemLp g p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    Tendsto (fun i => eLpNorm
      (sourceA3Smoothing (e i) (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g) -
        PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g) p.q volume) l (𝓝 0) := by
  let _ : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  have hz : MemLp (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g) p.q volume :=
    (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_zero_extension p.q_lt_top.ne hg).1
  apply PParabolic.Analysis.Internal.tendsto_eLpNorm_convolution_sub p hz
    (fun i => (contDiff_sourceA3Kernel (e i)).continuous)
    (fun i => hasCompactSupport_sourceA3Kernel (e i))
    (fun i s => sourceA3Kernel_nonneg (e i) s)
    (fun i => integral_sourceA3Kernel (e i)) he
  intro i s hs
  have hs' : s ∈ Function.support (sourceA3Kernel (e i)) :=
    Function.mem_support.mpr hs
  have hb := sourceA3Kernel_support (e i) s hs'
  apply abs_le.mpr
  constructor <;> linarith [hb.1,(e i).property,hb.2]


variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {b T : ℝ} {p : PParabolic.Exponent} (j : V →L[ℝ] H)

/-- Scalar derivative identities give the absolutely continuous V*-primitive
and its increment at every pair of endpoints. -/
private theorem sourceA3_step1_primitive
    (hbt : b < T) {u : PParabolic.FunctionSpaces.Evolution.Time b T → V} {f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ V}
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (v : V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, f t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (j (u t)) (j v) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ U : ℝ → StrongDual ℝ V,
      AbsolutelyContinuousOnInterval U b T ∧
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (u t))) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
        (fun t => U t.val) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        U t.val - U s.val = ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  have hweak' : ∀ (v : V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (j (u t)) (j v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, f t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    intro v φ hφ hφc hφs
    have hh := hweak v φ hφ hφc hφs
    linarith only [hh]
  obtain ⟨U, hAC, hAE, hderiv, hinc⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.exists_dual_absolutelyContinuous_representative j hbt p hu hf hweak'
  exact ⟨U, hAC, hAE, hinc⟩


private theorem sourceA3_reflected_test
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {b T : ℝ} {p : PParabolic.Exponent} (j : V →L[ℝ] H)
    (hbt : b < T) {u : PParabolic.FunctionSpaces.Evolution.Time b T → V} {f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ V}
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (v : V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, f t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (j (u t)) (j v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∀ (v : V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo (2*b-T) (2*T-b) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
        inner ℝ (j (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u t)) (j v) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b), PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative f t v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) := by
  intro v φ hφ hc hs
  obtain ⟨F, hF, hAE, _, hinc⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.exists_dual_absolutelyContinuous_representative j hbt p hu hf (by
      intro v φ hφ hc hs
      have hh := hweak v φ hφ hc hs
      linarith only [hh])
  have hFc : ContinuousOn F (Icc b T) := by
    simpa only [uIcc_of_le hbt.le] using hF.continuousOn
  let U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, StrongDual ℝ V) :=
    ⟨fun t => F t.val, hFc.domRestrict⟩
  let W : C(PParabolic.FunctionSpaces.Evolution.ClosedTime (2*b-T) (2*T-b), StrongDual ℝ V) :=
    ⟨PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path hbt U f, PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.continuous_path hbt U
      (hf.integrable p.dual.q_one_lt.le)⟩
  let A : V →L[ℝ] StrongDual ℝ V := (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j).comp j
  let L : StrongDual ℝ V →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hUae : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => A (u t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
    change (fun t => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (u t))) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      (fun t => F t.val)
    exact hAE
  have hprof := PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile_ae_path hbt U
    (hf.integrable p.dual.q_one_lt.le) hUae hinc
  have hmap (t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b)) :
      A (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u t) =
        PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile (fun τ => A (u τ)) t :=
    PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.map_profile A u t
  have hWae : (fun t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) =>
      A (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)]
      (fun t => W (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
    change (fun t => A (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)]
      (fun t => PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path hbt U f (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    filter_upwards [hprof] with t ht
    rw [hmap]
    exact ht
  have htest := PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path_test_identity hbt U
    (hf.integrable p.dual.q_one_lt.le) L hφ hc hs
  have hleft : (∫ t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
      L (A (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u t)) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
        L (W (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b) := by
    apply integral_congr_ae
    filter_upwards [hWae] with t ht
    exact congrArg (fun q => L q * deriv φ t.val) ht
  have htest' := hleft.trans htest
  simpa only [L, ContinuousLinearMap.apply_apply, A,
    ContinuousLinearMap.comp_apply, PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply] using htest'


private theorem sourceA3_smoothing_data
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {b T : ℝ} {p : PParabolic.Exponent} (j : V →L[ℝ] H)
    (hbt : b < T) {u : PParabolic.FunctionSpaces.Evolution.Time b T → V} {f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ V}
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (v : V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, f t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (j (u t)) (j v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ g : ℕ → ℝ → V,
      ∃ d : ℕ → ℝ → StrongDual ℝ V,
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (g k)) ∧
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (d k)) ∧
      (∀ k t, g k t = ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
        sourceA3Kernel (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt k) (t-s.val) • PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u s
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) ∧
      (∀ k t, d k t = ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
        sourceA3Kernel (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt k) (t-s.val) • PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative f s
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) ∧
      (∀ k (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T),
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (deriv (g k) t.val)) =
          ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
            sourceA3Kernel (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt k) (t.val-s.val) •
              PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative f s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) ∧
      Tendsto (fun k => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => g k t.val-u t) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => d k t.val-f t) p.dual.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative (b := b) (T := T) j (g k) t-f t)
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) := by
  let a := 2*b-T
  let c := 2*T-b
  let zR := PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u
  let dR := PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative f
  let z0 := PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend zR
  let d0 := PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend dR
  let ε : ℕ → {r : ℝ // 0 < r} := PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt
  let g : ℕ → ℝ → V := fun k => sourceA3Smoothing (ε k) z0
  let d : ℕ → ℝ → StrongDual ℝ V := fun k => sourceA3Smoothing (ε k) d0
  have hac : a < c := by dsimp [a,c]; linarith only [hbt]
  have heps : Tendsto (fun k => (ε k).val) atTop (𝓝 0) := by
    simpa only [ε] using PParabolic.FunctionSpaces.Internal.Evolution.tendsto_gelfandSmoothingWidth hbt
  let _ : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  let _ : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  have hzR : MemLp zR p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := by
    simpa only [zR, a, c] using PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.memLp_profile hu
  have hdR : MemLp dR p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := by
    simpa only [dR, a, c] using PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.memLp_derivative hf
  have hz0 : MemLp z0 p.q volume :=
    (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_zero_extension (q := p.q) p.q_lt_top.ne hzR).1
  have hd0 : MemLp d0 p.dual.q volume :=
    (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_zero_extension (q := p.dual.q)
      p.dual.q_lt_top.ne hdR).1
  have hziR : Integrable zR (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := hzR.integrable p.q_one_lt.le
  have hdiR : Integrable dR (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := hdR.integrable p.dual.q_one_lt.le
  have hzi0 : Integrable z0 volume :=
    PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_extension_integrable hziR
  have hdi0 : Integrable d0 volume :=
    PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_extension_integrable hdiR
  have hformula (k : ℕ) (t : ℝ) : g k t =
      ∫ s : PParabolic.FunctionSpaces.Evolution.Time a c, sourceA3Kernel (ε k) (t-s.val) • zR s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c := by
    exact (sourceA3_width_smoothing_transport (b := a) (T := c)
      (ε k) hziR).1 t
  have hmiddleZ (t : PParabolic.FunctionSpaces.Evolution.Time b T) : z0 t.val = u t := by
    have ht : t.val ∈ Ioo a c := by
      dsimp [a,c]
      constructor <;> linarith only [hbt, t.property.1, t.property.2]
    change PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend zR t.val = u t
    rw [PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_extension_value zR ⟨t.val, ht⟩]
    exact PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile_middle hbt u t
  have hmiddleD (t : PParabolic.FunctionSpaces.Evolution.Time b T) : d0 t.val = f t := by
    have ht : t.val ∈ Ioo a c := by
      dsimp [a,c]
      constructor <;> linarith only [hbt, t.property.1, t.property.2]
    change PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend dR t.val = f t
    rw [PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_extension_value dR ⟨t.val, ht⟩]
    exact PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative_middle hbt f t
  have hweakR := sourceA3_reflected_test j hbt hu hf hweak
  have hkSupport (k : ℕ) : tsupport (sourceA3Kernel (ε k)) ⊆ Icc (-((ε k).val)) ((ε k).val) := by
    exact (sourceA3Kernel_tsupport (ε k)).trans (by
      intro t ht
      rcases ht with ⟨hl, hu⟩
      exact ⟨by nlinarith [(ε k).property], by nlinarith [(ε k).property]⟩)
  have hcomm (k : ℕ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (deriv (g k) t.val)) = sourceA3Smoothing (ε k) d0 t.val := by
    have hlt : (ε k).val < T-b := by
      have hh := PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth_lt hbt k
      simpa only [ε] using hh
    have hcomm' := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_kernel_commutation j
      (p := p) (z := zR) (d := dR) hzR hdR hweakR
      (contDiff_sourceA3Kernel (ε k)) (hasCompactSupport_sourceA3Kernel (ε k)) (hkSupport k)
      (by linarith only [hlt]) (by linarith only [hlt]) t
    have hder := (sourceA3_width_smoothing_transport
      (b := a) (T := c) (ε k) hziR).2 t.val
    have hconvD := (sourceA3_width_smoothing_transport
      (b := a) (T := c) (ε k) hdiR).1 t.val
    calc
      _ = PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (∫ s : PParabolic.FunctionSpaces.Evolution.Time a c,
            deriv (sourceA3Kernel (ε k)) (t.val-s.val) • zR s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c)) := by
          rw [show deriv (g k) t.val = _ from hder]
      _ = ∫ s : PParabolic.FunctionSpaces.Evolution.Time a c, sourceA3Kernel (ε k) (t.val-s.val) • dR s
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c := hcomm'
      _ = sourceA3Smoothing (ε k) d0 t.val := hconvD.symm
  have hfl (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (g k) :=
    contDiff_sourceA3Smoothing (ε k) (hz0.locallyIntegrable p.q_one_lt.le)
  have hdl (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (d k) :=
    contDiff_sourceA3Smoothing (ε k) (hd0.locallyIntegrable p.dual.q_one_lt.le)
  have hdformula (k : ℕ) (t : ℝ) : d k t =
      ∫ s : PParabolic.FunctionSpaces.Evolution.Time a c, sourceA3Kernel (ε k) (t-s.val) • dR s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c := by
    exact (sourceA3_width_smoothing_transport
      (b := a) (T := c) (ε k) hdiR).1 t
  have hdf (k : ℕ) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative (b := b) (T := T) j (g k) t =
        sourceA3Smoothing (ε k) d0 t.val := hcomm k (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hzFull := sourceA3_width_smoothing_strong
    (b := a) (T := c) p ε heps hzR
  have hdFull := sourceA3_width_smoothing_strong
    (b := a) (T := c) p.dual ε heps hdR
  have hconvMemZ (k : ℕ) : MemLp (sourceA3Smoothing (ε k) z0) p.q volume :=
    PParabolic.Analysis.Internal.memLp_convolution p hz0 (contDiff_sourceA3Kernel (ε k)).continuous
      (hasCompactSupport_sourceA3Kernel (ε k)) (sourceA3Kernel_nonneg (ε k))
      (integral_sourceA3Kernel (ε k))
  have hconvMemD (k : ℕ) : MemLp (sourceA3Smoothing (ε k) d0) p.dual.q volume :=
    PParabolic.Analysis.Internal.memLp_convolution p.dual hd0 (contDiff_sourceA3Kernel (ε k)).continuous
      (hasCompactSupport_sourceA3Kernel (ε k)) (sourceA3Kernel_nonneg (ε k))
      (integral_sourceA3Kernel (ε k))
  have hrestrictZ (k : ℕ) :
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => g k t.val-u t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
        eLpNorm (sourceA3Smoothing (ε k) z0-z0) p.q volume := by
    have hh := (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_restriction
      (b := b) (T := T) (q := p.q) p.q_lt_top.ne
      ((hconvMemZ k).sub hz0)).2
    have heq : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => g k t.val-u t) =
        fun t => (sourceA3Smoothing (ε k) z0-z0) t.val := by
      funext t
      change sourceA3Smoothing (ε k) z0 t.val-u t =
        sourceA3Smoothing (ε k) z0 t.val-z0 t.val
      rw [hmiddleZ]
    rw [heq]
    exact hh
  have hrestrictD (k : ℕ) :
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative (b := b) (T := T) j (g k) t-f t)
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
        eLpNorm (sourceA3Smoothing (ε k) d0-d0) p.dual.q volume := by
    have hh := (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_restriction
      (b := b) (T := T) (q := p.dual.q) p.dual.q_lt_top.ne
      ((hconvMemD k).sub hd0)).2
    have heq : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative (b := b) (T := T) j (g k) t-f t) =
        fun t => (sourceA3Smoothing (ε k) d0-d0) t.val := by
      funext t
      change PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative (b := b) (T := T) j (g k) t-f t =
        sourceA3Smoothing (ε k) d0 t.val-d0 t.val
      rw [hdf, hmiddleD]
    rw [heq]
    exact hh
  have hrestrictM (k : ℕ) :
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => d k t.val-f t) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
        eLpNorm (sourceA3Smoothing (ε k) d0-d0) p.dual.q volume := by
    have hh := (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_restriction
      (b := b) (T := T) (q := p.dual.q) p.dual.q_lt_top.ne
      ((hconvMemD k).sub hd0)).2
    have heq : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => d k t.val-f t) =
        fun t => (sourceA3Smoothing (ε k) d0-d0) t.val := by
      funext t
      change sourceA3Smoothing (ε k) d0 t.val-f t =
        sourceA3Smoothing (ε k) d0 t.val-d0 t.val
      rw [hmiddleD]
    rw [heq]
    exact hh
  have hDstrong := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdFull
    (fun _ => zero_le) hrestrictM
  refine ⟨g, d, hfl, hdl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k t
    simpa only [g, ε, zR, a, c] using hformula k t
  · intro k t
    simpa only [d, ε, dR, a, c] using hdformula k t
  · intro k t
    have hh := hcomm k t
    have hconvD := (sourceA3_width_smoothing_transport
      (b := a) (T := c) (ε k) hdiR).1 t.val
    rw [hconvD] at hh
    simpa only [ε, a, c, dR] using hh
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzFull
      (fun _ => zero_le) hrestrictZ
  · exact hDstrong
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdFull
      (fun _ => zero_le) hrestrictD


/-- The same reflected convolutions for every positive width.  The net form of
strong convergence records the full small-width limit, not just the selected
sequence. -/
private theorem sourceA3_all_width_data
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {b T : ℝ} {p : PParabolic.Exponent} (j : V →L[ℝ] H)
    (hbt : b < T) {u : PParabolic.FunctionSpaces.Evolution.Time b T → V} {f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ V}
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (v : V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, f t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (j (u t)) (j v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ gε : {r : ℝ // 0 < r} → ℝ → V,
      ∃ dε : {r : ℝ // 0 < r} → ℝ → StrongDual ℝ V,
      sourceA3UnitKernel_source_spec ∧
      (∀ e t, sourceA3Kernel e t = e.val⁻¹ * sourceA3UnitKernel (t/e.val)) ∧
      (∀ e, ContDiff ℝ (⊤ : ℕ∞) (gε e)) ∧
      (∀ e, ContDiff ℝ (⊤ : ℕ∞) (dε e)) ∧
      (Set.Icc b T ⊆ Set.Ioo (b - (T-b)/2) (T + (T-b)/2)) ∧
      (∀ e, ContDiffOn ℝ (⊤ : ℕ∞) (gε e)
        (Set.Ioo (b - (T-b)/2) (T + (T-b)/2))) ∧
      (∀ e, ContDiffOn ℝ (⊤ : ℕ∞) (dε e)
        (Set.Ioo (b - (T-b)/2) (T + (T-b)/2))) ∧
      (∀ e t, gε e t = ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
        sourceA3Kernel e (t-s.val) • PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u s
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) ∧
      (∀ e t, dε e t = ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
        sourceA3Kernel e (t-s.val) • PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative f s
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) ∧
      (∀ e, ContDiff ℝ (⊤ : ℕ∞) (sourceA3Kernel e) ∧
        HasCompactSupport (sourceA3Kernel e) ∧
        (∀ t, 0 ≤ sourceA3Kernel e t) ∧
        (∫ t, sourceA3Kernel e t ∂volume) = 1 ∧
        tsupport (sourceA3Kernel e) ⊆ Icc (-e.val) e.val) ∧
      (∀ e, (e.val < (T-b)/2) → ∀ t ∈
        Set.Ioo (b-(T-b)/2) (T+(T-b)/2),
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (deriv (gε e) t)) = dε e t) ∧
      (Tendsto (fun e : {r : ℝ // 0 < r} => eLpNorm
        (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => gε e t.val-u t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
          (Filter.comap (fun e : {r : ℝ // 0 < r} => e.val)
            (nhdsWithin 0 (Ioi 0))) (𝓝 0)) ∧
      (Tendsto (fun e : {r : ℝ // 0 < r} => eLpNorm
        (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => dε e t.val-f t) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
          (Filter.comap (fun e : {r : ℝ // 0 < r} => e.val)
            (nhdsWithin 0 (Ioi 0))) (𝓝 0)) := by
  let a := 2*b-T
  let c := 2*T-b
  let zR := PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u
  let dR := PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative f
  let z0 := PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend zR
  let d0 := PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend dR
  let gε : {r : ℝ // 0 < r} → ℝ → V := fun e => sourceA3Smoothing e z0
  let dε : {r : ℝ // 0 < r} → ℝ → StrongDual ℝ V := fun e => sourceA3Smoothing e d0
  have hac : a < c := by dsimp [a,c]; linarith only [hbt]
  let _ : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  let _ : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  have hzR : MemLp zR p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := by
    simpa only [zR, a, c] using PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.memLp_profile hu
  have hdR : MemLp dR p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := by
    simpa only [dR, a, c] using PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.memLp_derivative hf
  have hz0 : MemLp z0 p.q volume :=
    (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_zero_extension (q := p.q) p.q_lt_top.ne hzR).1
  have hd0 : MemLp d0 p.dual.q volume :=
    (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_zero_extension (q := p.dual.q)
      p.dual.q_lt_top.ne hdR).1
  have hziR : Integrable zR (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := hzR.integrable p.q_one_lt.le
  have hdiR : Integrable dR (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := hdR.integrable p.dual.q_one_lt.le
  have hzi0 : Integrable z0 volume :=
    PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_extension_integrable hziR
  have hdi0 : Integrable d0 volume :=
    PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_extension_integrable hdiR
  have hmiddleZ (t : PParabolic.FunctionSpaces.Evolution.Time b T) : z0 t.val = u t := by
    have ht : t.val ∈ Ioo a c := by
      dsimp [a,c]
      constructor <;> linarith only [hbt, t.property.1, t.property.2]
    change PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend zR t.val = u t
    rw [PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_extension_value zR ⟨t.val, ht⟩]
    exact PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile_middle hbt u t
  have hmiddleD (t : PParabolic.FunctionSpaces.Evolution.Time b T) : d0 t.val = f t := by
    have ht : t.val ∈ Ioo a c := by
      dsimp [a,c]
      constructor <;> linarith only [hbt, t.property.1, t.property.2]
    change PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend dR t.val = f t
    rw [PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_extension_value dR ⟨t.val, ht⟩]
    exact PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative_middle hbt f t
  have hweakR := sourceA3_reflected_test j hbt hu hf hweak
  have hformula (e : {r : ℝ // 0 < r}) (t : ℝ) :
      gε e t = ∫ s : PParabolic.FunctionSpaces.Evolution.Time a c, sourceA3Kernel e (t-s.val) • zR s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c := by
    exact (sourceA3_width_smoothing_transport (b := a) (T := c)
      e hziR).1 t
  have hdformula (e : {r : ℝ // 0 < r}) (t : ℝ) :
      dε e t = ∫ s : PParabolic.FunctionSpaces.Evolution.Time a c, sourceA3Kernel e (t-s.val) • dR s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c := by
    exact (sourceA3_width_smoothing_transport (b := a) (T := c)
      e hdiR).1 t
  have hgsmooth (e : {r : ℝ // 0 < r}) : ContDiff ℝ (⊤ : ℕ∞) (gε e) :=
    contDiff_sourceA3Smoothing e (hz0.locallyIntegrable p.q_one_lt.le)
  have hdsmooth (e : {r : ℝ // 0 < r}) : ContDiff ℝ (⊤ : ℕ∞) (dε e) :=
    contDiff_sourceA3Smoothing e (hd0.locallyIntegrable p.dual.q_one_lt.le)
  have hIcc : Set.Icc b T ⊆ Set.Ioo (b-(T-b)/2) (T+(T-b)/2) := by
    intro t ht
    rcases ht with ⟨htb, htT⟩
    constructor <;> linarith only [hbt, htb, htT]
  have hsupport (e : {r : ℝ // 0 < r}) :
      tsupport (sourceA3Kernel e) ⊆ Icc (-e.val) e.val := by
    exact (sourceA3Kernel_tsupport e).trans (by
      intro t ht
      rcases ht with ⟨hl, hu⟩
      exact ⟨by nlinarith [e.property], by nlinarith [e.property]⟩)
  have hid (e : {r : ℝ // 0 < r}) (he : e.val < (T-b)/2)
      (t : ℝ) (ht : t ∈ Set.Ioo (b-(T-b)/2) (T+(T-b)/2)) :
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (deriv (gε e) t)) = dε e t := by
    have hleft : e.val < t-a := by
      dsimp [a]
      linarith [hbt, he, ht.1]
    have hright : e.val < c-t := by
      dsimp [c]
      linarith [hbt, he, ht.2]
    let tc : PParabolic.FunctionSpaces.Evolution.ClosedTime t t := ⟨t, le_rfl, le_rfl⟩
    have hcomm := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_kernel_commutation j
      (p := p) (z := zR) (d := dR) hzR hdR hweakR
      (contDiff_sourceA3Kernel e) (hasCompactSupport_sourceA3Kernel e) (hsupport e)
      hleft hright tc
    have hder := (sourceA3_width_smoothing_transport
      (b := a) (T := c) e hziR).2 t
    have hconv := hdformula e t
    simpa only [gε, dε, tc, PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply] using
      (show PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (deriv (sourceA3Smoothing e z0) t)) =
        sourceA3Smoothing e d0 t from by
          calc
            _ = PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j
                (∫ s : PParabolic.FunctionSpaces.Evolution.Time a c, deriv (sourceA3Kernel e) (t-s.val) • zR s
                  ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c)) := by rw [hder]
            _ = ∫ s : PParabolic.FunctionSpaces.Evolution.Time a c, sourceA3Kernel e (t-s.val) • dR s
                  ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c := hcomm
            _ = sourceA3Smoothing e d0 t := by rw [← hconv])
  have hwidthWithin : Tendsto (fun e : {r : ℝ // 0 < r} => e.val)
      (Filter.comap (fun e : {r : ℝ // 0 < r} => e.val)
        (nhdsWithin 0 (Ioi 0))) (nhdsWithin 0 (Ioi 0)) := Filter.tendsto_comap
  have hwidth : Tendsto (fun e : {r : ℝ // 0 < r} => e.val)
      (Filter.comap (fun e : {r : ℝ // 0 < r} => e.val)
        (nhdsWithin 0 (Ioi 0))) (𝓝 0) :=
    hwidthWithin.mono_right nhdsWithin_le_nhds
  have hfullZ := sourceA3_width_smoothing_strong
    (b := a) (T := c) p (fun e : {r : ℝ // 0 < r} => e) hwidth hzR
  have hfullD := sourceA3_width_smoothing_strong
    (b := a) (T := c) p.dual (fun e : {r : ℝ // 0 < r} => e) hwidth hdR
  have hconvMemZ (e : {r : ℝ // 0 < r}) :
      MemLp (sourceA3Smoothing e z0) p.q volume :=
    PParabolic.Analysis.Internal.memLp_convolution p hz0 (contDiff_sourceA3Kernel e).continuous
      (hasCompactSupport_sourceA3Kernel e) (sourceA3Kernel_nonneg e) (integral_sourceA3Kernel e)
  have hconvMemD (e : {r : ℝ // 0 < r}) :
      MemLp (sourceA3Smoothing e d0) p.dual.q volume :=
    PParabolic.Analysis.Internal.memLp_convolution p.dual hd0 (contDiff_sourceA3Kernel e).continuous
      (hasCompactSupport_sourceA3Kernel e) (sourceA3Kernel_nonneg e) (integral_sourceA3Kernel e)
  have hrestrictZ (e : {r : ℝ // 0 < r}) :
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => gε e t.val-u t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
        eLpNorm (sourceA3Smoothing e z0-z0) p.q volume := by
    have hh := (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_restriction
      (b := b) (T := T) (q := p.q) p.q_lt_top.ne
      ((hconvMemZ e).sub hz0)).2
    have heq : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => gε e t.val-u t) =
        fun t => (sourceA3Smoothing e z0-z0) t.val := by
      funext t
      change sourceA3Smoothing e z0 t.val-u t = sourceA3Smoothing e z0 t.val-z0 t.val
      rw [hmiddleZ]
    rw [heq]
    exact hh
  have hrestrictD (e : {r : ℝ // 0 < r}) :
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => dε e t.val-f t) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
        eLpNorm (sourceA3Smoothing e d0-d0) p.dual.q volume := by
    have hh := (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_restriction
      (b := b) (T := T) (q := p.dual.q) p.dual.q_lt_top.ne
      ((hconvMemD e).sub hd0)).2
    have heq : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => dε e t.val-f t) =
        fun t => (sourceA3Smoothing e d0-d0) t.val := by
      funext t
      change sourceA3Smoothing e d0 t.val-f t = sourceA3Smoothing e d0 t.val-d0 t.val
      rw [hmiddleD]
    rw [heq]
    exact hh
  have hstrongZ : Tendsto (fun e : {r : ℝ // 0 < r} => eLpNorm
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => gε e t.val-u t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
      (Filter.comap (fun e : {r : ℝ // 0 < r} => e.val)
        (nhdsWithin 0 (Ioi 0))) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfullZ
      (fun _ => zero_le) hrestrictZ
  have hstrongD : Tendsto (fun e : {r : ℝ // 0 < r} => eLpNorm
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => dε e t.val-f t) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
      (Filter.comap (fun e : {r : ℝ // 0 < r} => e.val)
        (nhdsWithin 0 (Ioi 0))) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfullD
      (fun _ => zero_le) hrestrictD

  refine ⟨gε, dε, sourceA3UnitKernel_source_spec_proof, sourceA3Kernel_scaling,
    ?_, ?_, hIcc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hgsmooth
  · exact hdsmooth
  · intro e
    exact (hgsmooth e).contDiffOn
  · intro e
    exact (hdsmooth e).contDiffOn
  · intro e t
    simpa only [gε, zR, a, c] using hformula e t
  · intro e t
    simpa only [dε, dR, a, c] using hdformula e t
  · intro e
    exact ⟨contDiff_sourceA3Kernel e, hasCompactSupport_sourceA3Kernel e,
      sourceA3Kernel_nonneg e, integral_sourceA3Kernel e, hsupport e⟩
  · exact hid
  · exact ⟨hstrongZ, hstrongD⟩


/-- Reflection and smooth time convolution for the raw Gelfand data. The path
increments, reflected weak derivative, convolution formula, derivative identity,
  and both source Bochner limits are stated together. -/
private theorem sourceA3_step2_reflection_smoothing
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {b T : ℝ} {p : PParabolic.Exponent} (j : V →L[ℝ] H)
    (hbt : b < T) {u : PParabolic.FunctionSpaces.Evolution.Time b T → V} {f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ V}
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (v : V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, f t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (j (u t)) (j v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, StrongDual ℝ V))
      (W : C(PParabolic.FunctionSpaces.Evolution.ClosedTime (2*b-T) (2*T-b), StrongDual ℝ V))
      (g : ℕ → ℝ → V)
      (d : ℕ → ℝ → StrongDual ℝ V),
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (u t))) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
        (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        U t-U s=∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime (2*b-T) (2*T-b), s.val ≤ t.val →
        W t-W s=∫ τ, PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      ((∀ t (ht : t.val ≤ b),
          W t = U ⟨2*b-t.val, by constructor <;> linarith only [ht, t.property.1]⟩) ∧
        (∀ t (ht : t.val ∈ Icc b T), W t = U ⟨t.val, ht⟩) ∧
        (∀ t (ht : T ≤ t.val),
          W t = U ⟨2*T-t.val, by constructor <;> linarith only [ht, t.property.2]⟩)) ∧
      (fun t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) =>
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u t))) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)] (fun t => W (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      (∀ (v : V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo (2*b-T) (2*T-b) →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
          inner ℝ (j (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u t)) (j v) * deriv φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b), PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative f t v * φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b))) ∧
      MemLp (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) ∧
      MemLp (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative f) p.dual.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) ∧
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (g k)) ∧
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (d k)) ∧
      (Set.Icc b T ⊆ Set.Ioo (2*b-T) (2*T-b)) ∧
      (∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (g k) (Set.Ioo (2*b-T) (2*T-b))) ∧
      (∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (d k) (Set.Ioo (2*b-T) (2*T-b))) ∧
      (∀ k t, g k t = ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
        sourceA3Kernel (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt k) (t-s.val) • PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u s
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) ∧
      (∀ k t, d k t = ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
        sourceA3Kernel (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt k) (t-s.val) • PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative f s
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) ∧
      (∀ k (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T),
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (deriv (g k) t.val)) = d k t.val) ∧
      (∀ k (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T),
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (deriv (g k) t.val)) =
          ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
            sourceA3Kernel (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt k) (t.val-s.val) •
              PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative f s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) ∧
      Tendsto (fun k => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => g k t.val-u t) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => d k t.val-f t) p.dual.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative (b := b) (T := T) j (g k) t-f t)
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) ∧
      (∃ gε : {r : ℝ // 0 < r} → ℝ → V,
        ∃ dε : {r : ℝ // 0 < r} → ℝ → StrongDual ℝ V,
        sourceA3UnitKernel_source_spec ∧
        (∀ e t, sourceA3Kernel e t = e.val⁻¹ * sourceA3UnitKernel (t/e.val)) ∧
        (∀ e, ContDiff ℝ (⊤ : ℕ∞) (gε e)) ∧
        (∀ e, ContDiff ℝ (⊤ : ℕ∞) (dε e)) ∧
        (Set.Icc b T ⊆ Set.Ioo (b - (T-b)/2) (T + (T-b)/2)) ∧
        (∀ e, ContDiffOn ℝ (⊤ : ℕ∞) (gε e)
          (Set.Ioo (b - (T-b)/2) (T + (T-b)/2))) ∧
        (∀ e, ContDiffOn ℝ (⊤ : ℕ∞) (dε e)
          (Set.Ioo (b - (T-b)/2) (T + (T-b)/2))) ∧
        (∀ e t, gε e t = ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
          sourceA3Kernel e (t-s.val) • PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u s
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) ∧
        (∀ e t, dε e t = ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
          sourceA3Kernel e (t-s.val) • PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative f s
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) ∧
        (∀ e, ContDiff ℝ (⊤ : ℕ∞) (sourceA3Kernel e) ∧
          HasCompactSupport (sourceA3Kernel e) ∧ (∀ t, 0 ≤ sourceA3Kernel e t) ∧
          (∫ t, sourceA3Kernel e t ∂volume) = 1 ∧
          tsupport (sourceA3Kernel e) ⊆ Icc (-e.val) e.val) ∧
        (∀ e, e.val < (T-b)/2 → ∀ t ∈
          Set.Ioo (b-(T-b)/2) (T+(T-b)/2),
          PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (deriv (gε e) t)) = dε e t) ∧
        (Tendsto (fun e : {r : ℝ // 0 < r} => eLpNorm
          (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => gε e t.val-u t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
            (Filter.comap (fun e : {r : ℝ // 0 < r} => e.val)
              (nhdsWithin 0 (Ioi 0))) (𝓝 0)) ∧
        (Tendsto (fun e : {r : ℝ // 0 < r} => eLpNorm
          (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => dε e t.val-f t) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
            (Filter.comap (fun e : {r : ℝ // 0 < r} => e.val)
              (nhdsWithin 0 (Ioi 0))) (𝓝 0))) := by
  obtain ⟨F, hAC, hAE, hinc⟩ :=
    sourceA3_step1_primitive j hbt hu hf hweak
  have hFc : ContinuousOn F (Icc b T) := by
    simpa only [uIcc_of_le hbt.le] using hAC.continuousOn
  let U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, StrongDual ℝ V) := ⟨fun t => F t.val, hFc.domRestrict⟩
  have hUae : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (u t))) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure b T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
    change (fun t => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (u t))) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      (fun t => F t.val)
    exact hAE
  have hUinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
      U t-U s=∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
    intro s t hst
    change F t.val-F s.val=∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t
    exact hinc s t hst
  have hdi : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := hf.integrable p.dual.q_one_lt.le
  let W : C(PParabolic.FunctionSpaces.Evolution.ClosedTime (2*b-T) (2*T-b), StrongDual ℝ V) :=
    ⟨PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path hbt U f, PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.continuous_path hbt U hdi⟩
  have hWinc := PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path_sub hbt U hdi
  have hWvalues := PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path_values hbt U hdi hUinc
  let A : V →L[ℝ] StrongDual ℝ V := (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j).comp j
  have hWae : (fun t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b) =>
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u t))) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)] (fun t => W (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
    have hmap (t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b)) :
        A (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u t) = PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile (fun τ => A (u τ)) t :=
      PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.map_profile A u t
    have hprof := PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile_ae_path hbt U hdi hUae hUinc
    change (fun t => A (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u t)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)] (fun t => PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path hbt U f (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    filter_upwards [hprof] with t ht
    rw [hmap]
    exact ht
  have hweakR := sourceA3_reflected_test j hbt hu hf hweak
  obtain ⟨g, d, hgsmooth, hdsmooth, hformula, hdformula, hderivative,
      hFstrong, hDstrong, hGstrong⟩ :=
    sourceA3_smoothing_data j hbt hu hf hweak
  have hAllWidth := sourceA3_all_width_data j hbt hu hf hweak
  have hIcc : Set.Icc b T ⊆ Set.Ioo (2*b-T) (2*T-b) := by
    intro t ht
    rcases ht with ⟨htb, htT⟩
    constructor <;> linarith
  have hgsmoothOn (k : ℕ) :
      ContDiffOn ℝ (⊤ : ℕ∞) (g k) (Set.Ioo (2*b-T) (2*T-b)) :=
    (hgsmooth k).contDiffOn
  have hdsmoothOn (k : ℕ) :
      ContDiffOn ℝ (⊤ : ℕ∞) (d k) (Set.Ioo (2*b-T) (2*T-b)) :=
    (hdsmooth k).contDiffOn
  refine ⟨U, W, g, d, hUae, hUinc, ?_, hWvalues, hWae,
    hweakR, PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.memLp_profile hu, PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.memLp_derivative hf,
    hgsmooth, hdsmooth, hIcc, hgsmoothOn, hdsmoothOn,
    hformula, hdformula, ?_, ?_, hFstrong, hDstrong, hGstrong, hAllWidth⟩
  · exact hWinc
  · intro k t
    calc
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (deriv (g k) t.val)) =
          ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
            sourceA3Kernel (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt k) (t.val-s.val) •
              PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative f s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b) := hderivative k t
      _ = d k t.val := (hdformula k t.val).symm
  · intro k t
    have hh := hderivative k t
    simpa only [PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative] using hh


/-- The mollified H paths converge uniformly after choosing one point from the
almost-everywhere strong V convergence and applying the smooth Hilbert energy estimate. -/
private theorem sourceA3_step3_uniform_H_limit
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {b T : ℝ} {p : PParabolic.Exponent} (j : V →L[ℝ] H)
    (hbt : b < T) {u : PParabolic.FunctionSpaces.Evolution.Time b T → V} {f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ V}
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (v : V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, f t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (j (u t)) (j v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ g : ℕ → ℝ → V,
      ∃ hgsmooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (g k),
      ∃ gε : {r : ℝ // 0 < r} → ℝ → V,
      ∃ dε : {r : ℝ // 0 < r} → ℝ → StrongDual ℝ V,
      sourceA3UnitKernel_source_spec ∧
      (∀ e t, sourceA3Kernel e t = e.val⁻¹ * sourceA3UnitKernel (t/e.val)) ∧
      (∀ e, ContDiff ℝ (⊤ : ℕ∞) (gε e)) ∧
      (∀ e, ContDiff ℝ (⊤ : ℕ∞) (dε e)) ∧
      Set.Icc b T ⊆ Set.Ioo (b-(T-b)/2) (T+(T-b)/2) ∧
      (∀ e, ContDiffOn ℝ (⊤ : ℕ∞) (gε e)
        (Set.Ioo (b-(T-b)/2) (T+(T-b)/2))) ∧
      (∀ e, ContDiffOn ℝ (⊤ : ℕ∞) (dε e)
        (Set.Ioo (b-(T-b)/2) (T+(T-b)/2))) ∧
      (∀ e t, gε e t = ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
        sourceA3Kernel e (t-s.val) • PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u s
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) ∧
      (∀ e t, dε e t = ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
        sourceA3Kernel e (t-s.val) • PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative f s
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) ∧
      (∀ e, ContDiff ℝ (⊤ : ℕ∞) (sourceA3Kernel e) ∧
        HasCompactSupport (sourceA3Kernel e) ∧ (∀ t, 0 ≤ sourceA3Kernel e t) ∧
        (∫ t, sourceA3Kernel e t ∂volume) = 1 ∧
        tsupport (sourceA3Kernel e) ⊆ Icc (-e.val) e.val) ∧
      (∀ e, e.val < (T-b)/2 → ∀ t ∈
        Set.Ioo (b-(T-b)/2) (T+(T-b)/2),
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (deriv (gε e) t)) = dε e t) ∧
      Tendsto (fun e : {r : ℝ // 0 < r} => eLpNorm
        (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => gε e t.val-u t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
          (Filter.comap (fun e : {r : ℝ // 0 < r} => e.val)
            (nhdsWithin 0 (Ioi 0))) (𝓝 0) ∧
      Tendsto (fun e : {r : ℝ // 0 < r} => eLpNorm
        (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => dε e t.val-f t) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
          (Filter.comap (fun e : {r : ℝ // 0 < r} => e.val)
            (nhdsWithin 0 (Ioi 0))) (𝓝 0) ∧
      (∀ k t, g k t = ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
        sourceA3Kernel (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt k) (t-s.val) • PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u s
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) ∧
      (∀ k t, gε (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt k) t = g k t) ∧
      (∀ k (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T),
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (deriv (g k) t.val)) =
          dε (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt k) t.val) ∧
      (∀ e δ, e.val < (T-b)/2 → δ.val < (T-b)/2 →
        ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
          ‖j (gε e t.val-gε δ t.val)‖^2 -
              ‖j (gε e s.val-gε δ s.val)‖^2 =
            2 * ∫ x in s.val..t.val,
              (dε e x-dε δ x) (gε e x-gε δ x)) ∧
      (∀ k l (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T),
        ‖j (g k t.val-g l t.val)‖^2 - ‖j (g k s.val-g l s.val)‖^2 =
          2 * ∫ x in s.val..t.val,
            PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (deriv (g k-g l) x)) ((g k-g l) x)) ∧
      Tendsto (fun k => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => g k t.val-u t) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative (b := b) (T := T) j (g k) t-f t)
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        Tendsto (fun k => g (σ k) t.val) atTop (𝓝 (u t))) ∧
      ∃ t₀ : PParabolic.FunctionSpaces.Evolution.Time b T,
        Tendsto (fun k => g (σ k) t₀.val) atTop (𝓝 (u t₀)) ∧
        Tendsto (fun k => j (g (σ k) t₀.val)) atTop (𝓝 (j (u t₀))) ∧
        (∀ k l : ℕ,
          sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T =>
            ‖j (g (σ k) t.val-g (σ l) t.val)‖^2)) ≤
            ‖j (g (σ k) t₀.val-g (σ l) t₀.val)‖^2 +
              2 * lpNorm
                (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T =>
                  PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative (b := b) (T := T) j (g (σ k)) τ -
                    PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative (b := b) (T := T) j (g (σ l)) τ)
                p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) *
                lpNorm (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => g (σ k) τ.val-g (σ l) τ.val)
                  p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
        (∀ k l : ℕ,
          sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T =>
            ‖j (g (σ k) t.val-g (σ l) t.val)‖^2)) ≤
            ‖j (g (σ k) t₀.val-g (σ l) t₀.val)‖^2 +
              2 * lpNorm
                (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T =>
                  dε (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt (σ k)) τ.val -
                    dε (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt (σ l)) τ.val)
                p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) *
                lpNorm (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T =>
                  gε (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt (σ k)) τ.val -
                    gε (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt (σ l)) τ.val)
                  p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
        ∃ U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, H),
          Tendsto (fun k => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandPath (b := b) (T := T) j
            (g (σ k)) ((hgsmooth (σ k)).continuous)) atTop (𝓝 U) := by
  obtain ⟨U0, W, g, d, _, _, _, _, _, _, _, _, hgsmooth, hdsmooth,
      _, _, _, hformula, hdformula, hderivative, hderivativeIntegral,
      hFstrong, hDstrong, hGstrong, hAllWidth⟩ :=
    sourceA3_step2_reflection_smoothing j hbt hu hf hweak
  obtain ⟨gε, dε, hρspec, hρscale, hgεsmooth, hdεsmooth, hεIcc, hgεOn, hdεOn,
      hgεformula, hdεformula, hkernel, hεdual, hεstrongG, hεstrongD⟩ := hAllWidth
  have hseqG (k : ℕ) (t : ℝ) :
      gε (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt k) t = g k t := by
    calc
      gε (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt k) t =
          ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
            sourceA3Kernel (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt k) (t-s.val) •
              PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b) :=
        hgεformula _ _
      _ = g k t := (hformula k t).symm
  have hseqDual (k : ℕ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (deriv (g k) t.val)) =
        dε (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt k) t.val := by
    calc
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (deriv (g k) t.val)) =
          ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
            sourceA3Kernel (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt k) (t.val-s.val) •
              PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative f s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b) :=
        hderivativeIntegral k t
      _ = dε (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt k) t.val :=
        (hdεformula _ _).symm
  let F (k : ℕ) : PParabolic.FunctionSpaces.Evolution.Time b T → V := fun t => g k t.val
  have hFmem (k : ℕ) : MemLp (F k) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction (hgsmooth k).continuous p.q
  let X (k : ℕ) : Lp V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := (hFmem k).toLp (F k)
  let Z : Lp V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := hu.toLp u
  have hFstrongFun : Tendsto (fun k => eLpNorm (F k-u) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) := by
    have heq : (fun k => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => g k t.val-u t) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) = (fun k => eLpNorm (F k-u) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by
      funext k
      congr 1
    rw [← heq]
    exact hFstrong
  have hLpStrong : Tendsto X atTop (𝓝 Z) := by
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hFmem u hu).2 hFstrongFun
  obtain ⟨σ, hσ, hAEclass⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hLpStrong).exists_seq_tendsto_ae
  have hrepAll : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ k,
      X (σ k) t = F (σ k) t := ae_all_iff.mpr (fun k => (hFmem (σ k)).coeFn_toLp)
  have hActualAE : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      Tendsto (fun k => g (σ k) t.val) atTop (𝓝 (u t)) := by
    filter_upwards [hAEclass, hrepAll, hu.coeFn_toLp] with t hclass hrep huRep
    have hseq : (fun k => X (σ k) t) = fun k => F (σ k) t := by
      funext k
      exact hrep k
    have hlimit : Z t = u t := huRep
    rw [hseq, hlimit] at hclass
    simpa [F] using hclass
  let P : Set (PParabolic.FunctionSpaces.Evolution.Time b T) :=
    {t | Tendsto (fun k => g (σ k) t.val) atTop (𝓝 (u t))}
  have hPAE : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, t ∈ P := by
    filter_upwards [hActualAE] with t ht
    exact ht
  have hμ : (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) univ ≠ 0 := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_univ, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hbt)).ne'
  have hPnonempty : P.Nonempty := by
    by_contra hP
    have hPeq : P = ∅ := Set.not_nonempty_iff_eq_empty.mp hP
    have hzero : (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) Pᶜ = 0 := ae_iff.mp hPAE
    have hzero' : (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) univ = 0 := by simpa [hPeq] using hzero
    exact hμ hzero'
  obtain ⟨t0, ht0⟩ := hPnonempty
  have hVanchor : Tendsto (fun k => g (σ k) t0.val) atTop (𝓝 (u t0)) := ht0
  have hanchor : Tendsto (fun k => j (g (σ k) t0.val)) atTop (𝓝 (j (u t0))) :=
    j.continuous.continuousAt.tendsto.comp hVanchor
  have hanchorPair : Tendsto (fun ij : ℕ × ℕ =>
      ‖j (g (σ ij.1) t0.val)-j (g (σ ij.2) t0.val)‖^2)
      (atTop ×ˢ atTop) (𝓝 0) := by
    have hh := ((hanchor.comp tendsto_fst).sub (hanchor.comp tendsto_snd)).norm.pow 2
    convert hh using 1 <;> simp
  have hchain (k l : ℕ) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
      ‖j (g k t.val-g l t.val)‖^2 - ‖j (g k s.val-g l s.val)‖^2 =
        2 * ∫ x in s.val..t.val,
          PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (deriv (g k-g l) x)) ((g k-g l) x) := by
    let w : ℝ → V := g k-g l
    have hw : ContDiff ℝ (⊤ : ℕ∞) w := (hgsmooth k).sub (hgsmooth l)
    let d : ℝ → StrongDual ℝ V := fun x =>
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (deriv w x))
    have hd : Continuous d := (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j).continuous.comp
      (j.continuous.comp (hw.continuous_deriv (by norm_num)))
    have hprod : Continuous (fun x => d x (w x)) := hd.clm_apply hw.continuous
    have hFTC : ∫ x in s.val..t.val, d x (w x) =
        (1 / 2 : ℝ) * ‖j (w t.val)‖^2 -
          (1 / 2 : ℝ) * ‖j (w s.val)‖^2 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hasDerivAt_smooth_gelfand_energy j hw x)
      exact hprod.intervalIntegrable _ _
    have hFTC' : ∫ x in s.val..t.val,
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (deriv (g k-g l) x)) ((g k-g l) x) =
        (1 / 2 : ℝ) * ‖j (g k t.val-g l t.val)‖^2 -
          (1 / 2 : ℝ) * ‖j (g k s.val-g l s.val)‖^2 := by
      simpa only [d, w, Pi.sub_apply] using hFTC
    calc
      ‖j (g k t.val-g l t.val)‖^2 - ‖j (g k s.val-g l s.val)‖^2 =
          2 * ((1 / 2 : ℝ) * ‖j (g k t.val-g l t.val)‖^2 -
            (1 / 2 : ℝ) * ‖j (g k s.val-g l s.val)‖^2) := by ring
      _ = 2 * ∫ x in s.val..t.val,
          PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (deriv (g k-g l) x)) ((g k-g l) x) := by
        rw [← hFTC']
  have hchainε (e δ : {r : ℝ // 0 < r})
      (he : e.val < (T-b)/2) (hδ : δ.val < (T-b)/2)
      (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
      ‖j (gε e t.val-gε δ t.val)‖^2 -
          ‖j (gε e s.val-gε δ s.val)‖^2 =
        2 * ∫ x in s.val..t.val,
          (dε e x-dε δ x) (gε e x-gε δ x) := by
    let w : ℝ → V := gε e-gε δ
    have hw : ContDiff ℝ (⊤ : ℕ∞) w := (hgεsmooth e).sub (hgεsmooth δ)
    have hderivW : deriv w = fun x => deriv (gε e) x-deriv (gε δ) x := by
      funext x
      exact deriv_sub ((hgεsmooth e).differentiable (by norm_num)).differentiableAt
        ((hgεsmooth δ).differentiable (by norm_num)).differentiableAt
    let qW : ℝ → StrongDual ℝ V := fun x =>
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (deriv w x))
    have hqW : Continuous qW := (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j).continuous.comp
      (j.continuous.comp (hw.continuous_deriv (by norm_num)))
    have hprod : Continuous (fun x => qW x (w x)) := hqW.clm_apply hw.continuous
    have hFTC : ∫ x in s.val..t.val, qW x (w x) =
        (1 / 2 : ℝ) * ‖j (w t.val)‖^2 -
          (1 / 2 : ℝ) * ‖j (w s.val)‖^2 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hasDerivAt_smooth_gelfand_energy j hw x)
      exact hprod.intervalIntegrable _ _
    have hEqOn : Set.EqOn (fun x => qW x (w x))
        (fun x => (dε e x-dε δ x) (gε e x-gε δ x))
        (Set.uIcc s.val t.val) := by
      intro x hx
      have hx' := Set.mem_uIcc.mp hx
      have hxBT : x ∈ Set.Icc b T := by
        rcases hx' with hxt | htx
        · exact ⟨le_trans s.property.1 hxt.1, le_trans hxt.2 t.property.2⟩
        · exact ⟨le_trans t.property.1 htx.1, le_trans htx.2 s.property.2⟩
      have hxJ := hεIcc hxBT
      have hde := hεdual e he x hxJ
      have hdd := hεdual δ hδ x hxJ
      have hqEq : qW x = dε e x-dε δ x := by
        dsimp [qW]
        rw [hderivW]
        simp only [map_sub]
        rw [hde, hdd]
      dsimp [w]
      rw [hqEq]
    have hPair := intervalIntegral.integral_congr (μ := volume) hEqOn
    calc
      ‖j (gε e t.val-gε δ t.val)‖^2 -
          ‖j (gε e s.val-gε δ s.val)‖^2 =
        2 * ((1 / 2 : ℝ) * ‖j (w t.val)‖^2 -
          (1 / 2 : ℝ) * ‖j (w s.val)‖^2) := by
          change ‖j (w t.val)‖^2 - ‖j (w s.val)‖^2 = _
          ring
      _ = 2 * ∫ x in s.val..t.val, qW x (w x) := by rw [← hFTC]
      _ = 2 * ∫ x in s.val..t.val,
          (dε e x-dε δ x) (gε e x-gε δ x) := by rw [hPair]

  let Fσ (k : ℕ) : PParabolic.FunctionSpaces.Evolution.Time b T → V := fun t => g (σ k) t.val
  let G (k : ℕ) : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ V :=
    PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative (b := b) (T := T) j (g k)
  let Gσ (k : ℕ) : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ V := G (σ k)
  have hFσmem (k : ℕ) : MemLp (Fσ k) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    hFmem (σ k)
  have hGσmem (k : ℕ) : MemLp (Gσ k) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction ((PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j).continuous.comp
      (j.continuous.comp ((hgsmooth (σ k)).continuous_deriv (by norm_num)))) p.dual.q
  have hFσlim : Tendsto (fun k => eLpNorm (Fσ k-u) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) :=
    hFstrongFun.comp hσ.tendsto_atTop
  have hGstrongFun : Tendsto (fun k => eLpNorm (G k-f) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) := by
    have heq : (fun k => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative (b := b) (T := T) j (g k) t-f t)
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) =
        (fun k => eLpNorm (G k-f) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by
      funext k
      congr 1
    rw [← heq]
    exact hGstrong
  have hGσlim : Tendsto (fun k => eLpNorm (Gσ k-f) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) :=
    hGstrongFun.comp hσ.tendsto_atTop
  have hFpair := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_pair_lpNorm p.q_one_lt.le
    hFσmem hu hFσlim
  have hGpair := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.width_pair_lpNorm p.dual.q_one_lt.le
    hGσmem hf hGσlim
  let R (ij : ℕ × ℕ) : ℝ :=
    ‖j (g (σ ij.1) t0.val)-j (g (σ ij.2) t0.val)‖^2 +
      2 * lpNorm (Gσ ij.1-Gσ ij.2) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) *
        lpNorm (Fσ ij.1-Fσ ij.2) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  have hR : Tendsto R (atTop ×ˢ atTop) (𝓝 0) := by
    have hprod := (hGpair.const_mul 2).mul hFpair
    simpa only [R, mul_zero, zero_mul, add_zero] using hanchorPair.add hprod
  have hbound (ij : ℕ × ℕ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
      ‖j (g (σ ij.1) t.val)-j (g (σ ij.2) t.val)‖^2 ≤ R ij := by
    let w : ℝ → V := g (σ ij.1)-g (σ ij.2)
    have hw : ContDiff ℝ (⊤ : ℕ∞) w :=
      (hgsmooth (σ ij.1)).sub (hgsmooth (σ ij.2))
    have hder : deriv w = fun x => deriv (g (σ ij.1)) x-deriv (g (σ ij.2)) x := by
      funext x
      exact deriv_sub ((hgsmooth (σ ij.1)).differentiable (by norm_num)).differentiableAt
        ((hgsmooth (σ ij.2)).differentiable (by norm_num)).differentiableAt
    have hdualEq : (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
        (j (deriv w τ.val))) = Gσ ij.1-Gσ ij.2 := by
      funext τ
      simp only [hder, Pi.sub_apply, Gσ, G,
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative, map_sub]
    have hvalueEq : (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => w τ.val) = Fσ ij.1-Fσ ij.2 := by
      funext τ
      rfl
    have hdualPoint (τ : PParabolic.FunctionSpaces.Evolution.Time b T) : PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
        (j (deriv w τ.val)) = (Gσ ij.1-Gσ ij.2) τ := congrFun hdualEq τ
    have hvaluePoint (τ : PParabolic.FunctionSpaces.Evolution.Time b T) : w τ.val = (Fσ ij.1-Fσ ij.2) τ :=
      congrFun hvalueEq τ
    have hintegrand : (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T =>
        ‖PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (deriv w τ.val))‖ * ‖w τ.val‖) =
        (fun τ => ‖(Gσ ij.1-Gσ ij.2) τ‖ * ‖(Fσ ij.1-Fσ ij.2) τ‖) := by
      funext τ
      rw [hdualPoint, hvaluePoint]
    have he := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smooth_gelfand_norm_sq_sub_le j hw (PParabolic.FunctionSpaces.Evolution.Time.toClosed t0) t
    rw [hintegrand] at he
    have hprod := PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_mul_norm_le_time_Lp p
      ((hGσmem ij.1).sub (hGσmem ij.2)) ((hFσmem ij.1).sub (hFσmem ij.2))
    rw [toReal_eLpNorm ((hGσmem ij.1).sub (hGσmem ij.2)).aestronglyMeasurable,
      toReal_eLpNorm ((hFσmem ij.1).sub (hFσmem ij.2)).aestronglyMeasurable] at hprod
    have henergy :
        ‖j (g (σ ij.1) t.val)-j (g (σ ij.2) t.val)‖^2 -
          ‖j (g (σ ij.1) t0.val)-j (g (σ ij.2) t0.val)‖^2 ≤
        2 * ∫ τ, ‖(Gσ ij.1-Gσ ij.2) τ‖ * ‖(Fσ ij.1-Fσ ij.2) τ‖
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      change ‖j (w t.val)‖^2-‖j (w t0.val)‖^2 ≤ _ at he
      simpa only [w, Pi.sub_apply, map_sub] using he
    linarith only [henergy, hprod]
  have hanchored (k l : ℕ) :
      sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T =>
        ‖j (g (σ k) t.val-g (σ l) t.val)‖^2)) ≤
        ‖j (g (σ k) t0.val-g (σ l) t0.val)‖^2 +
          2 * lpNorm
            (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T =>
              PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative (b := b) (T := T) j (g (σ k)) τ -
                PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative (b := b) (T := T) j (g (σ l)) τ)
            p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) *
            lpNorm (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => g (σ k) τ.val-g (σ l) τ.val)
              p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    apply csSup_le
    · exact ⟨_, PParabolic.FunctionSpaces.Evolution.initialTime hbt, rfl⟩
    · rintro x ⟨t, rfl⟩
      calc
        ‖j (g (σ k) t.val-g (σ l) t.val)‖^2 =
            ‖j (g (σ k) t.val)-j (g (σ l) t.val)‖^2 := by rw [map_sub]
        _ ≤ R (k,l) := hbound (k,l) t
        _ = ‖j (g (σ k) t0.val-g (σ l) t0.val)‖^2 +
              2 * lpNorm (Gσ k-Gσ l) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) *
                lpNorm (Fσ k-Fσ l) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
            simp [R]
        _ = ‖j (g (σ k) t0.val-g (σ l) t0.val)‖^2 +
              2 * lpNorm
                (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T =>
                  PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative (b := b) (T := T) j (g (σ k)) τ -
                    PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative (b := b) (T := T) j (g (σ l)) τ)
                p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) *
                lpNorm (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => g (σ k) τ.val-g (σ l) τ.val)
                  p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
            rfl
  have hanchoredConv (k l : ℕ) :
      sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T =>
        ‖j (g (σ k) t.val-g (σ l) t.val)‖^2)) ≤
        ‖j (g (σ k) t0.val-g (σ l) t0.val)‖^2 +
          2 * lpNorm
            (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T =>
              dε (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt (σ k)) τ.val -
                dε (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt (σ l)) τ.val)
            p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) *
            lpNorm (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T =>
              gε (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt (σ k)) τ.val -
                gε (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt (σ l)) τ.val)
              p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    have hDpoint (m : ℕ) (τ : PParabolic.FunctionSpaces.Evolution.Time b T) :
        dε (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt (σ m)) τ.val =
          PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative (b := b) (T := T) j
            (g (σ m)) τ := by
      have hh := hseqDual (σ m) (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)
      simpa only [PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val, PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative] using hh.symm
    have hDfun : (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T =>
        dε (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt (σ k)) τ.val -
          dε (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt (σ l)) τ.val) =
        (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T =>
          PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative (b := b) (T := T) j
              (g (σ k)) τ -
            PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative (b := b) (T := T) j
              (g (σ l)) τ) := by
      funext τ
      rw [hDpoint k τ, hDpoint l τ]
    have hFfun : (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T =>
        gε (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt (σ k)) τ.val -
          gε (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt (σ l)) τ.val) =
        (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => g (σ k) τ.val-g (σ l) τ.val) := by
      funext τ
      rw [hseqG (σ k) τ.val, hseqG (σ l) τ.val]
    have hDnorm : lpNorm
        (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T =>
          dε (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt (σ k)) τ.val -
            dε (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt (σ l)) τ.val)
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        lpNorm (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T =>
          PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative (b := b) (T := T) j
              (g (σ k)) τ -
            PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative (b := b) (T := T) j
              (g (σ l)) τ)
          p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by rw [hDfun]
    have hFnorm : lpNorm
        (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T =>
          gε (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt (σ k)) τ.val -
            gε (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt (σ l)) τ.val)
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        lpNorm (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => g (σ k) τ.val-g (σ l) τ.val)
          p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by rw [hFfun]
    calc
      _ ≤ _ := hanchored k l
      _ = _ := by rw [← hDnorm, ← hFnorm]

  let Y (k : ℕ) : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, H) :=
    PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandPath (b := b) (T := T) j
      (g (σ k)) ((hgsmooth (σ k)).continuous)
  have hnonneg (ij : ℕ × ℕ) : 0 ≤ R ij :=
    le_trans (sq_nonneg _) (hbound ij (PParabolic.FunctionSpaces.Evolution.initialTime hbt))
  have hCauchy : CauchySeq Y := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.2
    rw [← prod_atTop_atTop_eq]
    apply squeeze_zero (fun _ => dist_nonneg) _ (by
      simpa only [Real.sqrt_zero] using hR.sqrt)
    intro ij
    rw [dist_eq_norm]
    apply (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).2
    intro t
    apply (Real.le_sqrt (norm_nonneg _) (hnonneg ij)).2
    exact hbound ij t
  obtain ⟨U, hU⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨g, hgsmooth, gε, dε, hρspec, hρscale, hgεsmooth, hdεsmooth, hεIcc,
    hgεOn, hdεOn, hgεformula, hdεformula, hkernel, hεdual,
    hεstrongG, hεstrongD, hformula, hseqG, hseqDual, hchainε,
    hchain, hFstrong, hGstrong, σ, hσ, hActualAE, t0, hVanchor,
    hanchor, ?_, ?_, U, ?_⟩
  · intro k l
    exact hanchored k l
  · intro k l
    exact hanchoredConv k l
  · simpa only [Y] using hU


/-- Identify the uniform H limit with the original V profile, the dual
primitive, and the endpoint energy formula, including uniqueness. -/
private theorem sourceA3_step4_identification_and_energy
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {b T : ℝ} {p : PParabolic.Exponent} (j : V →L[ℝ] H)
    (hbt : b < T) {u : PParabolic.FunctionSpaces.Evolution.Time b T → V} {f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ V}
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (v : V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, f t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (j (u t)) (j v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ g : ℕ → ℝ → V,
      ∃ hgsmooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (g k),
      sourceA3UnitKernel_source_spec ∧
      (∀ e t, sourceA3Kernel e t = e.val⁻¹ * sourceA3UnitKernel (t/e.val)) ∧
      (∀ k t, g k t = ∫ s : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
        sourceA3Kernel (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt k) (t-s.val) • PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile u s
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun k => ∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T,
        ‖PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative (b := b) (T := T) j (g (σ k)) τ
          (g (σ k) τ.val) - f τ (u τ)‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) atTop (𝓝 0) ∧
      ∃ F₀ : ℝ → StrongDual ℝ V,
        AbsolutelyContinuousOnInterval F₀ b T ∧
        (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (u t))) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
          (fun t => F₀ t.val) ∧
        (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
          F₀ t.val-F₀ s.val=∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
        ∃ U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, H),
          Tendsto (fun k => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandPath (b := b) (T := T) j
            (g (σ k)) ((hgsmooth (σ k)).continuous)) atTop (𝓝 U) ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U t) = F₀ t.val) ∧
          ((fun t : PParabolic.FunctionSpaces.Evolution.Time b T => j (u t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
            (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
           (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
             PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U t)-PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U s) =
               ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
           (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
             (1/2 : ℝ)*‖U t‖^2-(1/2 : ℝ)*‖U s‖^2 =
               ∫ τ, f τ (u τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)) ∧
          (∀ U' : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, H),
            (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => j (u t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
              (fun t => U' (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) → U'=U) := by
  obtain ⟨g, hgsmooth, gε, dε, hρspec, hρscale,
      _, _, _, _, _, _, _, _, _, _, _, hformula, _, _, _, _,
      hFstrong, hGstrong, σ, hσ, _, t0, _, hanchor, hanchored, _, U, hU⟩ :=
    sourceA3_step3_uniform_H_limit j hbt hu hf hweak
  obtain ⟨F₀, hF₀AC, hF₀AE, hF₀inc⟩ :=
    sourceA3_step1_primitive j hbt hu hf hweak
  let F (k : ℕ) : PParabolic.FunctionSpaces.Evolution.Time b T → V := fun t => g (σ k) t.val
  let G (k : ℕ) : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ V :=
    PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative (b := b) (T := T) j (g (σ k))
  have hFmem (k : ℕ) : MemLp (F k) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction (hgsmooth (σ k)).continuous p.q
  have hGmem (k : ℕ) : MemLp (G k) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction ((PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j).continuous.comp
      (j.continuous.comp ((hgsmooth (σ k)).continuous_deriv (by norm_num)))) p.dual.q
  have hFstrongFun : Tendsto (fun k => eLpNorm (F k-u) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) := by
    have heq : (fun k => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => g (σ k) t.val-u t) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) = (fun k => eLpNorm (F k-u) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by
      funext k
      congr 1
    rw [← heq]
    exact hFstrong.comp hσ.tendsto_atTop
  have hGstrongFun : Tendsto (fun k => eLpNorm (G k-f) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) := by
    have heq : (fun k => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smoothGelfandDualDerivative (b := b) (T := T) j (g (σ k)) t-f t)
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) =
        (fun k => eLpNorm (G k-f) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by
      funext k
      congr 1
    rw [← heq]
    exact hGstrong.comp hσ.tendsto_atTop
  have hpoint (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : Tendsto (fun k => j (g (σ k) t.val)) atTop (𝓝 (U t)) :=
    ((continuous_eval_const t).tendsto U).comp hU
  have hVstrong : Tendsto (fun k => (hFmem k).toLp (F k)) atTop
      (𝓝 (hu.toLp u)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hFmem u hu).2 hFstrongFun
  let JLp : Lp V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ] Lp H p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    j.compLpL p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  have hHclassStrong : Tendsto (fun k => JLp ((hFmem k).toLp (F k))) atTop
      (𝓝 (JLp (hu.toLp u))) :=
    JLp.continuous.tendsto (hu.toLp u) |>.comp hVstrong
  have hJmem (k : ℕ) : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => j (F k t)) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := j.comp_memLp' (hFmem k)
  have hJbase : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => j (u t)) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    j.comp_memLp' hu
  have hclassEq (k : ℕ) : JLp ((hFmem k).toLp (F k)) =
      (hJmem k).toLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => j (F k t)) := by
    apply Lp.ext
    filter_upwards [j.coeFn_compLpL ((hFmem k).toLp (F k)),
      (hFmem k).coeFn_toLp, (hJmem k).coeFn_toLp] with t hmap hF hJ
    change JLp ((hFmem k).toLp (F k)) t = _ at hmap
    rw [hmap, hF, hJ]
  have hbaseEq : JLp (hu.toLp u) = hJbase.toLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => j (u t)) := by
    apply Lp.ext
    filter_upwards [j.coeFn_compLpL (hu.toLp u), hu.coeFn_toLp,
      hJbase.coeFn_toLp] with t hmap huRep hJ
    change JLp (hu.toLp u) t = _ at hmap
    rw [hmap, huRep, hJ]
  have hImageLpStrong : Tendsto (fun k => (hJmem k).toLp
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => j (F k t))) atTop
      (𝓝 (hJbase.toLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => j (u t)))) := by
    convert hHclassStrong using 1
    · funext k
      exact hclassEq k
    · exact congrArg (fun x => 𝓝 x) hbaseEq.symm
  have hJlim : Tendsto (fun k => eLpNorm
      ((fun t : PParabolic.FunctionSpaces.Evolution.Time b T => j (F k t))-(fun t => j (u t))) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun k t => j (F k t)) hJmem (fun t => j (u t)) hJbase).1 hImageLpStrong
  have hInMeasure1 := tendstoInMeasure_of_tendsto_eLpNorm p.q_ne_zero
    (fun k => (hJmem k).aestronglyMeasurable) hJbase.aestronglyMeasurable hJlim
  have hInMeasure2 := tendstoInMeasure_of_tendsto_ae
    (fun k => (hJmem k).aestronglyMeasurable)
    (Eventually.of_forall fun t : PParabolic.FunctionSpaces.Evolution.Time b T => hpoint (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
  have hAE : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => j (u t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := tendstoInMeasure_ae_unique hInMeasure1 hInMeasure2
  have hJdualAE : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure b T] (fun t => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (u t))) := by
    filter_upwards [hAE] with t ht
    exact congrArg (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j) ht.symm
  have hF₀c : ContinuousOn F₀ (Icc b T) := by
    simpa only [uIcc_of_le hbt.le] using hF₀AC.continuousOn
  let F₀path : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, StrongDual ℝ V) :=
    ⟨fun t => F₀ t.val, hF₀c.domRestrict⟩
  have hF₀aeClosed : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (u t))) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure b T] (fun t => F₀path (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
    change (fun t => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (u t))) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      (fun t => F₀ t.val)
    exact hF₀AE
  have hUdual : (⟨fun t => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U t),
      (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j).continuous.comp U.continuous⟩ :
        C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, StrongDual ℝ V)) = F₀path := by
    apply PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hbt
    exact hJdualAE.trans hF₀aeClosed
  have hUdualAt (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U t) = F₀ t.val := by
    have hh := congrArg (fun q : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, StrongDual ℝ V) => q t) hUdual
    exact hh
  have henergy := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.energy_identity_of_strong_filter p j hf hu
    (fun k => g (σ k)) (fun k => hgsmooth (σ k)) hFstrongFun hGstrongFun U hpoint
  have hdualInc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U t)-PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U s) =
        ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
    intro s t hst
    calc
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U t)-PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U s) =
          F₀ t.val-F₀ s.val := by rw [hUdualAt t, hUdualAt s]
      _ = ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := hF₀inc s t hst
  have hunique : ∀ U' : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, H),
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => j (u t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
        (fun t => U' (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) → U'=U := by
    intro U' hU'
    apply PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hbt U' U
    exact hU'.symm.trans hAE
  refine ⟨g, hgsmooth, hρspec, hρscale, hformula, σ, hσ, henergy.1,
    F₀, hF₀AC, hF₀AE, hF₀inc, U, hU, ?_, ?_, hunique⟩
  · intro t
    exact hUdualAt t
  · exact ⟨hAE, hdualInc, henergy.2⟩

/-- The unique H-continuous representative, the V*-primitive identity at every
endpoint, and the energy identity at every endpoint. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Resolutivity.Obstacle.sourceA3_parent
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {b T : ℝ} {p : PParabolic.Exponent} (j : V →L[ℝ] H)
    (hbt : b < T) {u : PParabolic.FunctionSpaces.Evolution.Time b T → V} {f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ V}
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (v : V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, f t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (j (u t)) (j v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃! U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, H),
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => j (u t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
        (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U t)-PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U s) =
          ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        (1/2 : ℝ)*‖U t‖^2-(1/2 : ℝ)*‖U s‖^2 =
          ∫ τ, f τ (u τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  obtain ⟨g, hgsmooth, _, _, hformula, σ, hσ, hpair, F₀, hF₀AC, hF₀AE,
      hF₀inc, U, hU, hUprim, hparent, hunique⟩ :=
    Wiener.Resolutivity.Obstacle.sourceA3_step4_identification_and_energy j hbt hu hf hweak
  refine ⟨U, hparent, ?_⟩
  intro U' hU'
  exact hunique U' hU'.1

end Wiener.Resolutivity.Obstacle
end
