/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Classes
public import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
public import PParabolic.FunctionSpaces.Sobolev.LipschitzSobolevComposition
public import PParabolic.FunctionSpaces.Sobolev.CompactSobolevLocality
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.TraceKernel
import PParabolic.Equation.Operator.Euler.FluxCalculus
import PParabolic.Supersolutions.Properties
import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.ZeroTraceIdeal
import PParabolic.Equation.Weak.Basic.Integrability
import PParabolic.Equation.Weak.PrimitiveDifference.Constant
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import PParabolic.Equation.Weak.Basic.DownwardJump
import PParabolic.FunctionSpaces.Sobolev.CompactSobolevZeroTrace
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.NonnegativeDensity
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Localization
import PParabolic.Existence.Rothe.Variational.EulerDual
import Mathlib.MeasureTheory.Function.Holder
import PParabolic.Analysis.EuclideanMidpoint
import PParabolic.Analysis.EuclideanMidpointIntegral
import PParabolic.FunctionSpaces.Sobolev.ZeroTracePoincare
import PParabolic.Existence.Rothe.Variational.StepFunctional
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletBanach
import PParabolic.Analysis.MinimizingSequence
import PParabolic.Analysis.EpsilonYoung
import PParabolic.Equation.Operator.Euler.GradientVariation
import PParabolic.Analysis.ConjugateExponent
import Mathlib.Analysis.Calculus.LocalExtr.Basic

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal ContDiff
namespace Wiener.Comparison

@[expose] def _root_.PParabolic.Elliptic.Internal.Comparison.centeredBall {n : ℕ} (x0 : PParabolic.Space n) (r : ℝ) : Set (PParabolic.Space n) :=
  {x | PParabolic.spatialLength (x-x0) < r}

/-- Local Sobolev membership up to a boundary portion, on every smaller ball. -/
@[expose] def _root_.PParabolic.Elliptic.Internal.Comparison.HasBoundarySobolev {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (x0 : PParabolic.Space n) (r0 : ℝ) (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n) : Prop :=
  ∀ r, 0 < r → r < r0 →
    MemLp w p.q (volume.restrict (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)) ∧
    MemLp G p.q (volume.restrict (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)) ∧
    PParabolic.FunctionSpaces.HasWeakGradientOn (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) w (fun x i => G x i)

/-- Literal local zero trace: every smooth compact localization is in W_0^{1,p}(D).
No continuous boundary values or zero-extension PDE is built into this definition. -/
@[expose] def _root_.PParabolic.Elliptic.Internal.Comparison.HasLocalZeroTrace {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (x0 : PParabolic.Space n) (r0 : ℝ) (w : PParabolic.Space n → ℝ) : Prop :=
  ∀ χ : PParabolic.Space n → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
    tsupport χ ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0 →
    ∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q, v.toW1pFunction.toFun =ᵐ[volume.restrict D] (fun x => χ x*w x)

@[expose] def _root_.PParabolic.Elliptic.Internal.Comparison.LocalEllipticSubsolution {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (x0 : PParabolic.Space n) (r0 : ℝ) (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (F : ℝ) : Prop :=
  PParabolic.Elliptic.Internal.Comparison.HasBoundarySobolev p D x0 r0 w G ∧
  ∀ φ : PParabolic.FunctionSpaces.W10pFunction D p.q,
    (∀ᵐ x ∂volume.restrict D, 0 ≤ φ.toW1pFunction.toFun x) →
    HasCompactSupport φ.toW1pFunction.toFun →
    tsupport φ.toW1pFunction.toFun ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0 →
    (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (G x))
      (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x))) ≤ F*∫ x in D, φ.toW1pFunction.toFun x

theorem _root_.PParabolic.Elliptic.Internal.Comparison.w10p_zero_extension_weakGradient {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (w : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ (D.indicator w.toFun)
      (fun x i => D.indicator (fun y => w.grad y i) x) := by
  have hv : MemLp (D.indicator w.toFun) p.q volume :=
    (memLp_indicator_iff_restrict ho.measurableSet).2 w.memLp
  have hg (i : Fin n) : MemLp (D.indicator (fun y => w.grad y i)) p.q volume :=
    (memLp_indicator_iff_restrict ho.measurableSet).2 (w.gradMemLp i)
  have ham (k : ℕ) : MemLp (w.approx k) p.q volume :=
    (w.approx_smooth k).continuous.memLp_of_hasCompactSupport (w.approx_hasCompactSupport k)
  have hgm (k : ℕ) (i : Fin n) : MemLp
      (fun x => fderiv ℝ (w.approx k) x (PParabolic.FunctionSpaces.Internal.basisVec i)) p.q volume :=
    (((w.approx_smooth k).continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((w.approx_hasCompactSupport k).fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i))
  have hvzero (k : ℕ) {x : PParabolic.Space n} (hx : x ∉ D) : w.approx k x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hs => hx (w.approx_support_subset k hs))
  have hgzero (k : ℕ) (i : Fin n) {x : PParabolic.Space n} (hx : x ∉ D) :
      fderiv ℝ (w.approx k) x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ (w.approx k) y (PParabolic.FunctionSpaces.Internal.basisVec i)) (fun hs => hx
      (((tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)).trans (w.approx_support_subset k)) hs))
  have hval : Tendsto (fun k => eLpNorm
      (fun x => w.approx k x - D.indicator w.toFun x) p.q volume) atTop (𝓝 0) := by
    apply w.tendsto_approx.congr
    intro k
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict ho.measurableSet]
    congr 1
    funext x
    by_cases hx : x ∈ D
    · simp only [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx, hvzero k hx, sub_zero]
  have hgrad (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun x => fderiv ℝ (w.approx k) x (PParabolic.FunctionSpaces.Internal.basisVec i) -
        D.indicator (fun y => w.grad y i) x) p.q volume) atTop (𝓝 0) := by
    apply (w.tendsto_approx_grad i).congr
    intro k
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict ho.measurableSet]
    congr 1
    funext x
    by_cases hx : x ∈ D
    · simp only [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx, hgzero k i hx, sub_zero]
  apply PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.of_tendsto_eLpNorm p
  · simpa only [Measure.restrict_univ] using hv
  · intro i
    simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using hg i
  · intro k
    simpa only [Measure.restrict_univ] using ham k
  · intro k i
    simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using hgm k i
  · intro k i
    exact PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.of_contDiff_univ ((w.approx_smooth k).of_le (by norm_num))
  · simpa only [Measure.restrict_univ] using hval
  · intro i
    simpa only [Measure.restrict_univ] using hgrad i


theorem _root_.PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen {n : ℕ} (x0 : PParabolic.Space n) (r : ℝ) :
    IsOpen (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) := by
  have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength (x-x0)) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, Function.comp_def, Pi.sub_apply, id_eq, PParabolic.HilbertVec.ofVecL_apply] using
      ((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm
  exact isOpen_Iio.preimage hc

theorem _root_.PParabolic.Elliptic.Internal.Comparison.local_zero_trace_zero_extension_sobolev {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (x0 : PParabolic.Space n) (r0 : ℝ)
    (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (hw : PParabolic.Elliptic.Internal.Comparison.HasBoundarySobolev p D x0 r0 w G)
    (ht : PParabolic.Elliptic.Internal.Comparison.HasLocalZeroTrace p D x0 r0 w) :
    PParabolic.Elliptic.Internal.Comparison.HasBoundarySobolev p univ x0 r0 (D.indicator w) (D.indicator G) := by
  intro r hr hrr
  obtain ⟨hwm, hGm, hwg⟩ := hw r hr hrr
  let K := (fun y : PParabolic.HilbertVec n => y.toVec+x0) '' Metric.closedBall 0 r
  have hK : IsCompact K := (isCompact_closedBall (0 : PParabolic.HilbertVec n) r).image
    ((PParabolic.HilbertVec.continuousLinearEquivVec n).continuous.add continuous_const)
  have hBK : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ⊆ K := by
    intro x hx
    refine ⟨PParabolic.HilbertVec.ofVec (x-x0), ?_, ?_⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right, ← PParabolic.Analysis.spatialLength_eq_norm] using hx.le
    · simp only [PParabolic.HilbertVec.toVec_ofVec, sub_add_cancel]
  have hKr0 : K ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0 := by
    rintro x ⟨y, hy, rfl⟩
    change PParabolic.spatialLength (y.toVec+x0-x0) < r0
    rw [add_sub_cancel_right, PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVec_toVec]
    have hy' : ‖y‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
    exact hy'.trans_lt hrr
  obtain ⟨χ, hχ, hcχ, hsχ, _hχ01, hχnear⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r0) hKr0
  have hχone (x) (hx : x ∈ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) : χ x = 1 :=
    subset_of_mem_nhdsSet hχnear (hBK hx)
  obtain ⟨v, hv⟩ := ht χ hχ hcχ hsχ
  have hB := PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r
  have hDB := ho.inter hB
  have hvw : v.toFun =ᵐ[volume.restrict (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)] w := by
    filter_upwards [hv.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl)),
      ae_restrict_mem hDB.measurableSet] with x hx hxD
    rw [hx, hχone x hxD.2, one_mul]
  have hvg : PParabolic.FunctionSpaces.HasWeakGradientOn (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) w v.grad :=
    (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := (PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono inter_subset_left v.hasWeakGradient)) hvw
      (fun _ => EventuallyEq.rfl))
  have hgrad := PParabolic.FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp p hDB
    (fun i => (v.gradMemLp i).mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
    (fun i => hGm.eval_piLp i) hvg hwg
  have hvalue : D.indicator v.toFun =ᵐ[volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)] D.indicator w := by
    have hva := (ae_restrict_iff' ho.measurableSet).mp hv
    filter_upwards [hva.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem hB.measurableSet] with x hx hxB
    by_cases hxD : x ∈ D
    · simp only [indicator_of_mem hxD, hx hxD, hχone x hxB, one_mul]
    · simp only [indicator_of_notMem hxD]
  have hgradient (i : Fin n) :
      (fun x => D.indicator (fun y => v.grad y i) x) =ᵐ[volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)]
        (fun x => D.indicator G x i) := by
    have hi := (ae_restrict_iff' hDB.measurableSet).mp (hgrad i)
    filter_upwards [hi.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem hB.measurableSet] with x hx hxB
    by_cases hxD : x ∈ D
    · simpa only [indicator_of_mem hxD] using hx ⟨hxD,hxB⟩
    · simp only [indicator_of_notMem hxD, PiLp.zero_apply]
  have hGV : MemLp (D.indicator (fun x => PParabolic.HilbertVec.ofVec (v.grad x))) p.q volume :=
    (memLp_indicator_iff_restrict ho.measurableSet).2 (MemLp.of_eval_piLp v.gradMemLp)
  have hGeq : D.indicator (fun x => PParabolic.HilbertVec.ofVec (v.grad x))
      =ᵐ[volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)] D.indicator G := by
    filter_upwards [eventually_all.mpr hgradient] with x hx
    apply PiLp.ext
    intro i
    convert hx i using 1
    by_cases hxD : x ∈ D
    · simp only [indicator_of_mem hxD]
    · simp only [indicator_of_notMem hxD, PiLp.zero_apply]
  have hvglobal : MemLp (D.indicator v.toFun) p.q volume :=
    (memLp_indicator_iff_restrict ho.measurableSet).2 v.memLp
  have hweak := PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono (subset_univ (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r))
    (PParabolic.Elliptic.Internal.Comparison.w10p_zero_extension_weakGradient p ho v)
  simpa only [univ_inter] using
    (show MemLp (D.indicator w) p.q (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)) ∧
      MemLp (D.indicator G) p.q (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)) ∧
      PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) (D.indicator w) (fun x i => D.indicator G x i) from
      ⟨MemLp.ae_eq hvalue (hvglobal.restrict _), MemLp.ae_eq hGeq (hGV.restrict _),
        (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hweak) hvalue hgradient)⟩)
theorem _root_.PParabolic.Elliptic.Internal.Comparison.centeredBall_isBounded {n : ℕ} (x0 : PParabolic.Space n) (r : ℝ) :
    Bornology.IsBounded (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) := by
  apply (Metric.isBounded_ball (x := x0) (r := r)).subset
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm]
  have hnorm : ‖x-x0‖ ≤ PParabolic.spatialLength (x-x0) := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    exact PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec (x-x0)) i
  exact hnorm.trans_lt hx

theorem _root_.PParabolic.Elliptic.Internal.Comparison.boundary_sobolev_gradient_zero_on_level {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (x0 : PParabolic.Space n) (r0 : ℝ)
    (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (hw : PParabolic.Elliptic.Internal.Comparison.HasBoundarySobolev p D x0 r0 w G)
    (r : ℝ) (hr : 0 < r) (hrr : r < r0) (c : ℝ) :
    ∀ᵐ x ∂volume.restrict (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r), w x = c → G x = 0 := by
  obtain ⟨hwm, hGm, hwg⟩ := hw r hr hrr
  let v : PParabolic.FunctionSpaces.W1pFunction (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) p.q :=
    { toFun := w
      grad := fun x i => G x i
      memLp := hwm
      gradMemLp := fun i => hGm.eval_piLp i
      hasWeakGradient := hwg }
  have hz := PParabolic.FunctionSpaces.Internal.sobolev_gradient_zero_on_null_preimage
    (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) (ho.inter (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r))
    ((PParabolic.Elliptic.Internal.Comparison.centeredBall_isBounded x0 r).subset inter_subset_right) p v {c} (measure_singleton c)
  filter_upwards [hz] with x hx hxc
  have hh : (fun i => G x i) = 0 := hx (show v x ∈ ({c} : Set ℝ) from hxc)
  apply PiLp.ext
  intro i
  exact congrFun hh i
theorem _root_.PParabolic.Elliptic.Internal.Comparison.exists_smaller_centeredBall_containing_compact {n : ℕ}
    (x0 : PParabolic.Space n) (r0 : ℝ) (hr0 : 0 < r0) (K : Set (PParabolic.Space n))
    (hK : IsCompact K) (hsub : K ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0) :
    ∃ r : ℝ, 0 < r ∧ r < r0 ∧ K ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r := by
  by_cases hne : K.Nonempty
  · have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength (x-x0)) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, Function.comp_def, Pi.sub_apply, id_eq,
        PParabolic.HilbertVec.ofVecL_apply] using
        ((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm
    obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne hc.continuousOn
    have hx0 : PParabolic.spatialLength (x-x0) < r0 := hsub hx
    obtain ⟨r, hxr, hrr⟩ := exists_between hx0
    have hnorm : 0 ≤ PParabolic.spatialLength (x-x0) := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      exact norm_nonneg _
    refine ⟨r, hnorm.trans_lt hxr, hrr, ?_⟩
    intro y hy
    exact (hmax hy).trans_lt hxr
  · refine ⟨r0/2, half_pos hr0, half_lt_self hr0, ?_⟩
    intro x hx
    exact (hne ⟨x,hx⟩).elim

theorem _root_.PParabolic.Elliptic.Internal.Comparison.local_boundary_flux_pairing_integrable {n : ℕ} (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) (r0 : ℝ) (hr0 : 0 < r0)
    (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (hw : PParabolic.Elliptic.Internal.Comparison.HasBoundarySobolev p univ x0 r0 w G)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0) :
    Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (G x))
      (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i))))
      (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0)) := by
  obtain ⟨r, hr, hrr, hs⟩ := PParabolic.Elliptic.Internal.Comparison.exists_smaller_centeredBall_containing_compact
    x0 r0 hr0 (tsupport φ) hcφ.isCompact hsφ
  have hG := (hw r hr hrr).2.1
  simp only [univ_inter] at hG
  have hloc : MemLp ((PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r).indicator G) p.q volume :=
    (memLp_indicator_iff_restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r).measurableSet).2 hG
  have htest : MemLp (fun x => PParabolic.HilbertVec.ofVec
      (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i))) p.q volume := by
    apply MemLp.of_eval_piLp
    intro i
    exact ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcφ.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i))
  have hint := PParabolic.Equation.Internal.integrable_pFlux_inner p hloc htest
  have heq : (fun x => inner ℝ (PParabolic.Equation.pFlux p ((PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r).indicator G x))
      (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)))) =
      (fun x => inner ℝ (PParabolic.Equation.pFlux p (G x))
        (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)))) := by
    funext x
    by_cases hx : x ∈ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r
    · rw [indicator_of_mem hx]
    · have hz (i : Fin n) : fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec i))
          (fun h => hx (hs ((tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)) h)))
      have hzero : PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) = 0 := by
        apply PiLp.ext
        exact hz
      simp only [hzero, inner_zero_right]
  rw [heq] at hint
  exact hint.restrict
private theorem boundary_sobolev_masked_flux_tendsto {n : ℕ} (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) (r0 : ℝ) (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (hw : PParabolic.Elliptic.Internal.Comparison.HasBoundarySobolev p univ x0 r0 w G)
    (r : ℝ) (hr : 0 < r) (hrr : r < r0)
    (hpos : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r), 0 ≤ w x)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ) :
    Tendsto (fun k : ℕ => ∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r,
      min 1 (((k:ℝ)+1)*w x) * inner ℝ (PParabolic.Equation.pFlux p (G x))
        (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)))) atTop
      (𝓝 (∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r, inner ℝ (PParabolic.Equation.pFlux p (G x))
        (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i))))) := by
  obtain ⟨hwm, hGm, _hwg⟩ := hw r hr hrr
  simp only [univ_inter] at hwm hGm
  let H := fun x => inner ℝ (PParabolic.Equation.pFlux p (G x))
    (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)))
  have htest : MemLp (fun x => PParabolic.HilbertVec.ofVec
      (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i))) p.q volume := by
    apply MemLp.of_eval_piLp
    intro i
    exact ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcφ.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i))
  have hH : Integrable H (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)) :=
    PParabolic.Equation.Internal.integrable_pFlux_inner p hGm (htest.restrict _)
  have hzero := PParabolic.Elliptic.Internal.Comparison.boundary_sobolev_gradient_zero_on_level p univ isOpen_univ
    x0 r0 w G hw r hr hrr 0
  simp only [univ_inter] at hzero
  apply tendsto_integral_of_dominated_convergence (fun x => ‖H x‖)
  · intro k
    exact (((continuous_const.min continuous_id).comp_aestronglyMeasurable
      (hwm.1.const_mul ((k:ℝ)+1))).mul hH.1)
  · exact hH.norm
  · intro k
    filter_upwards [hpos] with x hx
    have hα : 0 ≤ min 1 (((k:ℝ)+1)*w x) :=
      le_min zero_le_one (mul_nonneg (by positivity) hx)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hα]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans_eq (one_mul _)
  · filter_upwards [hpos, hzero] with x hx hzx
    change Tendsto (fun k : ℕ => min 1 (((k:ℝ)+1)*w x)*H x) atTop (𝓝 (H x))
    by_cases hx0 : w x = 0
    · have hHx : H x = 0 := by simp only [H, hzx hx0, PParabolic.Equation.Internal.pFlux_zero, inner_zero_left]
      simpa only [hx0, mul_zero, min_eq_right zero_le_one, hHx, zero_mul] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
    · have hxp : 0 < w x := lt_of_le_of_ne hx (Ne.symm hx0)
      obtain ⟨N, hN⟩ := exists_nat_ge (1/w x)
      have hNw : 1 ≤ (N:ℝ)*w x := (div_le_iff₀ hxp).mp hN
      have heq : (fun k : ℕ => min 1 (((k:ℝ)+1)*w x)*H x) =ᶠ[atTop]
          (fun _ => H x) := by
        filter_upwards [eventually_ge_atTop N] with k hk
        have hNk : (N:ℝ) ≤ k := Nat.cast_le.mpr hk
        have hprod := mul_le_mul_of_nonneg_right hNk hx
        rw [min_eq_left (by linarith only [hNw, hprod, hx]), one_mul]
      exact (tendsto_congr' heq).2 tendsto_const_nhds
private theorem compact_multiplier_tendsto {n : ℕ} (p : PParabolic.Exponent)
    {μ : Measure (PParabolic.Space n)} {f : ℕ → PParabolic.Space n → ℝ} (a : PParabolic.Space n → ℝ)
    (ha : Continuous a) (hca : HasCompactSupport a)
    (hf : Tendsto (fun k => eLpNorm (f k) p.q μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => a x*f k x) p.q μ) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := ha.norm.bddAbove_range_of_hasCompactSupport hca.norm
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hf (Or.inr ENNReal.ofReal_ne_top)) (fun _ => zero_le)
  intro k
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC (mem_range_self x)) (norm_nonneg _)

theorem _root_.PParabolic.Elliptic.Internal.Comparison.exists_w10p_mul_smooth {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (u : PParabolic.FunctionSpaces.W10pFunction D p.q) (a : PParabolic.Space n → ℝ) (ha : ContDiff ℝ ∞ a)
    (hca : HasCompactSupport a) :
    ∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q, v.toFun = (fun x => a x*u.toFun x) ∧
      v.grad = (fun x i => a x*u.grad x i + u.toFun x*fderiv ℝ a x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
  let f := fun x => a x*u.toFun x
  let g := fun x i => a x*u.grad x i + u.toFun x*fderiv ℝ a x (PParabolic.FunctionSpaces.Internal.basisVec i)
  let ψ := fun k x => a x*u.approx k x
  have hψ (k : ℕ) : ContDiff ℝ ∞ (ψ k) := ha.mul (u.approx_smooth k)
  have hcψ (k : ℕ) : HasCompactSupport (ψ k) := hca.mul_right
  have hsψ (k : ℕ) : tsupport (ψ k) ⊆ D :=
    tsupport_mul_subset_right.trans (u.approx_support_subset k)
  have hdc (i : Fin n) : Continuous (fun x => fderiv ℝ a x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (ha.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdca (i : Fin n) : HasCompactSupport (fun x => fderiv ℝ a x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    hca.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i)
  have hfm : PParabolic.FunctionSpaces.Internal.MemLpOn D p.q f := PParabolic.FunctionSpaces.Internal.Replacement.Order.memLp_mul_continuous_compactSupport p
    u.memLp ha.continuous hca
  have hgm (i : Fin n) : PParabolic.FunctionSpaces.Internal.MemLpOn D p.q (fun x => g x i) := by
    have h1 := PParabolic.FunctionSpaces.Internal.Replacement.Order.memLp_mul_continuous_compactSupport p
      (u.gradMemLp i) ha.continuous hca
    have h2 := PParabolic.FunctionSpaces.Internal.Replacement.Order.memLp_mul_continuous_compactSupport p u.memLp (hdc i) (hdca i)
    simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, g, Pi.add_apply, mul_comm (u.toFun _) _] using! h1.add h2
  have hdψ (k : ℕ) (x : PParabolic.Space n) (i : Fin n) :
      fderiv ℝ (ψ k) x (PParabolic.FunctionSpaces.Internal.basisVec i) = a x*fderiv ℝ (u.approx k) x (PParabolic.FunctionSpaces.Internal.basisVec i) +
        u.approx k x*fderiv ℝ a x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    rw [show ψ k = a*u.approx k from rfl,
      fderiv_mul (ha.differentiable (by norm_num)).differentiableAt
        ((u.approx_smooth k).differentiable (by norm_num)).differentiableAt]
    simp only [add_apply, smul_apply, smul_eq_mul]
  have hv : Tendsto (fun k => eLpNorm (fun x => ψ k x-f x) p.q (volume.restrict D))
      atTop (𝓝 0) := by
    have hh := Wiener.Comparison.compact_multiplier_tendsto p a ha.continuous hca u.tendsto_approx
    convert hh using 1
    funext k
    congr 1
    funext x
    dsimp only [ψ,f]
    ring
  have hg (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun x => fderiv ℝ (ψ k) x (PParabolic.FunctionSpaces.Internal.basisVec i)-g x i) p.q (volume.restrict D)) atTop (𝓝 0) := by
    have h1 := Wiener.Comparison.compact_multiplier_tendsto p a ha.continuous hca (u.tendsto_approx_grad i)
    have h2 := Wiener.Comparison.compact_multiplier_tendsto p (fun x => fderiv ℝ a x (PParabolic.FunctionSpaces.Internal.basisVec i))
      (hdc i) (hdca i) u.tendsto_approx
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_add] using! h1.add h2) (fun _ => zero_le)
    intro k
    have heq : (fun x => fderiv ℝ (ψ k) x (PParabolic.FunctionSpaces.Internal.basisVec i)-g x i) =
        (fun x => a x*(fderiv ℝ (u.approx k) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i)) +
          (fun x => fderiv ℝ a x (PParabolic.FunctionSpaces.Internal.basisVec i)*(u.approx k x-u.toFun x)) := by
      funext x
      rw [hdψ]
      dsimp only [g, Pi.add_apply]
      ring
    dsimp only
    rw [heq]
    apply eLpNorm_add_le
    · exact (PParabolic.FunctionSpaces.Internal.Replacement.Order.memLp_mul_continuous_compactSupport p
        ((((u.approx_smooth k).continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
          ((u.approx_hasCompactSupport k).fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i)) |>.restrict D |>.sub (u.gradMemLp i))
        ha.continuous hca).1
    · exact (PParabolic.FunctionSpaces.Internal.Replacement.Order.memLp_mul_continuous_compactSupport p
        (((u.approx_smooth k).continuous.memLp_of_hasCompactSupport (u.approx_hasCompactSupport k)).restrict D |>.sub u.memLp)
        (hdc i) (hdca i)).1
    · exact Fact.out
  have hweak : PParabolic.FunctionSpaces.HasWeakGradientOn D f g := PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.of_tendsto_eLpNorm p hfm hgm
    (fun k => ((hψ k).continuous.memLp_of_hasCompactSupport (hcψ k)).restrict D)
    (fun k i => (((hψ k).continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hcψ k).fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i)) |>.restrict D)
    (fun k => PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono (subset_univ D) (fun i =>
      PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.of_contDiff_univ ((hψ k).of_le (by norm_num)))) hv hg
  exact ⟨{
    toW1pFunction := {
      toFun := f
      grad := g
      memLp := hfm
      gradMemLp := hgm
      hasWeakGradient := hweak }
    approx := ψ
    approx_smooth := hψ
    approx_hasCompactSupport := hcψ
    approx_support_subset := hsψ
    tendsto_approx := hv
    tendsto_approx_grad := hg }, rfl, rfl⟩
private theorem smoothTransition_deriv_bounded :
    ∃ C : ℝ, ∀ t, |deriv Real.smoothTransition t| ≤ C := by
  have hz (x : ℝ) (hx : x ∉ Icc (0:ℝ) 1) : deriv Real.smoothTransition x = 0 := by
    have hh : x < 0 ∨ 1 < x := by simpa only [mem_Icc, not_and_or, not_le] using hx
    rcases hh with hx | hx
    · have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      exact he.deriv_eq.trans (deriv_const x 0)
    · have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (1:ℝ)) := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      exact he.deriv_eq.trans (deriv_const x 1)
  have hc : HasCompactSupport (deriv Real.smoothTransition) := by
    apply (isCompact_Icc (a := (0:ℝ)) (b := 1)).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_Icc
    intro x hx
    by_contra hnot
    exact hx (hz x hnot)
  obtain ⟨C,hC⟩ := ((show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).continuous_deriv (by norm_num)).norm.bddAbove_range_of_hasCompactSupport hc.norm
  exact ⟨C, fun t => by simpa only [Real.norm_eq_abs] using hC (mem_range_self t)⟩

private theorem boundary_sobolev_smooth_masked_flux_tendsto {n : ℕ} (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) (r0 : ℝ) (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (hw : PParabolic.Elliptic.Internal.Comparison.HasBoundarySobolev p univ x0 r0 w G)
    (r : ℝ) (hr : 0 < r) (hrr : r < r0)
    (hpos : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r), 0 ≤ w x)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ) :
    Tendsto (fun k : ℕ => ∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r,
      Real.smoothTransition (((k:ℝ)+1)*w x) * inner ℝ (PParabolic.Equation.pFlux p (G x))
        (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)))) atTop
      (𝓝 (∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r, inner ℝ (PParabolic.Equation.pFlux p (G x))
        (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i))))) := by
  obtain ⟨hwm, hGm, _hwg⟩ := hw r hr hrr
  simp only [univ_inter] at hwm hGm
  let H := fun x => inner ℝ (PParabolic.Equation.pFlux p (G x))
    (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)))
  have htest : MemLp (fun x => PParabolic.HilbertVec.ofVec
      (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i))) p.q volume := by
    apply MemLp.of_eval_piLp
    intro i
    exact ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcφ.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i))
  have hH : Integrable H (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)) :=
    PParabolic.Equation.Internal.integrable_pFlux_inner p hGm (htest.restrict _)
  have hzero := PParabolic.Elliptic.Internal.Comparison.boundary_sobolev_gradient_zero_on_level p univ isOpen_univ
    x0 r0 w G hw r hr hrr 0
  simp only [univ_inter] at hzero
  apply tendsto_integral_of_dominated_convergence (fun x => ‖H x‖)
  · intro k
    exact (((show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).continuous.comp_aestronglyMeasurable
      (hwm.1.const_mul ((k:ℝ)+1))).mul hH.1)
  · exact hH.norm
  · intro k
    filter_upwards [hpos] with x hx
    have hα : 0 ≤ Real.smoothTransition (((k:ℝ)+1)*w x) :=
      Real.smoothTransition.nonneg _
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hα]
    exact (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (norm_nonneg _)).trans_eq (one_mul _)
  · filter_upwards [hpos, hzero] with x hx hzx
    change Tendsto (fun k : ℕ => Real.smoothTransition (((k:ℝ)+1)*w x)*H x) atTop (𝓝 (H x))
    by_cases hx0 : w x = 0
    · have hHx : H x = 0 := by simp only [H, hzx hx0, PParabolic.Equation.Internal.pFlux_zero, inner_zero_left]
      simpa only [hx0, mul_zero, Real.smoothTransition.zero, hHx, zero_mul] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
    · have hxp : 0 < w x := lt_of_le_of_ne hx (Ne.symm hx0)
      obtain ⟨N, hN⟩ := exists_nat_ge (1/w x)
      have hNw : 1 ≤ (N:ℝ)*w x := (div_le_iff₀ hxp).mp hN
      have heq : (fun k : ℕ => Real.smoothTransition (((k:ℝ)+1)*w x)*H x) =ᶠ[atTop]
          (fun _ => H x) := by
        filter_upwards [eventually_ge_atTop N] with k hk
        have hNk : (N:ℝ) ≤ k := Nat.cast_le.mpr hk
        have hprod := mul_le_mul_of_nonneg_right hNk hx
        rw [Real.smoothTransition.one_of_one_le (by linarith only [hNw, hprod, hx]), one_mul]
      exact (tendsto_congr' heq).2 tendsto_const_nhds
theorem _root_.PParabolic.Elliptic.Internal.Comparison.exists_w10p_local_agreement {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (x0 : PParabolic.Space n) (r0 : ℝ)
    (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (hw : PParabolic.Elliptic.Internal.Comparison.HasBoundarySobolev p D x0 r0 w G)
    (ht : PParabolic.Elliptic.Internal.Comparison.HasLocalZeroTrace p D x0 r0 w)
    (r : ℝ) (hr : 0 < r) (hrr : r < r0) :
    ∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q,
      v.toFun =ᵐ[volume.restrict (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)] w ∧
      ∀ i, (fun x => v.grad x i) =ᵐ[volume.restrict (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)] (fun x => G x i) := by
  obtain ⟨hwm, hGm, hwg⟩ := hw r hr hrr
  let K := (fun y : PParabolic.HilbertVec n => y.toVec+x0) '' Metric.closedBall 0 r
  have hK : IsCompact K := (isCompact_closedBall (0 : PParabolic.HilbertVec n) r).image
    ((PParabolic.HilbertVec.continuousLinearEquivVec n).continuous.add continuous_const)
  have hBK : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ⊆ K := by
    intro x hx
    refine ⟨PParabolic.HilbertVec.ofVec (x-x0), ?_, ?_⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right, ← PParabolic.Analysis.spatialLength_eq_norm] using hx.le
    · simp only [PParabolic.HilbertVec.toVec_ofVec, sub_add_cancel]
  have hKr0 : K ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0 := by
    rintro x ⟨y, hy, rfl⟩
    change PParabolic.spatialLength (y.toVec+x0-x0) < r0
    rw [add_sub_cancel_right, PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVec_toVec]
    have hy' : ‖y‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
    exact hy'.trans_lt hrr
  obtain ⟨χ, hχ, hcχ, hsχ, _hχ01, hχnear⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r0) hKr0
  have hχone (x) (hx : x ∈ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) : χ x = 1 :=
    subset_of_mem_nhdsSet hχnear (hBK hx)
  obtain ⟨v, hv⟩ := ht χ hχ hcχ hsχ
  have hB := PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r
  have hDB := ho.inter hB
  have hvw : v.toFun =ᵐ[volume.restrict (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)] w := by
    filter_upwards [hv.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl)),
      ae_restrict_mem hDB.measurableSet] with x hx hxD
    rw [hx, hχone x hxD.2, one_mul]
  have hvg : PParabolic.FunctionSpaces.HasWeakGradientOn (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) w v.grad :=
    (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := (PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono inter_subset_left v.hasWeakGradient)) hvw
      (fun _ => EventuallyEq.rfl))
  have hgrad := PParabolic.FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp p hDB
    (fun i => (v.gradMemLp i).mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
    (fun i => hGm.eval_piLp i) hvg hwg
  exact ⟨v,hvw,hgrad⟩

private theorem local_elliptic_smooth_mask_estimate {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (x0 : PParabolic.Space n) (r0 F : ℝ) (hF : 0 ≤ F)
    (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (hw : PParabolic.Elliptic.Internal.Comparison.LocalEllipticSubsolution p D x0 r0 w G F)
    (ht : PParabolic.Elliptic.Internal.Comparison.HasLocalZeroTrace p D x0 r0 w)
    (r : ℝ) (hr : 0 < r) (hrr : r < r0)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) (hφpos : ∀ x, 0 ≤ φ x)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hη0 : η 0 = 0)
    (A : ℝ) (hηbound : ∀ t, |deriv η t| ≤ A)
    (hη01 : ∀ t, 0 ≤ η t ∧ η t ≤ 1) (hηmono : Monotone η) :
    (∫ x in D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r, η (w x)*inner ℝ (PParabolic.Equation.pFlux p (G x))
      (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)))) ≤
        F*∫ x in D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r, φ x := by
  obtain ⟨v,hvw,hvg⟩ := PParabolic.Elliptic.Internal.Comparison.exists_w10p_local_agreement p D ho x0 r0 w G hw.1 ht r hr hrr
  obtain ⟨z,hzv,hzg⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_comp_smooth p v hη hη0 hηbound
  obtain ⟨T,hTv,hTg⟩ := PParabolic.Elliptic.Internal.Comparison.exists_w10p_mul_smooth p z φ hφ hcφ
  have hval (x : PParabolic.Space n) : T.toFun x = φ x*η (v.toFun x) := by rw [hTv,hzv]
  have hgrad (x : PParabolic.Space n) (i : Fin n) : T.grad x i =
      φ x*(deriv η (v.toFun x)*v.grad x i)+η (v.toFun x)*fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    rw [hTg,hzg,hzv]
  have hφ0 (x : PParabolic.Space n) (hx : x ∉ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hsφ h))
  have hdφ0 (x : PParabolic.Space n) (hx : x ∉ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) (i : Fin n) :
      fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec i))
      (fun h => hx (hsφ ((tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)) h)))
  have hTzero (x : PParabolic.Space n) (hx : x ∉ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) : T.toFun x = 0 := by
    rw [hval,hφ0 x hx,zero_mul]
  have hTgradzero (x : PParabolic.Space n) (hx : x ∉ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) :
      PParabolic.HilbertVec.ofVec (T.grad x) = 0 := by
    apply PiLp.ext
    intro i
    simp only [hgrad, hφ0 x hx, hdφ0 x hx i, zero_mul, mul_zero, zero_add, PiLp.zero_apply]
  have hsrc := hw.2 T (Eventually.of_forall fun x => by
      rw [hval]; exact mul_nonneg (hφpos x) (hη01 _).1)
    (by rw [hTv]; exact hcφ.mul_right)
    (by rw [hTv]; exact tsupport_mul_subset_left.trans (fun x hx => (hsφ hx).trans hrr))
  have hrestrict (f : PParabolic.Space n → ℝ) (hf : ∀ x, x ∉ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r → f x = 0) :
      (∫ x in D, f x) = ∫ x in D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r, f x := by
    rw [inter_comm D (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r), ← Measure.restrict_restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r).measurableSet]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hf).symm
  rw [hrestrict _ (fun x hx => by rw [hTgradzero x hx,inner_zero_right]),
    hrestrict _ hTzero] at hsrc
  obtain ⟨hwm,hGm,_⟩ := hw.1 r hr hrr
  let S := D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r
  let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr
    (((PParabolic.Elliptic.Internal.Comparison.centeredBall_isBounded x0 r).subset inter_subset_right).measure_lt_top.ne)
  have htest : MemLp (fun x => PParabolic.HilbertVec.ofVec
      (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i))) p.q (volume.restrict S) := by
    apply MemLp.of_eval_piLp
    intro i
    exact (((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcφ.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i))).restrict S
  have hpair := PParabolic.Equation.Internal.integrable_pFlux_inner p hGm htest
  have hmasked : Integrable (fun x => η (w x)*inner ℝ (PParabolic.Equation.pFlux p (G x))
      (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)))) (volume.restrict S) :=
    hpair.bdd_mul (hη.continuous.comp_aestronglyMeasurable hwm.1)
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hη01 _).1]; exact (hη01 _).2)
  have hTmem : MemLp (fun x => PParabolic.HilbertVec.ofVec (T.grad x)) p.q (volume.restrict S) :=
    MemLp.of_eval_piLp (fun i => (T.gradMemLp i).mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
  have hpoint : ∀ᵐ x ∂volume.restrict S,
      η (w x)*inner ℝ (PParabolic.Equation.pFlux p (G x)) (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i))) ≤
        inner ℝ (PParabolic.Equation.pFlux p (G x)) (PParabolic.HilbertVec.ofVec (T.grad x)) := by
    filter_upwards [hvw, eventually_all.mpr hvg] with x hx hxg
    have hvec : PParabolic.HilbertVec.ofVec (T.grad x) =
        (φ x*deriv η (w x)) • G x + η (w x) •
          PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
      apply PiLp.ext
      intro i
      change T.grad x i = _
      rw [hgrad,hx,hxg i]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hvec,inner_add_right,inner_smul_right,inner_smul_right]
    have hself : 0 ≤ inner ℝ (PParabolic.Equation.pFlux p (G x)) (G x) := by
      simpa only [PParabolic.Equation.Internal.pFlux_zero,sub_zero] using PParabolic.Equation.Internal.pFlux_monotone p (G x) 0
    exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg (hφpos x) hηmono.deriv_nonneg) hself)
  have hle := integral_mono_ae hmasked (PParabolic.Equation.Internal.integrable_pFlux_inner p hGm hTmem) hpoint
  have hload : (∫ x in S, T.toFun x) ≤ ∫ x in S, φ x := by
    apply integral_mono_ae
      ((T.memLp.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).integrable (show 1 ≤ p.q from Fact.out))
      ((hφ.continuous.memLp_of_hasCompactSupport hcφ : MemLp φ p.q volume).restrict S |>.integrable (show 1 ≤ p.q from Fact.out))
    exact Eventually.of_forall fun x => by
      rw [hval]
      exact (mul_le_mul_of_nonneg_left (hη01 _).2 (hφpos x)).trans_eq (mul_one _)
  exact hle.trans (hsrc.trans (mul_le_mul_of_nonneg_left hload hF))
private theorem exists_finite_nonnegative_essSup {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (hμ : μ ≠ 0) (w : α → ℝ)
    (hpos : ∀ᵐ x ∂μ, 0 ≤ w x) (hbound : ∃ B : ℝ, ∀ᵐ x ∂μ, w x ≤ B) :
    ∃ M : ℝ, (M:EReal) = essSup (fun x => (w x:EReal)) μ ∧ 0 ≤ M ∧
      ∀ᵐ x ∂μ, w x ≤ M := by
  obtain ⟨B,hB⟩ := hbound
  let E := essSup (fun x => (w x:EReal)) μ
  have hupper : E ≤ (B:EReal) := essSup_le_of_ae_le _
    (hB.mono fun _ h => EReal.coe_le_coe_iff.mpr h)
  have hlower : (0:EReal) ≤ E := by
    have h := essSup_mono_ae (hpos.mono fun _ h => EReal.coe_le_coe_iff.mpr h)
    simpa only [essSup_const _ hμ, EReal.coe_zero] using h
  have htop : E ≠ ⊤ := ne_of_lt (hupper.trans_lt (EReal.coe_lt_top B))
  have hbot : E ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe 0).trans_le hlower)
  have hcoe : (E.toReal:EReal) = E := EReal.coe_toReal htop hbot
  refine ⟨E.toReal,hcoe,EReal.toReal_nonneg hlower,?_⟩
  have h : ∀ᵐ x ∂μ, (w x:EReal) ≤ E := ae_le_essSup
  filter_upwards [h] with x hx
  exact EReal.coe_le_coe_iff.mp (hx.trans_eq hcoe.symm)

theorem _root_.PParabolic.Elliptic.Internal.Comparison.exists_affine_L2_path_of_bounded {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (w : α → ℝ) (hm : AEStronglyMeasurable w μ)
    (hpos : ∀ᵐ x ∂μ, 0 ≤ w x) (hbound : ∃ B : ℝ, ∀ᵐ x ∂μ, w x ≤ B)
    (M F : ℝ) :
    ∃ v : ℝ → Lp ℝ 2 μ, Continuous v ∧
      ∀ t, (v t : α → ℝ) =ᵐ[μ] (fun x => M-w x+F*t) := by
  obtain ⟨B,hB⟩ := hbound
  have hw : MemLp w 2 μ := MemLp.of_bound hm (max B 0) (by
    filter_upwards [hpos,hB] with x hx hxB
    rw [Real.norm_eq_abs,abs_of_nonneg hx]
    exact hxB.trans (le_max_left _ _))
  have h1 : MemLp (fun _ : α => (1:ℝ)) 2 μ := memLp_const 1
  let W := hw.toLp w
  let C := h1.toLp (fun _ : α => (1:ℝ))
  let v : ℝ → Lp ℝ 2 μ := fun t => (M • C-W)+(F*t) • C
  refine ⟨v, continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const), ?_⟩
  intro t
  filter_upwards [Lp.coeFn_add (M • C-W) ((F*t) • C), Lp.coeFn_sub (M • C) W,
    Lp.coeFn_smul M C, Lp.coeFn_smul (F*t) C, hw.coeFn_toLp, h1.coeFn_toLp] with x hadd hsub hM hFt hW hC
  dsimp only [v]
  rw [hadd,Pi.add_apply,hsub,Pi.sub_apply,hM,hFt,Pi.smul_apply,Pi.smul_apply,hW,hC]
  simp only [smul_eq_mul,mul_one]
theorem _root_.PParabolic.Elliptic.Internal.Comparison.affine_stationary_energy {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (hw : MemLp w p.q (volume.restrict D)) (hG : MemLp G p.q (volume.restrict D))
    (hgrad : PParabolic.FunctionSpaces.HasWeakGradientOn D w (fun x i => G x i)) (M F T : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D 0 T (fun z => M-w z.1+F*z.2) (fun z => -G z.1) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) T)) := isFiniteMeasure_restrict.mpr (by simp)
  have ht : MemLp (fun t : ℝ => F*t) p.q (volume.restrict (Ioo (0:ℝ) T)) :=
    MemLp.of_bound (continuous_const.mul continuous_id).aestronglyMeasurable (|F| * T) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ht.1]
      exact mul_le_mul_of_nonneg_left ht.2.le (abs_nonneg F))
  refine ⟨((memLp_const M).sub (hw.comp_fst _)).add (ht.comp_snd _), hG.neg.comp_fst _, ?_⟩
  apply Eventually.of_forall
  intro t
  have hn : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => -w x) (fun x i => -(G x i)) := by
    simpa only [Pi.smul_apply,smul_eq_mul,neg_one_mul] using PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1) hgrad
  have hsum := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp ho p hw.neg (memLp_const (M+F*t))
    (fun i => by simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn,Pi.neg_apply,PiLp.neg_apply] using! hG.neg.eval_piLp i)
    (fun _ => MemLp.zero) hn (PParabolic.Equation.Internal.LocalEnergy.Weak.weakGradient_const D (M+F*t))
  have heq : (fun x => -w x+(M+F*t)) = (fun x => M-w x+F*t) := by funext x; ring
  change PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => M-w x+F*t) (fun x i => -(G x) i)
  simpa only [Pi.add_apply,Pi.neg_apply,Pi.zero_apply,add_zero,heq] using hsum
/-- Zero extension, its local Sobolev membership, and the actual distributional inequality. -/
theorem _root_.PParabolic.Elliptic.Internal.Comparison.local_elliptic_zero_extension {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (x0 : PParabolic.Space n) (hx : x0 ∈ frontier D) (r0 F : ℝ) (hr : 0 < r0) (hF : 0 ≤ F)
    (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (hw : PParabolic.Elliptic.Internal.Comparison.LocalEllipticSubsolution p D x0 r0 w G F)
    (ht : PParabolic.Elliptic.Internal.Comparison.HasLocalZeroTrace p D x0 r0 w)
    (hpos : ∀ᵐ x ∂volume.restrict (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0), 0 ≤ w x)
    (hbd : ∃ B : ℝ, ∀ᵐ x ∂volume.restrict (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0), w x ≤ B) :
    PParabolic.Elliptic.Internal.Comparison.HasBoundarySobolev p univ x0 r0 (D.indicator w) (D.indicator G) ∧
    ∀ φ : PParabolic.Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0 → (∀ x, 0 ≤ φ x) →
      (∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0, inner ℝ (PParabolic.Equation.pFlux p (D.indicator G x))
        (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)))) ≤
        F*∫ x in D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0, φ x := by
  obtain ⟨_,_,_,_⟩ := And.intro hn (And.intro hl (And.intro hx hbd))
  have hsob := PParabolic.Elliptic.Internal.Comparison.local_zero_trace_zero_extension_sobolev p D ho x0 r0 w G hw.1 ht
  refine ⟨hsob, ?_⟩
  intro φ hφ hcφ hsφ hφpos
  obtain ⟨r, hrrpos, hrr, hs⟩ := PParabolic.Elliptic.Internal.Comparison.exists_smaller_centeredBall_containing_compact
    x0 r0 hr (tsupport φ) hcφ.isCompact hsφ
  have hBR : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0 := by
    intro x hx
    exact hx.trans hrr
  have hpositive : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r), 0 ≤ D.indicator w x := by
    have hp := (ae_restrict_iff' (ho.inter (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r0)).measurableSet).mp hpos
    filter_upwards [hp.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r).measurableSet] with x hx hxB
    by_cases hxD : x ∈ D
    · simpa only [indicator_of_mem hxD] using hx ⟨hxD,hBR hxB⟩
    · simp only [indicator_of_notMem hxD, le_refl]
  let H := fun x => inner ℝ (PParabolic.Equation.pFlux p (D.indicator G x))
    (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)))
  have hcap : ∀ k : ℕ, (∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r,
      Real.smoothTransition (((k:ℝ)+1)*D.indicator w x)*H x) ≤
        F*∫ x in D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r, φ x := by
    intro k
    let c : ℝ := (k:ℝ)+1
    let η := fun t : ℝ => Real.smoothTransition (c*t)
    have hc : 0 ≤ c := by dsimp only [c]; positivity
    have hη : ContDiff ℝ ∞ η := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
    have hη0 : η 0 = 0 := by simp only [η, mul_zero, Real.smoothTransition.zero]
    obtain ⟨C,hC⟩ := Wiener.Comparison.smoothTransition_deriv_bounded
    have hderiv (t : ℝ) : deriv η t = deriv Real.smoothTransition (c*t)*c := by
      apply HasDerivAt.deriv
      exact ((show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).differentiable
        (by norm_num) (c*t)).hasDerivAt.comp t (by simpa only [mul_one, id_eq] using! (hasDerivAt_id t).const_mul c)
    have hbound (t : ℝ) : |deriv η t| ≤ C*|c| := by
      rw [hderiv,abs_mul]
      exact mul_le_mul_of_nonneg_right (hC _) (abs_nonneg _)
    have hmono : Monotone η := by
      intro a b hab
      exact Real.smoothTransition.monotone (mul_le_mul_of_nonneg_left hab hc)
    have hm := Wiener.Comparison.local_elliptic_smooth_mask_estimate p D ho x0 r0 F hF w G hw ht
      r hrrpos hrr φ hφ hcφ hs hφpos η hη hη0 (C*|c|) hbound
      (fun t => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩) hmono
    have heq : (fun x => η (D.indicator w x)*H x) =
        D.indicator (fun x => η (w x)*inner ℝ (PParabolic.Equation.pFlux p (G x))
          (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)))) := by
      funext x
      by_cases hxD : x ∈ D
      · simp only [H, indicator_of_mem hxD]
      · simp only [H, indicator_of_notMem hxD, hη0, zero_mul]
    change (∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r, η (D.indicator w x)*H x) ≤ _
    rw [heq, integral_indicator ho.measurableSet, Measure.restrict_restrict ho.measurableSet]
    exact hm
  have hlim := Wiener.Comparison.boundary_sobolev_smooth_masked_flux_tendsto p x0 r0 (D.indicator w)
    (D.indicator G) hsob r hrrpos hrr hpositive φ hφ hcφ
  have hle : (∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r, H x) ≤
      F*∫ x in D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r, φ x :=
    le_of_tendsto hlim (Eventually.of_forall hcap)
  have hH0 (x : PParabolic.Space n) (hx : x ∉ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) : H x = 0 := by
    have hz (i : Fin n) : fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec i))
        (fun h => hx (hs ((tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)) h)))
    have hzero : PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) = 0 := by
      apply PiLp.ext
      exact hz
    simp only [H, hzero, inner_zero_right]
  have hleft : (∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0, H x) = ∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r, H x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => hH0 x (fun h => hx (hBR h))),
      setIntegral_eq_integral_of_forall_compl_eq_zero hH0]
  have hright (S : Set (PParabolic.Space n)) (hS : MeasurableSet S) (hsS : tsupport φ ⊆ S) :
      (∫ x in D ∩ S, φ x) = ∫ x in D, φ x := by
    rw [inter_comm D S, ← Measure.restrict_restrict hS]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hsS h)))
  change (∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0, H x) ≤ F*∫ x in D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0, φ x
  rw [hleft, hright _ (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r0).measurableSet hsφ]
  rw [hright _ (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r).measurableSet hs] at hle
  exact hle

theorem _root_.PParabolic.Elliptic.Internal.Comparison.affine_stationary_energy_interval {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (hw : MemLp w p.q (volume.restrict D)) (hG : MemLp G p.q (volume.restrict D))
    (hgrad : PParabolic.FunctionSpaces.HasWeakGradientOn D w (fun x i => G x i)) (M F a T : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a T (fun z => M-w z.1+F*z.2) (fun z => -G z.1) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a T)) := isFiniteMeasure_restrict.mpr (by simp)
  have ht : MemLp (fun t : ℝ => F*t) p.q (volume.restrict (Ioo a T)) :=
    MemLp.of_bound (continuous_const.mul continuous_id).aestronglyMeasurable (|F| * (|a|+|T|)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg F)
      apply abs_le.mpr
      constructor
      · exact (by linarith only [abs_nonneg T] : -(|a|+|T|) ≤ -|a|).trans ((neg_abs_le a).trans ht.1.le)
      · exact ht.2.le.trans ((le_abs_self T).trans (by linarith only [abs_nonneg a])))
  refine ⟨((memLp_const M).sub (hw.comp_fst _)).add (ht.comp_snd _), hG.neg.comp_fst _, ?_⟩
  apply Eventually.of_forall
  intro t
  have hn : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => -w x) (fun x i => -(G x i)) := by
    simpa only [Pi.smul_apply,smul_eq_mul,neg_one_mul] using PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1) hgrad
  have hsum := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp ho p hw.neg (memLp_const (M+F*t))
    (fun i => by simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn,Pi.neg_apply,PiLp.neg_apply] using! hG.neg.eval_piLp i)
    (fun _ => MemLp.zero) hn (PParabolic.Equation.Internal.LocalEnergy.Weak.weakGradient_const D (M+F*t))
  have heq : (fun x => -w x+(M+F*t)) = (fun x => M-w x+F*t) := by funext x; ring
  change PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => M-w x+F*t) (fun x i => -(G x) i)
  simpa only [Pi.add_apply,Pi.neg_apply,Pi.zero_apply,add_zero,heq] using hsum
theorem _root_.PParabolic.Elliptic.Internal.Comparison.affine_stationary_local_carriers {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n))
    (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (hw : MemLp w p.q (volume.restrict D)) (hG : MemLp G p.q (volume.restrict D))
    (hgrad : PParabolic.FunctionSpaces.HasWeakGradientOn D w (fun x i => G x i)) (M F : ℝ) :
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (D ×ˢ Ioi 0) (fun z => M-w z.1+F*z.2) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (D ×ˢ Ioi 0)
        (fun z => M-w z.1+F*z.2) (fun z => -G z.1) := by
  have hVm : AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => M-w z.1+F*z.2)
      (volume.restrict (D ×ˢ Ioi 0)) := by
    rw [Measure.volume_eq_prod,← Measure.prod_restrict]
    exact (aestronglyMeasurable_const.sub hw.1.comp_fst).add
      (show AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => F*z.2)
        ((volume.restrict D).prod (volume.restrict (Ioi (0:ℝ)))) from
        (show AEStronglyMeasurable (fun t : ℝ => F*t) (volume.restrict (Ioi (0:ℝ))) from
          (continuous_const.mul continuous_id).aestronglyMeasurable).comp_snd)
  have hGm : AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => -G z.1)
      (volume.restrict (D ×ˢ Ioi 0)) := by
    rw [Measure.volume_eq_prod,← Measure.prod_restrict]
    exact hG.1.neg.comp_fst
  have hlocal (U : Set (PParabolic.Space n)) (hU : IsOpen U) (a b : ℝ) (hab : a < b)
      (hc : IsCompact (closure (PParabolic.spaceTimeCylinder U a b)))
      (hsub : closure (PParabolic.spaceTimeCylinder U a b) ⊆ D ×ˢ Ioi 0) :
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p U a b (fun z => M-w z.1+F*z.2) (fun z => -G z.1) := by
    have hUD : U ⊆ D := by
      intro x hx
      exact (hsub (subset_closure (show (x,(a+b)/2) ∈ PParabolic.spaceTimeCylinder U a b from
        ⟨hx,by linarith,by linarith⟩))).1
    exact PParabolic.Elliptic.Internal.Comparison.affine_stationary_energy_interval p U hU (PParabolic.Equation.Internal.Comparison.spatial_bounded_of_compact_cylinder hab hc)
      w G (hw.mono_measure (Measure.restrict_mono hUD le_rfl))
      (hG.mono_measure (Measure.restrict_mono hUD le_rfl))
      (PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono hUD hgrad) M F a b
  refine ⟨⟨hVm,?_⟩,hGm,hlocal⟩
  intro U hU a b hab hc hsub
  obtain ⟨z,hz,hzu⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := (hlocal U hU a b hab hc hsub)) hU
    (PParabolic.Equation.Internal.Comparison.spatial_bounded_of_compact_cylinder hab hc))
  exact ⟨z,hz,hzu.mono (fun _ h => h.1)⟩
theorem _root_.PParabolic.Elliptic.Internal.Comparison.integrable_full_time_of_slab {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (a b : ℝ) (f : α × ℝ → ℝ)
    (hf : Integrable f (μ.prod (volume.restrict (Ioo a b))))
    (hz : ∀ z, z.2 ∉ Ioo a b → f z = 0) : Integrable f (μ.prod volume) := by
  have hm : (μ.prod volume).restrict (univ ×ˢ Ioo a b) = μ.prod (volume.restrict (Ioo a b)) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  have hi : Integrable ((univ ×ˢ Ioo a b).indicator f) (μ.prod volume) :=
    (integrable_indicator_iff ((MeasurableSet.univ : MeasurableSet (univ : Set α)).prod measurableSet_Ioo)).2 (by change Integrable f ((μ.prod volume).restrict (univ ×ˢ Ioo a b)); rwa [hm])
  convert hi using 1
  funext z
  by_cases ht : z.2 ∈ Ioo a b
  · rw [indicator_of_mem (show z ∈ univ ×ˢ Ioo a b from ⟨mem_univ _,ht⟩)]
  · rw [indicator_of_notMem (show z ∉ univ ×ˢ Ioo a b from fun h => ht h.2),hz z ht]

theorem _root_.PParabolic.Elliptic.Internal.Comparison.affine_stationary_time_pairing {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (hw : MemLp w p.q (volume.restrict D)) (hG : MemLp G p.q (volume.restrict D))
    (hgrad : PParabolic.FunctionSpaces.HasWeakGradientOn D w (fun x i => G x i)) (M F a b : ℝ)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ D ×ˢ Ioo a b) :
    (∫ z, -(M-w z.1+F*z.2)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z
      ∂(volume.restrict D).prod volume) =
      F*∫ z, φ z ∂(volume.restrict D).prod volume := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  let : ENNReal.HolderConjugate p.q (ENNReal.ofReal p.conjugate) :=
    (Real.HolderConjugate.conjExponent p.one_lt).ennrealOfReal
  have he := PParabolic.Elliptic.Internal.Comparison.affine_stationary_energy_interval p D ho hb w G hw hG hgrad M F a b
  have htd := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative hφ hc (ENNReal.ofReal p.conjugate)
    (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)
  have hit : Integrable (fun z => -(M-w z.1+F*z.2)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z)
      ((volume.restrict D).prod volume) := by
    apply PParabolic.Elliptic.Internal.Comparison.integrable_full_time_of_slab (volume.restrict D) a b _ (he.value_memLp.neg.integrable_mul htd)
    intro z hz
    have hd := fderiv_of_notMem_tsupport ℝ (fun h => hz (hs h).2)
    change -(M-w z.1+F*z.2)*fderiv ℝ φ z (0,1) = 0
    rw [hd,zero_apply,mul_zero]
  have hip : Integrable φ ((volume.restrict D).prod volume) :=
    hφ.continuous.integrable_of_hasCompactSupport hc
  rw [integral_prod _ hit,integral_prod _ hip,← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    let q := fun t : ℝ => φ (x,t)
    have hq : ContDiff ℝ ∞ q := hφ.comp (contDiff_const.prodMk contDiff_id)
    have hcq : HasCompactSupport q := PParabolic.Equation.Internal.LocalEnergy.Weak.hasCompactSupport_time_section hc x
    let f := fun t : ℝ => M-w x+F*t
    have hf : Continuous f := continuous_const.add (continuous_const.mul continuous_id)
    have hqd : (fun t => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (x,t)) = deriv q := by
      funext t
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_eq_deriv_section hφ x t
    have hi := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := f) (u' := fun _ => F) (v := q)
      (v' := fun t => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (x,t))
      (fun t _ => by simpa only [f,Pi.add_apply,id_eq,zero_add,mul_one] using!
        (hasDerivAt_const t (M-w x)).add ((hasDerivAt_id t).const_mul F))
      (fun t _ => PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.hasDerivAt_timeSection (hφ.of_le (by norm_num)) x t)
      (by rw [hqd]; exact (hf.mul (hq.continuous_deriv (by norm_num))).integrable_of_hasCompactSupport hcq.deriv.mul_left)
      ((continuous_const.mul hq.continuous).integrable_of_hasCompactSupport hcq.mul_left)
      ((hf.mul hq.continuous).integrable_of_hasCompactSupport hcq.mul_left)
    dsimp only
    calc
      _ = -(∫ t, f t*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (x,t)) := by
        rw [← integral_neg]
        apply integral_congr_ae
        exact Eventually.of_forall fun t => neg_mul _ _
      _ = _ := by rw [hi,neg_neg,integral_const_mul]

theorem _root_.PParabolic.Elliptic.Internal.Comparison.stationary_flux_pairing_integrable {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hb : Bornology.IsBounded D) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (hG : MemLp G p.q (volume.restrict D)) (a b : ℝ)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ D ×ˢ Ioo a b) :
    Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z.1)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z))
      ((volume.restrict D).prod volume) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hm := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient hφ hc p.q
    ((volume.restrict D).prod (volume.restrict (Ioo a b)))
  apply PParabolic.Elliptic.Internal.Comparison.integrable_full_time_of_slab (volume.restrict D) a b _
    (PParabolic.Equation.Internal.integrable_pFlux_inner p (hG.comp_fst _) hm)
  intro z hz
  have hd := fderiv_of_notMem_tsupport ℝ (fun h => hz (hs h).2)
  have hg : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z = 0 := by
    apply PiLp.ext
    intro i
    simp only [PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient,hd,zero_apply,PiLp.zero_apply]
  rw [hg,inner_zero_right]

theorem _root_.PParabolic.Elliptic.Internal.Comparison.stationary_joint_flux_bound {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hb : Bornology.IsBounded D) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (hG : MemLp G p.q (volume.restrict D)) (F a b : ℝ)
    (hell : ∀ ψ : PParabolic.Space n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
      (∀ x, 0 ≤ ψ x) → (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (G x))
        (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i)))) ≤ F*∫ x in D, ψ x)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ D ×ˢ Ioo a b) (hpos : ∀ z, 0 ≤ φ z) :
    (∫ z, inner ℝ (PParabolic.Equation.pFlux p (G z.1)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z)
      ∂(volume.restrict D).prod volume) ≤ F*∫ z, φ z ∂(volume.restrict D).prod volume := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hflux := PParabolic.Elliptic.Internal.Comparison.stationary_flux_pairing_integrable p D hb G hG a b φ hφ hc hs
  have hφi : Integrable φ ((volume.restrict D).prod volume) := hφ.continuous.integrable_of_hasCompactSupport hc
  have hpoint (t : ℝ) : (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (G x))
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (x,t))) ≤ F*∫ x in D, φ (x,t) := by
    have hsec : ContDiff ℝ ∞ (fun x => φ (x,t)) := hφ.comp (contDiff_id.prodMk contDiff_const)
    have hcsec : HasCompactSupport (fun x => φ (x,t)) := by
      apply HasCompactSupport.intro (hc.image continuous_fst)
      intro x hx
      exact image_eq_zero_of_notMem_tsupport (fun h => hx ⟨(x,t),h,rfl⟩)
    have hssec : tsupport (fun x => φ (x,t)) ⊆ D := by
      intro x hx
      exact (hs (tsupport_comp_subset_preimage (f := fun y : PParabolic.Space n => (y,t)) φ
        (continuous_id.prodMk continuous_const) hx)).1
    have hsg (x : PParabolic.Space n) : PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ (fun y => φ (y,t)) x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (x,t) := by
      have hd : fderiv ℝ (fun y : PParabolic.Space n => φ (y,t)) x =
          (fderiv ℝ φ (x,t)).comp ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod (0 : PParabolic.Space n →L[ℝ] ℝ)) :=
        ((hφ.differentiable (by norm_num) (x,t)).hasFDerivAt.comp x
          ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))).fderiv
      apply PiLp.ext
      intro i
      change fderiv ℝ (fun y => φ (y,t)) x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
      rw [hd]
      rfl
    have h := hell (fun x => φ (x,t)) hsec hcsec hssec (fun x => hpos (x,t))
    simpa only [hsg] using h
  have hle := integral_mono_ae hflux.integral_prod_right (hφi.integral_prod_right.const_mul F)
    (Eventually.of_forall hpoint)
  rw [← integral_prod_symm _ hflux,integral_const_mul,← integral_prod_symm _ hφi] at hle
  exact hle
theorem _root_.PParabolic.Elliptic.Internal.Comparison.affine_stationary_weak_supersolution {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (hw : MemLp w p.q (volume.restrict D)) (hG : MemLp G p.q (volume.restrict D))
    (hgrad : PParabolic.FunctionSpaces.HasWeakGradientOn D w (fun x i => G x i)) (M F : ℝ)
    (hell : ∀ ψ : PParabolic.Space n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
      (∀ x, 0 ≤ ψ x) → (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (G x))
        (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i)))) ≤ F*∫ x in D, ψ x) :
    PParabolic.IsWeakSupersolution p (D ×ˢ Ioi 0) (fun z => M-w z.1+F*z.2) := by
  obtain ⟨hprofile,hcoherent⟩ := PParabolic.Elliptic.Internal.Comparison.affine_stationary_local_carriers p D w G hw hG hgrad M F
  refine ⟨hprofile,(fun z => -G z.1),hcoherent,?_⟩
  intro φ hpos
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨B,hB⟩ := (φ.property.2.1.image continuous_snd).bddAbove
  let T := max B 0+1
  have hs : tsupport φ.val ⊆ D ×ˢ Ioo 0 T := by
    intro z hz
    refine ⟨(φ.property.2.2 hz).1,(φ.property.2.2 hz).2,?_⟩
    exact (hB (mem_image_of_mem Prod.snd hz)).trans_lt (by dsimp only [T]; linarith only [le_max_left B 0])
  have hflux := PParabolic.Elliptic.Internal.Comparison.stationary_flux_pairing_integrable p D hb G hG 0 T φ.val φ.property.1 φ.property.2.1 hs
  have hfluxbound := PParabolic.Elliptic.Internal.Comparison.stationary_joint_flux_bound p D hb G hG F 0 T hell
    φ.val φ.property.1 φ.property.2.1 hs hpos
  have htime := PParabolic.Elliptic.Internal.Comparison.affine_stationary_time_pairing p D ho hb w G hw hG hgrad M F 0 T
    φ.val φ.property.1 φ.property.2.1 hs
  let : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) T)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 T) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo (0:ℝ) T))))
  let : ENNReal.HolderConjugate p.q (ENNReal.ofReal p.conjugate) :=
    (Real.HolderConjugate.conjExponent p.one_lt).ennrealOfReal
  have he := PParabolic.Elliptic.Internal.Comparison.affine_stationary_energy_interval p D ho hb w G hw hG hgrad M F 0 T
  have htd := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1
    (ENNReal.ofReal p.conjugate) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 T)
  have htimei : Integrable (fun z => -(M-w z.1+F*z.2)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)
      ((volume.restrict D).prod volume) := by
    apply PParabolic.Elliptic.Internal.Comparison.integrable_full_time_of_slab (volume.restrict D) 0 T _ (he.value_memLp.neg.integrable_mul htd)
    intro z hz
    have hd := fderiv_of_notMem_tsupport ℝ (fun h => hz (hs h).2)
    change -(M-w z.1+F*z.2)*fderiv ℝ φ.val z (0,1) = 0
    rw [hd,zero_apply,mul_zero]
  have hodd (v : PParabolic.HilbertVec n) : PParabolic.Equation.pFlux p (-v) = -PParabolic.Equation.pFlux p v := by simp only [PParabolic.Equation.pFlux,norm_neg,smul_neg]
  have heq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => M-w z.1+F*z.2) (fun z => -G z.1) φ.val =
      (fun z => -(M-w z.1+F*z.2)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z -
        inner ℝ (PParabolic.Equation.pFlux p (G z.1)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) := by
    funext z
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hodd,inner_neg_left,sub_eq_add_neg]
  rw [Measure.volume_eq_prod,← Measure.prod_restrict]
  have hm : (((volume.restrict D).prod volume).restrict (univ ×ˢ Ioi (0:ℝ))) =
      (volume.restrict D).prod (volume.restrict (Ioi (0:ℝ))) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  have hz : ∀ z : PParabolic.Space n × ℝ, z ∉ univ ×ˢ Ioi (0:ℝ) →
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => M-w z.1+F*z.2) (fun z => -G z.1) φ.val z = 0 := by
    intro z hz
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
    intro h
    exact hz ⟨mem_univ _,(φ.property.2.2 h).2⟩
  rw [← hm,setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  rw [heq,integral_sub htimei hflux,htime]
  exact sub_nonneg.mpr hfluxbound
theorem _root_.PParabolic.Elliptic.Internal.Comparison.exists_sobolevClass_value {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (u : PParabolic.FunctionSpaces.W1pFunction D p.q) :
    ∃ z : PParabolic.Sobolev p ho, (z.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] u.toFun := by
  have hg : MemLp (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q (volume.restrict D) :=
    MemLp.of_eval_piLp u.gradMemLp
  let z : PParabolic.FunctionSpaces.SobolevLpPair p D := WithLp.toLp p.q (u.memLp.toLp u.toFun,hg.toLp _)
  have hz : PParabolic.FunctionSpaces.Internal.IsSobolevPair p D z := (PParabolic.FunctionSpaces.Internal.isSobolevPair_iff_exists_w1p p z).2
    ⟨u,u.memLp.coeFn_toLp,hg.coeFn_toLp⟩
  exact ⟨⟨z,hz⟩,u.memLp.coeFn_toLp⟩

theorem _root_.PParabolic.Elliptic.Internal.Comparison.exists_w10p_positivePart_below_nonnegative {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (a : PParabolic.FunctionSpaces.W10pFunction D p.q) (u : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hpos : ∀ᵐ x ∂volume.restrict D, 0 ≤ u.toFun x) :
    ∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q,
      v.toFun =ᵐ[volume.restrict D] (fun x => max (a.toFun x-u.toFun x) 0) := by
  obtain ⟨A,hA⟩ := PParabolic.Elliptic.Internal.Comparison.exists_sobolevClass_value p ho a.toW1pFunction
  obtain ⟨U,hU⟩ := PParabolic.Elliptic.Internal.Comparison.exists_sobolevClass_value p ho u
  have ha : A ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p ho :=
    PParabolic.Existence.Internal.Replacement.Order.isZeroTracePair_of_w10p_value A a hA
  have hUp : ∀ᵐ x ∂volume.restrict D, 0 ≤ U.val.fst x := by
    filter_upwards [hU,hpos] with x hx hp
    rw [hx]
    exact hp
  have hz := PParabolic.Existence.Internal.Replacement.Order.positivePart_sub_mem_zeroTrace U A hUp ha
  change PParabolic.FunctionSpaces.Internal.IsZeroTracePair p D (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (A-U)).val at hz
  obtain ⟨v,hv,_⟩ := hz
  refine ⟨v,?_⟩
  filter_upwards [hv,PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (A-U),
    Lp.coeFn_sub A.val.fst U.val.fst,hA,hU] with x hx hpos hsub hax hux
  rw [← hx,hpos]
  change max ((A.val.fst-U.val.fst) x) 0 = _
  rw [hsub,Pi.sub_apply,hax,hux]

private theorem affine_positivePart_hasLocalZeroTrace {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ ∞ g)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (htrace : ∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q, b.toFun =ᵐ[volume.restrict D] (fun x => g x+v.toFun x))
    (x0 : PParabolic.Space n) (r0 c : ℝ) (hglt : ∀ x ∈ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0, g x ≤ c) :
    PParabolic.Elliptic.Internal.Comparison.HasLocalZeroTrace p D x0 r0 (fun x => max (b.toFun x-c) 0) := by
  obtain ⟨v,hv⟩ := htrace
  intro χ hχ hcχ hsχ
  obtain ⟨η,hη,hcη,hsη,hη01,hηone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hcχ.isCompact
    (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r0) hsχ
  obtain ⟨a,hav,_⟩ := PParabolic.Elliptic.Internal.Comparison.exists_w10p_mul_smooth p v η hη hcη
  let q := fun x => η x*(c-g x)
  have hq : ContDiff ℝ ∞ q := hη.mul (contDiff_const.sub hg)
  have hcq : HasCompactSupport q := hcη.mul_right
  let u : PParabolic.FunctionSpaces.W1pFunction D p.q := {
    toFun := q
    grad := fun x i => fderiv ℝ q x (PParabolic.FunctionSpaces.Internal.basisVec i)
    memLp := (hq.continuous.memLp_of_hasCompactSupport hcq).restrict D
    gradMemLp := fun i => (((hq.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcq.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i))).restrict D
    hasWeakGradient := PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono (subset_univ D)
      (fun _ => PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.of_contDiff_univ (hq.of_le (by norm_num))) }
  have hu : ∀ᵐ x ∂volume.restrict D, 0 ≤ u.toFun x := Eventually.of_forall fun x => by
    by_cases hx : x ∈ tsupport η
    · exact mul_nonneg (hη01 x).1 (sub_nonneg.mpr (hglt x (hsη hx)))
    · change 0 ≤ η x*(c-g x)
      rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
  obtain ⟨y,hy⟩ := PParabolic.Elliptic.Internal.Comparison.exists_w10p_positivePart_below_nonnegative p ho a u hu
  obtain ⟨z,hz,_⟩ := PParabolic.Elliptic.Internal.Comparison.exists_w10p_mul_smooth p y χ hχ hcχ
  refine ⟨z,?_⟩
  filter_upwards [hy,hv] with x hxy hxb
  rw [hz]
  change χ x*y.toFun x = _
  rw [hxy,hav]
  change χ x*max (η x*v.toFun x-η x*(c-g x)) 0 = χ x*max (b.toFun x-c) 0
  have hval : η x*v.toFun x-η x*(c-g x) = η x*(b.toFun x-c) := by rw [hxb]; ring
  have hmax : max (η x*(b.toFun x-c)) 0 = η x*max (b.toFun x-c) 0 := by
    simpa only [mul_zero] using (mul_max_of_nonneg (b.toFun x-c) (0:ℝ) (hη01 x).1).symm
  rw [hval,hmax]
  by_cases hxχ : x ∈ tsupport χ
  · rw [subset_of_mem_nhdsSet hηone hxχ,one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hxχ,zero_mul,zero_mul]
theorem _root_.PParabolic.Elliptic.Internal.Comparison.exists_centeredBall_oscillation_radius {n : ℕ} (g : PParabolic.Space n → ℝ)
    (hg : Continuous g) (x0 : PParabolic.Space n) (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r, |g x-g x0| < ε := by
  obtain ⟨r,hr,hgr⟩ := Metric.continuousAt_iff.mp hg.continuousAt ε hε
  refine ⟨r,hr,?_⟩
  intro x hx
  have hnorm : ‖x-x0‖ ≤ PParabolic.spatialLength (x-x0) := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    exact PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec (x-x0)) i
  have hm : dist x x0 < r := by rw [dist_eq_norm]; exact hnorm.trans_lt hx
  simpa only [Real.dist_eq] using hgr hm
private theorem full_positivePart_hasBoundarySobolev {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q) (c : ℝ) (x0 : PParabolic.Space n) (r0 : ℝ) :
    PParabolic.Elliptic.Internal.Comparison.HasBoundarySobolev p D x0 r0 (fun x => max (b.toFun x-c) 0)
      (fun x => if c < b.toFun x then PParabolic.HilbertVec.ofVec (b.grad x) else 0) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hw : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => b.toFun x-c) b.grad := by
    have h := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp ho p b.memLp (memLp_const (-c))
      b.gradMemLp (fun _ => MemLp.zero) b.hasWeakGradient (PParabolic.Equation.Internal.LocalEnergy.Weak.weakGradient_const D (-c))
    simpa only [Pi.add_apply,Pi.zero_apply,add_zero,sub_eq_add_neg] using h
  let u : PParabolic.FunctionSpaces.W1pFunction D p.q := {
    toFun := fun x => b.toFun x-c
    grad := b.grad
    memLp := b.memLp.sub (memLp_const c)
    gradMemLp := b.gradMemLp
    hasWeakGradient := hw }
  let v := PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartW1p p ho u
  have hgv : MemLp (fun x => PParabolic.HilbertVec.ofVec (v.grad x)) p.q (volume.restrict D) :=
    MemLp.of_eval_piLp v.gradMemLp
  have heq (x : PParabolic.Space n) : PParabolic.HilbertVec.ofVec (v.grad x) =
      (if c < b.toFun x then PParabolic.HilbertVec.ofVec (b.grad x) else 0) := by
    apply PiLp.ext
    intro i
    change (if 0 < b.toFun x-c then b.grad x i else 0) = _
    simp only [sub_pos]
    split_ifs <;> rfl
  have hgactual : MemLp (fun x => if c < b.toFun x then PParabolic.HilbertVec.ofVec (b.grad x) else 0)
      p.q (volume.restrict D) := by simpa only [heq] using hgv
  have hwa : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => max (b.toFun x-c) 0)
      (fun x i => (if c < b.toFun x then PParabolic.HilbertVec.ofVec (b.grad x) else 0) i) := by
    apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := v.hasWeakGradient) EventuallyEq.rfl)
    intro i
    exact Eventually.of_forall fun x => congrArg (fun z : PParabolic.HilbertVec n => z i) (heq x)
  intro r _hr _hrr
  exact ⟨v.memLp.mono_measure (Measure.restrict_mono inter_subset_left le_rfl),
    hgactual.mono_measure (Measure.restrict_mono inter_subset_left le_rfl),
    PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono inter_subset_left hwa⟩
/-- Assuming the elliptic subsolution `hw`, zero-trace condition `ht`, sign and
upper-bound conditions `hpos` and `hbd`, and exterior-density bound `hdens`, the
zero extension yields a parabolic supersolution and energy bounds. -/
theorem _root_.PParabolic.Elliptic.Internal.Comparison.elliptic_zero_extension_supersolution {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (x0 : PParabolic.Space n) (hx : x0 ∈ frontier D) (r0 F ν : ℝ)
    (hr0 : 0 < r0) (hF : 0 ≤ F) (hν : 0 < ν)
    (hdens : ∀ s, 0 < s → s ≤ r0 →
      ENNReal.ofReal ν * volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s) ≤ volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s \ D))
    (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (hw : PParabolic.Elliptic.Internal.Comparison.LocalEllipticSubsolution p D x0 r0 w G F)
    (ht : PParabolic.Elliptic.Internal.Comparison.HasLocalZeroTrace p D x0 r0 w)
    (hpos : ∀ᵐ x ∂volume.restrict (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0), 0 ≤ w x)
    (hbd : ∃ B : ℝ, ∀ᵐ x ∂volume.restrict (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0), w x ≤ B)
    (r : ℝ) (hr : 0 < r) (hrr : r < r0) :
    ∃ M : ℝ, (M : EReal) = essSup (fun x => ((D.indicator w x : ℝ) : EReal))
      (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)) ∧ 0 ≤ M ∧
    (M = 0 ∨
      (0 < M ∧ let V := fun z : PParabolic.Space n × ℝ => M-D.indicator w z.1+F*z.2
       PParabolic.IsWeakSupersolution p (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioi 0) V ∧
       (∀ᵐ z ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioi 0), 0 ≤ V z) ∧
       (∀ T, 0 < T → PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) 0 T V
         (fun z => -D.indicator G z.1)) ∧
       (∀ T, 0 < T → ∃ B : ℝ, ∀ᵐ z ∂volume.restrict
         (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioo 0 T), V z ≤ B) ∧
       (∃ v : ℝ → Lp ℝ 2 (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)), Continuous v ∧
         ∀ t, (v t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)]
           (fun x => V (x,t))) ∧
       (∀ x ∈ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (r/12) \ D, V (x,0) = M) ∧
       ENNReal.ofReal ν * volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (r/12)) ≤
         volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (r/12) \ D))) := by
  obtain ⟨_,_⟩ := And.intro hν hr0
  have hzext := PParabolic.Elliptic.Internal.Comparison.local_elliptic_zero_extension hn p D ho hl x0 hx r0 F hr0 hF w G hw ht hpos hbd
  have hsob := hzext.1
  have hwm := (hsob r hr hrr).1
  simp only [univ_inter] at hwm
  obtain ⟨B,hB⟩ := hbd
  have hp0 := (ae_restrict_iff' (ho.inter (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r0)).measurableSet).mp hpos
  have hB0 := (ae_restrict_iff' (ho.inter (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r0)).measurableSet).mp hB
  have hbounds : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r),
      0 ≤ D.indicator w x ∧ D.indicator w x ≤ max B 0 := by
    filter_upwards [hp0.filter_mono (ae_mono Measure.restrict_le_self),
      hB0.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r).measurableSet] with x hxP hxB hxR
    by_cases hxD : x ∈ D
    · simp only [indicator_of_mem hxD]
      exact ⟨hxP ⟨hxD,hxR.trans hrr⟩,(hxB ⟨hxD,hxR.trans hrr⟩).trans (le_max_left _ _)⟩
    · simp only [indicator_of_notMem hxD,le_refl,true_and]
      exact le_max_right _ _
  have hball : (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r).Nonempty := by
    refine ⟨x0,?_⟩
    simpa only [PParabolic.Elliptic.Internal.Comparison.centeredBall,mem_ofPred_eq,sub_self,PParabolic.spatialLength,Pi.zero_apply,
      zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,Real.sqrt_zero] using hr
  have hμ : volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) ≠ 0 := by
    intro he
    exact (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r).measure_pos volume hball |>.ne' (Measure.restrict_eq_zero.mp he)
  have hpositive := hbounds.mono (fun _ h => h.1)
  have hbounded : ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r), D.indicator w x ≤ C :=
    ⟨max B 0,hbounds.mono (fun _ h => h.2)⟩
  obtain ⟨M,hM,hMpos,hMbound⟩ := Wiener.Comparison.exists_finite_nonnegative_essSup
    (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)) hμ (D.indicator w) hpositive hbounded
  refine ⟨M,hM,hMpos,?_⟩
  by_cases hMz : M = 0
  · exact Or.inl hMz
  · refine Or.inr ⟨lt_of_le_of_ne hMpos (Ne.symm hMz),?_⟩
    let V := fun z : PParabolic.Space n × ℝ => M-D.indicator w z.1+F*z.2
    let : IsFiniteMeasure (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)) :=
      isFiniteMeasure_restrict.mpr (PParabolic.Elliptic.Internal.Comparison.centeredBall_isBounded x0 r).measure_lt_top.ne
    have hpath := PParabolic.Elliptic.Internal.Comparison.exists_affine_L2_path_of_bounded (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r))
      (D.indicator w) hwm.1 hpositive hbounded M F
    have hVpositive : ∀ᵐ z ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioi 0), 0 ≤ V z := by
      rw [Measure.volume_eq_prod,← Measure.prod_restrict]
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hMbound,
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with z hx ht
      exact add_nonneg (sub_nonneg.mpr hx) (mul_nonneg hF ht.le)
    have hVbounded : ∀ T, 0 < T → ∃ C : ℝ,
        ∀ᵐ z ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioo 0 T), V z ≤ C := by
      intro T _hT
      refine ⟨M+F*T,?_⟩
      rw [Measure.volume_eq_prod,← Measure.prod_restrict]
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hpositive,
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)] with z hx ht
      have hFt := mul_le_mul_of_nonneg_left ht.2.le hF
      change M-D.indicator w z.1+F*z.2 ≤ M+F*T
      linarith only [hx,hFt]
    have hGm := (hsob r hr hrr).2.1
    have hwgrad := (hsob r hr hrr).2.2
    simp only [univ_inter] at hGm hwgrad
    have henergy : ∀ T, 0 < T → PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) 0 T V
        (fun z => -D.indicator G z.1) := by
      intro T _hT
      exact PParabolic.Elliptic.Internal.Comparison.affine_stationary_energy p (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r)
        (PParabolic.Elliptic.Internal.Comparison.centeredBall_isBounded x0 r) (D.indicator w) (D.indicator G) hwm hGm hwgrad M F T
    have hweak : PParabolic.IsWeakSupersolution p (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioi 0) V := by
      refine PParabolic.Elliptic.Internal.Comparison.affine_stationary_weak_supersolution p (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r)
        (PParabolic.Elliptic.Internal.Comparison.centeredBall_isBounded x0 r) (D.indicator w) (D.indicator G) hwm hGm hwgrad M F ?_
      intro ψ hψ hcψ hsψ hψpos
      have hBR : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0 := fun _ hx => hx.trans hrr
      have hs0 : tsupport ψ ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0 := hsψ.trans hBR
      have hsrc := hzext.2 ψ hψ hcψ hs0 hψpos
      let H := fun x => inner ℝ (PParabolic.Equation.pFlux p (D.indicator G x))
        (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i)))
      have hH0 (x : PParabolic.Space n) (hx : x ∉ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) : H x = 0 := by
        have hz (i : Fin n) : fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ ψ y (PParabolic.FunctionSpaces.Internal.basisVec i))
            (fun h => hx (hsψ ((tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)) h)))
        have hzero : PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i)) = 0 := by
          apply PiLp.ext
          exact hz
        simp only [H,hzero,inner_zero_right]
      have hleft : (∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0, H x) = ∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r, H x := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx => hH0 x (fun h => hx (hBR h))),
          setIntegral_eq_integral_of_forall_compl_eq_zero hH0]
      have hright (S : Set (PParabolic.Space n)) (hS : MeasurableSet S) (hsS : tsupport ψ ⊆ S) :
          (∫ x in D ∩ S, ψ x) = ∫ x in D, ψ x := by
        rw [inter_comm D S,← Measure.restrict_restrict hS]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hsS h)))
      change (∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0, H x) ≤ F*∫ x in D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0, ψ x at hsrc
      rw [hleft,hright _ (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r0).measurableSet hs0] at hsrc
      have hψi : Integrable ψ volume := hψ.continuous.integrable_of_hasCompactSupport hcψ
      have hmono : (∫ x in D, ψ x) ≤ ∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r, ψ x := by
        rw [← hright _ (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r).measurableSet hsψ]
        exact setIntegral_mono_set hψi.restrict (Eventually.of_forall hψpos)
          (Eventually.of_forall fun _ hx => hx.2)
      exact hsrc.trans (mul_le_mul_of_nonneg_left hmono hF)
    refine ⟨hweak,hVpositive,henergy,hVbounded,hpath,?_,?_⟩
    · intro x hxB
      simp only [indicator_of_notMem hxB.2,mul_zero,add_zero,sub_zero]
    · exact hdens (r/12) (div_pos hr (by norm_num)) (by linarith only [hr,hrr])

@[expose] def _root_.PParabolic.Elliptic.Internal.Comparison.HasAffineTrace {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (g : PParabolic.Space n → ℝ) (b : PParabolic.FunctionSpaces.W1pFunction D p.q) : Prop :=
  ∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q, b.toFun =ᵐ[volume.restrict D]
    (fun x => g x+v.toW1pFunction.toFun x)

@[expose] def _root_.PParabolic.Elliptic.Internal.Comparison.PoissonEquation {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (_ho : IsOpen D) (_hb : Bornology.IsBounded D) (_hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q) : Prop :=
  ∀ φ : PParabolic.FunctionSpaces.W10pFunction D p.q,
    (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x)))
      (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x))) = ∫ x in D, φ.toW1pFunction.toFun x

@[expose] def _root_.PParabolic.Elliptic.Internal.Comparison.poissonFunctional {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (_ho : IsOpen D) (_hb : Bornology.IsBounded D) (_hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q) : ℝ :=
  (1/p.val)*(∫ x in D, PParabolic.spatialLength (b.grad x)^p.val) - ∫ x in D, b.toFun x

/-- Compact interior multiplication produces the actual admissible nonlinear test. -/
theorem _root_.PParabolic.Elliptic.Internal.Comparison.exists_w10p_compact_smooth_comp {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q) (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η)
    (A : ℝ) (hA : ∀ t, |deriv η t| ≤ A)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ D) :
    ∃ T : PParabolic.FunctionSpaces.W10pFunction D p.q,
      T.toFun = (fun x => φ x*η (b.toFun x)) ∧
      T.grad = (fun x i => φ x*(deriv η (b.toFun x)*b.grad x i) +
        η (b.toFun x)*fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let u : PParabolic.FunctionSpaces.W1pFunction D p.q := {
    toFun := fun x => η (b.toFun x)
    grad := fun x i => deriv η (b.toFun x)*b.grad x i
    memLp := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp b.memLp hη hA
    gradMemLp := fun i => by
      simpa only [smul_eq_mul] using
        PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound b.memLp.1 (b.gradMemLp i) hη hA
    hasWeakGradient := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.local_weakGradient_comp p ho hb b hη hA }
  let v := PParabolic.FunctionSpaces.Internal.BoundaryTrace.compactSmooth_mul p ho u φ hφ hc
  obtain ⟨T,hT⟩ := PParabolic.FunctionSpaces.Internal.CompactSobolev.exists_w10p_of_compact_ae_support p ho hc.isCompact hs v
    (Eventually.of_forall fun x hx => by
      change φ x*η (b.toFun x) = 0
      rw [image_eq_zero_of_notMem_tsupport hx,zero_mul])
  exact ⟨T, congrArg PParabolic.FunctionSpaces.W1pFunction.toFun hT, congrArg PParabolic.FunctionSpaces.W1pFunction.grad hT⟩

/-- The nonnegative truncation-gradient term is discarded before taking a limit. -/
private theorem elliptic_smooth_mask_estimate {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q) (f0 L : ℝ) (hL : 0 ≤ L) (hf0 : f0 ≤ L)
    (heq : ∀ T : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x)))
        (PParabolic.HilbertVec.ofVec (T.grad x))) = f0*∫ x in D, T.toFun x)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (A : ℝ) (hA : ∀ t, |deriv η t| ≤ A)
    (hη01 : ∀ t, 0 ≤ η t ∧ η t ≤ 1) (hηmono : Monotone η)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ D) (hφpos : ∀ x, 0 ≤ φ x) :
    (∫ x in D, η (b.toFun x)*inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x)))
      (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)) ≤ L*∫ x in D, φ x := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨T,hTv,hTg⟩ := PParabolic.Elliptic.Internal.Comparison.exists_w10p_compact_smooth_comp p ho hb b η hη A hA φ hφ hc hs
  have hG : MemLp (fun x => PParabolic.HilbertVec.ofVec (b.grad x)) p.q (volume.restrict D) :=
    MemLp.of_eval_piLp b.gradMemLp
  have htest := PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (D := D) hφ hc
  have hpair := PParabolic.Equation.Internal.integrable_pFlux_inner p hG htest
  have hmasked : Integrable (fun x => η (b.toFun x)*inner ℝ
      (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x))) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x))
      (volume.restrict D) := hpair.bdd_mul (hη.continuous.comp_aestronglyMeasurable b.memLp.1)
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hη01 _).1]
      exact (hη01 _).2)
  have hTmem : MemLp (fun x => PParabolic.HilbertVec.ofVec (T.grad x)) p.q (volume.restrict D) :=
    MemLp.of_eval_piLp T.gradMemLp
  have hpoint (x : PParabolic.Space n) :
      η (b.toFun x)*inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x))) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) ≤
        inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x))) (PParabolic.HilbertVec.ofVec (T.grad x)) := by
    have hvec : PParabolic.HilbertVec.ofVec (T.grad x) =
        (φ x*deriv η (b.toFun x)) • PParabolic.HilbertVec.ofVec (b.grad x) +
          η (b.toFun x) • PParabolic.FunctionSpaces.smoothSpatialGradient φ x := by
      apply PiLp.ext
      intro i
      change T.grad x i = _
      rw [hTg]
      simp only [PParabolic.FunctionSpaces.smoothSpatialGradient,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      ring
    rw [hvec,inner_add_right,inner_smul_right,inner_smul_right]
    have hself : 0 ≤ inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x)))
        (PParabolic.HilbertVec.ofVec (b.grad x)) := by
      simpa only [PParabolic.Equation.Internal.pFlux_zero,sub_zero] using PParabolic.Equation.Internal.pFlux_monotone p (PParabolic.HilbertVec.ofVec (b.grad x)) 0
    exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg (hφpos x) hηmono.deriv_nonneg) hself)
  have hle := integral_mono_ae hmasked (PParabolic.Equation.Internal.integrable_pFlux_inner p hG hTmem)
    (Eventually.of_forall hpoint)
  rw [heq T] at hle
  have hTi : Integrable T.toFun (volume.restrict D) := T.memLp.integrable (show 1 ≤ p.q from Fact.out)
  have hφi := ((hφ.continuous.memLp_of_hasCompactSupport hc : MemLp φ p.q volume).restrict D).integrable
    (show 1 ≤ p.q from Fact.out)
  have hTpos : 0 ≤ ∫ x in D, T.toFun x := integral_nonneg (fun x => by
    rw [hTv]; exact mul_nonneg (hφpos x) (hη01 _).1)
  have hload : (∫ x in D, T.toFun x) ≤ ∫ x in D, φ x :=
    integral_mono_ae hTi hφi (Eventually.of_forall fun x => by
      rw [hTv]
      exact (mul_le_mul_of_nonneg_left (hη01 _).2 (hφpos x)).trans_eq (mul_one _))
  exact hle.trans ((mul_le_mul_of_nonneg_right hf0 hTpos).trans
    (mul_le_mul_of_nonneg_left hload hL))

/-- Actual signed Poisson data give the strict positive-part flux estimate on interior tests. -/
private theorem elliptic_positivePart_smooth_estimate {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q) (f0 L : ℝ) (hL : 0 ≤ L) (hf0 : f0 ≤ L)
    (heq : ∀ T : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x)))
        (PParabolic.HilbertVec.ofVec (T.grad x))) = f0*∫ x in D, T.toFun x)
    (c : ℝ) (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ D) (hφpos : ∀ x, 0 ≤ φ x) :
    (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (if c < b.toFun x then PParabolic.HilbertVec.ofVec (b.grad x) else 0))
      (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)) ≤ L*∫ x in D, φ x := by
  let η : ℕ → ℝ → ℝ := fun k t => Real.smoothTransition (((k:ℝ)+1)*(t-c))
  have hη (k : ℕ) : ContDiff ℝ ∞ (η k) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  obtain ⟨A,hA⟩ := smoothTransition_deriv_bounded
  have hd (k : ℕ) (t : ℝ) : deriv (η k) t =
      deriv Real.smoothTransition (((k:ℝ)+1)*(t-c))*((k:ℝ)+1) := by
    simpa only [Function.comp_def,id_eq,mul_one] using (((show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).differentiable (by norm_num) _).hasDerivAt.comp t
      (((hasDerivAt_id t).sub_const c).const_mul ((k:ℝ)+1))).deriv
  have hη01 (k : ℕ) (t : ℝ) : 0 ≤ η k t ∧ η k t ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have hest (k : ℕ) : (∫ x in D, η k (b.toFun x)*inner ℝ
      (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x))) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)) ≤
        L*∫ x in D, φ x := by
    apply elliptic_smooth_mask_estimate p ho hb b f0 L hL hf0 heq (η k) ((hη k).of_le (by norm_num))
      (A*abs ((k:ℝ)+1)) (fun t => by rw [hd,abs_mul]; exact mul_le_mul_of_nonneg_right (hA _) (abs_nonneg _))
      (hη01 k) _ φ hφ hc hs hφpos
    intro a d had
    exact Real.smoothTransition.monotone (mul_le_mul_of_nonneg_left (sub_le_sub_right had c) (by positivity))
  have hG : MemLp (fun x => PParabolic.HilbertVec.ofVec (b.grad x)) p.q (volume.restrict D) :=
    MemLp.of_eval_piLp b.gradMemLp
  have hpair := PParabolic.Equation.Internal.integrable_pFlux_inner p hG (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (D := D) hφ hc)
  have hlim (t : ℝ) : Tendsto (fun k => η k t) atTop (𝓝 (if c < t then (1:ℝ) else 0)) := by
    by_cases ht : c < t
    · rw [if_pos ht]
      obtain ⟨N,hN⟩ := exists_nat_ge (1/(t-c))
      have hNw : 1 ≤ (N:ℝ)*(t-c) := (div_le_iff₀ (sub_pos.mpr ht)).mp hN
      have hev : ∀ᶠ k : ℕ in atTop, 1 ≤ ((k:ℝ)+1)*(t-c) := by
        filter_upwards [eventually_ge_atTop N] with k hk
        have hNk : (N:ℝ) ≤ (k:ℝ)+1 := (Nat.cast_le.mpr hk).trans (le_add_of_nonneg_right zero_le_one)
        exact hNw.trans (mul_le_mul_of_nonneg_right hNk (sub_nonneg.mpr ht.le))
      exact tendsto_const_nhds.congr' (hev.mono fun k hk => (Real.smoothTransition.one_of_one_le hk).symm)
    · rw [if_neg ht]
      have hzero (k : ℕ) : η k t = 0 :=
        Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (le_of_not_gt ht)))
      simpa only [hzero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  have ht := tendsto_integral_of_dominated_convergence
    (fun x => ‖inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x))) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)‖)
    (fun k => ((hη k).continuous.comp_aestronglyMeasurable b.memLp.1).mul hpair.1)
    hpair.norm
    (fun k => Eventually.of_forall fun x => by
      simp only [Pi.mul_apply,norm_mul,Real.norm_eq_abs,abs_of_nonneg (hη01 k _).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hη01 k _).2)
    (Eventually.of_forall fun x => (hlim (b.toFun x)).mul_const
      (inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x))) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)))
  have hle := le_of_tendsto ht (Eventually.of_forall hest)
  have he : (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (if c < b.toFun x then PParabolic.HilbertVec.ofVec (b.grad x) else 0))
      (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)) =
      ∫ x in D, (if c < b.toFun x then (1:ℝ) else 0)*inner ℝ
        (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x))) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      dsimp only
      split_ifs <;> simp only [PParabolic.Equation.Internal.pFlux_zero,inner_zero_left,zero_mul,one_mul]
  rw [he]
  exact hle

/-- Strong test convergence passes the genuine Hölder pairing to the limit. -/
private theorem tendsto_integral_bilin_of_eLpNorm {α E Q : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {μ : Measure α} (p : PParabolic.Exponent) (B : E →L[ℝ] Q →L[ℝ] ℝ)
    (f : α → E) (hf : MemLp f (ENNReal.ofReal p.conjugate) μ) (g : α → Q) (hg : MemLp g p.q μ)
    (gs : ℕ → α → Q) (hgs : ∀ k, MemLp (gs k) p.q μ)
    (ht : Tendsto (fun k => eLpNorm (fun x => gs k x-g x) p.q μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, B (f x) (gs k x) ∂μ) atTop (𝓝 (∫ x, B (f x) (g x) ∂μ)) := by
  let : ENNReal.HolderConjugate (ENNReal.ofReal p.conjugate) p.q :=
    (Real.HolderConjugate.conjExponent p.one_lt).ennrealOfReal.symm
  let : Fact (1 ≤ ENNReal.ofReal p.conjugate) :=
    ⟨ENNReal.one_le_ofReal.mpr (Real.HolderConjugate.conjExponent p.one_lt).symm.lt.le⟩
  let P := B.lpPairing μ (ENNReal.ofReal p.conjugate) p.q
  have hclass := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' gs hgs g hg).2 ht
  have hlim := ((P (hf.toLp f)).continuous.tendsto (hg.toLp g)).comp hclass
  have he (v : α → Q) (hv : MemLp v p.q μ) :
      P (hf.toLp f) (hv.toLp v) = ∫ x, B (f x) (v x) ∂μ := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hv.coeFn_toLp] with x hx hy
    rw [hx,hy]
  simpa only [Function.comp_def,he] using hlim

/-- Density retains the entire nonnegative W10p test class, including unbounded tests. -/
private theorem elliptic_positivePart_test_estimate {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q) (f0 L : ℝ) (hL : 0 ≤ L) (hf0 : f0 ≤ L)
    (heq : ∀ T : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x)))
        (PParabolic.HilbertVec.ofVec (T.grad x))) = f0*∫ x in D, T.toFun x)
    (c : ℝ) (φ : PParabolic.FunctionSpaces.W10pFunction D p.q) (hφpos : ∀ᵐ x ∂volume.restrict D, 0 ≤ φ.toFun x) :
    (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (if c < b.toFun x then PParabolic.HilbertVec.ofVec (b.grad x) else 0))
      (PParabolic.HilbertVec.ofVec (φ.grad x))) ≤ L*∫ x in D, φ.toFun x := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨ψ,hψ,hv,hg⟩ := PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_nonneg_supportedSmooth_physical_approximation p ho φ hφpos
  have hG : MemLp (fun x => PParabolic.HilbertVec.ofVec (b.grad x)) p.q (volume.restrict D) :=
    MemLp.of_eval_piLp b.gradMemLp
  let G := fun x => if c < b.toFun x then PParabolic.HilbertVec.ofVec (b.grad x) else 0
  have hGm : MemLp G p.q (volume.restrict D) := by
    apply MemLp.of_le hG
    · exact hG.1.indicator₀
        (b.memLp.1.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi)
    · filter_upwards with x
      dsimp only [G]
      split_ifs
      · exact le_rfl
      · simpa only [norm_zero] using norm_nonneg (PParabolic.HilbertVec.ofVec (b.grad x))
  have hgm : MemLp (fun x => PParabolic.HilbertVec.ofVec (φ.grad x)) p.q (volume.restrict D) :=
    MemLp.of_eval_piLp φ.gradMemLp
  have htest (k : ℕ) : MemLp (PParabolic.FunctionSpaces.smoothSpatialGradient (ψ k)) p.q (volume.restrict D) :=
    PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (hψ k).1 (hψ k).2.1
  have hflux := tendsto_integral_bilin_of_eLpNorm p (innerSL ℝ)
    (fun x => PParabolic.Equation.pFlux p (G x)) (PParabolic.Equation.Internal.memLp_pFlux p hGm)
    (fun x => PParabolic.HilbertVec.ofVec (φ.grad x)) hgm
    (fun k => PParabolic.FunctionSpaces.smoothSpatialGradient (ψ k)) htest hg
  have htestval (k : ℕ) : MemLp (ψ k) p.q (volume.restrict D) :=
    ((hψ k).1.continuous.memLp_of_hasCompactSupport (hψ k).2.1).restrict D
  have hval := tendsto_integral_bilin_of_eLpNorm p (ContinuousLinearMap.mul ℝ ℝ)
    (fun _ : PParabolic.Space n => (1:ℝ)) (memLp_const 1) φ.toFun φ.memLp ψ htestval hv
  simp only [ContinuousLinearMap.mul_apply',one_mul] at hval
  have hsrc (k : ℕ) := elliptic_positivePart_smooth_estimate p ho hb b f0 L hL hf0 heq c
    (ψ k) (hψ k).1 (hψ k).2.1 (hψ k).2.2.1 (hψ k).2.2.2
  exact le_of_tendsto_of_tendsto hflux (hval.const_mul L) (Eventually.of_forall hsrc)

/-- Vanishing of the monotonicity pairing forces equality throughout p>1. -/
theorem _root_.PParabolic.Elliptic.Internal.Comparison.eq_of_pFlux_pairing_zero {n : ℕ} (p : PParabolic.Exponent) (x y : PParabolic.HilbertVec n)
    (hz : inner ℝ (PParabolic.Equation.pFlux p x-PParabolic.Equation.pFlux p y) (x-y) = 0) : x = y := by
  by_contra hne
  let g : ℝ → ℝ := fun t => ‖y+t • (x-y)‖^p.val
  have hconv : ConvexOn ℝ univ g := by
    have h := (PParabolic.Equation.Internal.convexOn_norm_p_rpow (n := n) p).comp_affineMap (AffineMap.lineMap y x)
    simpa only [preimage_univ,Function.comp_def,AffineMap.lineMap_apply_module',add_comm,g] using h
  have hd (t : ℝ) : HasDerivAt g
      (p.val*inner ℝ (PParabolic.Equation.pFlux p (y+t • (x-y))) (x-y)) t :=
    PParabolic.Equation.Internal.hasDerivAt_norm_p_rpow_line p y (x-y) t
  have hl := hconv.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ (1/2)) (by norm_num) (hd 0)
  have hr := hconv.slope_le_of_hasDerivAt (mem_univ (1/2)) (mem_univ 1) (by norm_num) (hd 1)
  have hm : y+(1/2:ℝ) • (x-y) = (1/2:ℝ) • (x+y) := by module
  have hyx : y+(x-y) = x := by abel
  simp only [slope_def_field,g,zero_smul,add_zero,one_smul,hyx,hm,sub_zero] at hl hr
  norm_num only [show (1:ℝ)/2-0 = 1/2 by norm_num,show (1:ℝ)-1/2 = 1/2 by norm_num,div_div,div_one,mul_one] at hl hr
  have he : inner ℝ (PParabolic.Equation.pFlux p x) (x-y) = inner ℝ (PParabolic.Equation.pFlux p y) (x-y) := by
    rw [inner_sub_left] at hz
    exact sub_eq_zero.mp hz
  have hpos := PParabolic.Analysis.Internal.euclidean_midpoint_defect_pos_of_ne p hne
  rw [PParabolic.Analysis.Internal.euclidean_midpoint_defect_eq] at hpos
  have hnum := (div_pos_iff_of_pos_right p.pos).mp hpos
  rw [he] at hr
  linarith only [hl,hr,hnum]

/-- Genuine zero-trace Poincare kills the value when one gradient coordinate vanishes. -/
theorem _root_.PParabolic.Elliptic.Internal.Comparison.w10p_value_zero_of_gradient_coord_zero {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hb : Bornology.IsBounded D) (v : PParabolic.FunctionSpaces.W10pFunction D p.q)
    (i : Fin n) (hg : (fun x => v.grad x i) =ᵐ[volume.restrict D] 0) :
    v.toFun =ᵐ[volume.restrict D] 0 := by
  obtain ⟨C,_,hC⟩ := PParabolic.FunctionSpaces.W10pFunction.Internal.exists_zeroTrace_poincare_coord_constant hb p i
  have hg0 : eLpNorm (fun x => v.grad x i) p.q (volume.restrict D) = 0 := by
    rw [eLpNorm_congr_ae hg,eLpNorm_zero]
  have hnorm : ‖v.memLp.toLp v.toFun‖ = 0 := by
    rw [Lp.norm_toLp]
    have hh := hC v
    rw [hg0,ENNReal.toReal_zero,mul_zero] at hh
    exact le_antisymm hh ENNReal.toReal_nonneg
  have hz := norm_eq_zero.mp hnorm
  have hcoe := v.memLp.coeFn_toLp
  rw [hz] at hcoe
  exact hcoe.symm.trans (Lp.coeFn_zero ℝ p.q (volume.restrict D))

/-- The source positive-part test proves stationary comparison for every p>1. -/
theorem _root_.PParabolic.Elliptic.Internal.Comparison.elliptic_comparison_of_positivePart_zeroTrace {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b1 b2 : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (heq : ∀ T : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b1.grad x))) (PParabolic.HilbertVec.ofVec (T.grad x))) =
      (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b2.grad x))) (PParabolic.HilbertVec.ofVec (T.grad x))))
    (v : PParabolic.FunctionSpaces.W10pFunction D p.q)
    (hv : v.toFun =ᵐ[volume.restrict D] (fun x => max (b1.toFun x-b2.toFun x) 0)) :
    ∀ᵐ x ∂volume.restrict D, b1.toFun x ≤ b2.toFun x := by
  let bn : PParabolic.FunctionSpaces.W1pFunction D p.q := {
    toFun := fun x => -b2.toFun x
    grad := fun x i => -b2.grad x i
    memLp := b2.memLp.neg
    gradMemLp := fun i => (b2.gradMemLp i).neg
    hasWeakGradient := by
      simpa only [Pi.smul_apply,smul_eq_mul,neg_one_mul] using PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1) b2.hasWeakGradient }
  let d : PParabolic.FunctionSpaces.W1pFunction D p.q := {
    toFun := fun x => b1.toFun x-b2.toFun x
    grad := fun x i => b1.grad x i-b2.grad x i
    memLp := b1.memLp.sub b2.memLp
    gradMemLp := fun i => (b1.gradMemLp i).sub (b2.gradMemLp i)
    hasWeakGradient := by
      have h := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp ho p b1.memLp bn.memLp b1.gradMemLp bn.gradMemLp
        b1.hasWeakGradient bn.hasWeakGradient
      simpa only [Pi.add_apply,sub_eq_add_neg] using h }
  let dp := PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartW1p p ho d
  have hvweak : PParabolic.FunctionSpaces.HasWeakGradientOn D dp.toFun v.grad :=
    (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := v.hasWeakGradient) hv (fun _ => EventuallyEq.rfl))
  have hvg := PParabolic.FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp p ho v.gradMemLp dp.gradMemLp hvweak dp.hasWeakGradient
  have hGv : (fun x => PParabolic.HilbertVec.ofVec (v.grad x)) =ᵐ[volume.restrict D]
      (fun x => if b2.toFun x < b1.toFun x then
        PParabolic.HilbertVec.ofVec (b1.grad x)-PParabolic.HilbertVec.ofVec (b2.grad x) else 0) := by
    filter_upwards [eventually_all.mpr hvg] with x hx
    apply PiLp.ext
    intro i
    change v.grad x i = _
    rw [hx i]
    change (if 0 < b1.toFun x-b2.toFun x then b1.grad x i-b2.grad x i else 0) = _
    simp only [sub_pos]
    split_ifs <;> rfl
  have hG1 : MemLp (fun x => PParabolic.HilbertVec.ofVec (b1.grad x)) p.q (volume.restrict D) :=
    MemLp.of_eval_piLp b1.gradMemLp
  have hG2 : MemLp (fun x => PParabolic.HilbertVec.ofVec (b2.grad x)) p.q (volume.restrict D) :=
    MemLp.of_eval_piLp b2.gradMemLp
  have hGtest : MemLp (fun x => PParabolic.HilbertVec.ofVec (v.grad x)) p.q (volume.restrict D) :=
    MemLp.of_eval_piLp v.gradMemLp
  let f := fun x => inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b1.grad x))-
    PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b2.grad x))) (PParabolic.HilbertVec.ofVec (v.grad x))
  have hfi : Integrable f (volume.restrict D) := by
    simpa only [f,inner_sub_left,Pi.sub_apply] using!
      (PParabolic.Equation.Internal.integrable_pFlux_inner p hG1 hGtest).sub (PParabolic.Equation.Internal.integrable_pFlux_inner p hG2 hGtest)
  have hzero : (∫ x in D, f x) = 0 := by
    dsimp only [f]
    simp_rw [inner_sub_left]
    rw [integral_sub (PParabolic.Equation.Internal.integrable_pFlux_inner p hG1 hGtest) (PParabolic.Equation.Internal.integrable_pFlux_inner p hG2 hGtest),heq v,sub_self]
  have hpos : ∀ᵐ x ∂volume.restrict D, 0 ≤ f x := by
    filter_upwards [hGv] with x hx
    dsimp only [f]
    rw [hx]
    split_ifs
    · exact PParabolic.Equation.Internal.pFlux_monotone p _ _
    · simp only [inner_zero_right,le_refl]
  have hfzero := (integral_eq_zero_iff_of_nonneg_ae hpos hfi).mp hzero
  have hgradzero : (fun x => PParabolic.HilbertVec.ofVec (v.grad x)) =ᵐ[volume.restrict D] 0 := by
    filter_upwards [hfzero,hGv] with x hfx hx
    by_cases hlt : b2.toFun x < b1.toFun x
    · dsimp only [f] at hfx
      rw [hx,if_pos hlt] at hfx
      have hg := PParabolic.Elliptic.Internal.Comparison.eq_of_pFlux_pairing_zero p _ _ hfx
      rw [hx,if_pos hlt,hg,sub_self]
      rfl
    · rw [hx,if_neg hlt]
      rfl
  let i : Fin n := ⟨0,by omega⟩
  have hvzero := PParabolic.Elliptic.Internal.Comparison.w10p_value_zero_of_gradient_coord_zero p hb v i
    (hgradzero.mono fun x hx => congrArg (fun z : PParabolic.HilbertVec n => z i) hx)
  filter_upwards [hv,hvzero] with x hx hz
  have hh := le_max_left (b1.toFun x-b2.toFun x) 0
  rw [← hx,hz] at hh
  exact sub_nonpos.mp hh

/-- Identical affine boundary data construct the comparison test rather than assume it. -/
private theorem exists_affine_difference_positivePart_zeroTrace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (g : PParabolic.Space n → ℝ)
    (b1 b2 : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (h1 : ∃ a : PParabolic.FunctionSpaces.W10pFunction D p.q, b1.toFun =ᵐ[volume.restrict D] (fun x => g x+a.toFun x))
    (h2 : ∃ a : PParabolic.FunctionSpaces.W10pFunction D p.q, b2.toFun =ᵐ[volume.restrict D] (fun x => g x+a.toFun x)) :
    ∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q,
      v.toFun =ᵐ[volume.restrict D] (fun x => max (b1.toFun x-b2.toFun x) 0) := by
  obtain ⟨a1,ha1⟩ := h1
  obtain ⟨a2,ha2⟩ := h2
  obtain ⟨d,hd,_⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_sub ho p a1 a2
  obtain ⟨v,hv,_⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_positivePart p d (c := 0) le_rfl
  refine ⟨v,?_⟩
  filter_upwards [ha1,ha2] with x hx hy
  rw [hv,hd]
  change max (a1.toFun x-a2.toFun x-0) 0 = max (b1.toFun x-b2.toFun x) 0
  rw [hx,hy,sub_zero]
  congr 1
  ring

/-- The all-p stationary uniqueness conclusion follows from actual affine traces. -/
private theorem elliptic_unique_of_same_affine_trace {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D) (g : PParabolic.Space n → ℝ)
    (b1 b2 : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (heq : ∀ T : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b1.grad x))) (PParabolic.HilbertVec.ofVec (T.grad x))) =
      (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b2.grad x))) (PParabolic.HilbertVec.ofVec (T.grad x))))
    (h1 : ∃ a : PParabolic.FunctionSpaces.W10pFunction D p.q, b1.toFun =ᵐ[volume.restrict D] (fun x => g x+a.toFun x))
    (h2 : ∃ a : PParabolic.FunctionSpaces.W10pFunction D p.q, b2.toFun =ᵐ[volume.restrict D] (fun x => g x+a.toFun x)) :
    b1.toFun =ᵐ[volume.restrict D] b2.toFun := by
  obtain ⟨v,hv⟩ := exists_affine_difference_positivePart_zeroTrace p ho g b1 b2 h1 h2
  obtain ⟨w,hw⟩ := exists_affine_difference_positivePart_zeroTrace p ho g b2 b1 h2 h1
  have hle := PParabolic.Elliptic.Internal.Comparison.elliptic_comparison_of_positivePart_zeroTrace hn p ho hb b1 b2 heq v hv
  have hge := PParabolic.Elliptic.Internal.Comparison.elliptic_comparison_of_positivePart_zeroTrace hn p ho hb b2 b1 (fun T => (heq T).symm) w hw
  filter_upwards [hle,hge] with x hx hy
  exact le_antisymm hx hy

/-- The convex power has its actual p-flux supporting plane, for every p>1. -/
private theorem pEnergy_supporting_plane {n : ℕ} (p : PParabolic.Exponent) (x y : PParabolic.HilbertVec n) :
    ‖x‖^p.val/p.val+inner ℝ (PParabolic.Equation.pFlux p x) (y-x) ≤ ‖y‖^p.val/p.val := by
  let f : ℝ → ℝ := fun t => ‖x+t • (y-x)‖^p.val
  have hconv : ConvexOn ℝ univ f := by
    have h := (PParabolic.Equation.Internal.convexOn_norm_p_rpow (n := n) p).comp_affineMap (AffineMap.lineMap x y)
    simpa only [preimage_univ,Function.comp_def,AffineMap.lineMap_apply_module',add_comm,f] using h
  have hd := PParabolic.Equation.Internal.hasDerivAt_norm_p_rpow_line p x (y-x) 0
  have ht := hconv.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one hd
  have hxy : x+(y-x) = y := by abel
  simp only [slope_def_field,f,zero_smul,add_zero,one_smul,hxy,sub_zero,div_one] at ht
  have hbound : inner ℝ (PParabolic.Equation.pFlux p x) (y-x) ≤ (‖y‖^p.val-‖x‖^p.val)/p.val :=
    (le_div_iff₀ p.pos).mpr (by simpa only [mul_comm] using ht)
  rw [sub_div] at hbound
  linarith only [hbound]

/-- The original affine Poisson equation already implies global minimality of J. -/
private theorem poisson_minimizes_of_equation {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (g : PParabolic.Space n → ℝ)
    (b v : PParabolic.FunctionSpaces.W1pFunction D p.q) (hbtrace : PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b)
    (hvtrace : PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g v) (heq : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D ho hb hl b) :
    PParabolic.Elliptic.Internal.Comparison.poissonFunctional p D ho hb hl b ≤ PParabolic.Elliptic.Internal.Comparison.poissonFunctional p D ho hb hl v := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨a,ha⟩ := hbtrace
  obtain ⟨c,hc⟩ := hvtrace
  obtain ⟨T,hTv,_⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_sub ho p c a
  have hval : T.toFun =ᵐ[volume.restrict D] (fun x => v.toFun x-b.toFun x) := by
    filter_upwards [ha,hc] with x hx hy
    rw [hTv]
    change c.toFun x-a.toFun x = _
    rw [hx,hy]
    ring
  have hraw := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp ho p b.memLp T.memLp b.gradMemLp T.gradMemLp
    b.hasWeakGradient T.hasWeakGradient
  have hw : PParabolic.FunctionSpaces.HasWeakGradientOn D v.toFun (fun x i => b.grad x i+T.grad x i) := by
    apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hraw) _ (fun _ => EventuallyEq.rfl))
    filter_upwards [hval] with x hx
    rw [hx]
    ring
  have hgm (i : Fin n) : MemLp (fun x => b.grad x i+T.grad x i) p.q (volume.restrict D) :=
    (b.gradMemLp i).add (T.gradMemLp i)
  have hg := PParabolic.FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp p ho hgm v.gradMemLp hw v.hasWeakGradient
  have hgrad : (fun x => PParabolic.HilbertVec.ofVec (T.grad x)) =ᵐ[volume.restrict D]
      (fun x => PParabolic.HilbertVec.ofVec (v.grad x)-PParabolic.HilbertVec.ofVec (b.grad x)) := by
    filter_upwards [eventually_all.mpr hg] with x hx
    apply PiLp.ext
    intro i
    change T.grad x i = v.grad x i-b.grad x i
    linarith only [hx i]
  have hGb : MemLp (fun x => PParabolic.HilbertVec.ofVec (b.grad x)) p.q (volume.restrict D) :=
    MemLp.of_eval_piLp b.gradMemLp
  have hGv : MemLp (fun x => PParabolic.HilbertVec.ofVec (v.grad x)) p.q (volume.restrict D) :=
    MemLp.of_eval_piLp v.gradMemLp
  have hGT : MemLp (fun x => PParabolic.HilbertVec.ofVec (T.grad x)) p.q (volume.restrict D) :=
    MemLp.of_eval_piLp T.gradMemLp
  have hEi := PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p hGb
  have hVi := PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p hGv
  have hpair := PParabolic.Equation.Internal.integrable_pFlux_inner p hGb hGT
  have hpoint : ∀ᵐ x ∂volume.restrict D,
      ‖PParabolic.HilbertVec.ofVec (b.grad x)‖^p.val/p.val+
        inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x))) (PParabolic.HilbertVec.ofVec (T.grad x)) ≤
      ‖PParabolic.HilbertVec.ofVec (v.grad x)‖^p.val/p.val := by
    filter_upwards [hgrad] with x hx
    rw [hx]
    exact pEnergy_supporting_plane p _ _
  have hle := integral_mono_ae ((hEi.div_const p.val).add hpair) (hVi.div_const p.val) hpoint
  simp only [Pi.add_apply] at hle
  rw [integral_add (hEi.div_const p.val) hpair,heq T] at hle
  have hload : (∫ x in D, T.toFun x) = (∫ x in D, v.toFun x)-(∫ x in D, b.toFun x) := by
    rw [integral_congr_ae hval]
    exact integral_sub (v.memLp.integrable (show 1 ≤ p.q from Fact.out))
      (b.memLp.integrable (show 1 ≤ p.q from Fact.out))
  rw [hload,integral_div,integral_div] at hle
  change (1/p.val)*(∫ x in D, PParabolic.spatialLength (b.grad x)^p.val)-(∫ x in D, b.toFun x) ≤
    (1/p.val)*(∫ x in D, PParabolic.spatialLength (v.grad x)^p.val)-(∫ x in D, v.toFun x)
  simp only [PParabolic.Analysis.spatialLength_eq_norm,one_div,mul_comm p.val⁻¹ _,← div_eq_mul_inv]
  exact (by linarith only [hle])


/-- Young's inequality controls the actual unpenalized affine power functional. -/
theorem _root_.PParabolic.Elliptic.Internal.Comparison.affine_power_functional_lower_bound {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (G : X →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q (volume.restrict D))
    (a : Lp (PParabolic.HilbertVec n) p.q (volume.restrict D)) (L : X →L[ℝ] ℝ) :
    ∃ K : ℝ, ∀ v : X,
      ‖a+G v‖^p.val/(2*p.val)-K ≤ ‖a+G v‖^p.val/p.val-L v := by
  let ε : ℝ := 1/(2*p.val)
  let K : ℝ := ((p.val*ε)^(-p.conjugate/p.val)/p.conjugate)*‖L‖^p.conjugate
  refine ⟨K+‖L‖*‖a‖,?_⟩
  intro v
  have hy := PParabolic.Analysis.Internal.young_epsilon_reciprocal_power p.val p.conjugate ε ‖a+G v‖ ‖L‖
    (Real.HolderConjugate.conjExponent p.one_lt) (one_div_pos.mpr (mul_pos (by norm_num) p.pos))
    (norm_nonneg _) (norm_nonneg _)
  have hv : ‖v‖ ≤ ‖a+G v‖+‖a‖ := by
    have he : G v = (a+G v)-a := by abel
    calc
      ‖v‖ = ‖G v‖ := (G.norm_map v).symm
      _ = ‖(a+G v)-a‖ := congrArg norm he
      _ ≤ ‖a+G v‖+‖a‖ := norm_sub_le _ _
  have hL : L v ≤ ‖L‖*(‖a+G v‖+‖a‖) :=
    ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using L.le_opNorm v)).trans
      (mul_le_mul_of_nonneg_left hv (norm_nonneg L))
  change ‖a+G v‖*‖L‖ ≤ ε*‖a+G v‖^p.val+K at hy
  dsimp only [ε] at hy
  rw [one_div_mul_eq_div] at hy
  have he : ‖a+G v‖^p.val/p.val = 2*(‖a+G v‖^p.val/(2*p.val)) := by ring
  rw [he]
  nlinarith only [hy,hL]

/-- The fixed affine shift commutes with the actual midpoint in the source carrier. -/
theorem _root_.PParabolic.Elliptic.Internal.Comparison.affine_power_midpoint_identity {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (G : X →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q (volume.restrict D))
    (a : Lp (PParabolic.HilbertVec n) p.q (volume.restrict D)) (L : X →L[ℝ] ℝ) (u v : X) :
    ((‖a+G u‖^p.val/p.val-L u)+(‖a+G v‖^p.val/p.val-L v))/2-
      (‖a+G ((1/2:ℝ) • (u+v))‖^p.val/p.val-L ((1/2:ℝ) • (u+v))) =
    ∫ x in D, ((‖(a+G u) x‖^p.val/p.val+‖(a+G v) x‖^p.val/p.val)/2-
      ‖(1/2:ℝ) • ((a+G u) x+(a+G v) x)‖^p.val/p.val) := by
  have he : a+G ((1/2:ℝ) • (u+v)) = (1/2:ℝ) • ((a+G u)+(a+G v)) := by
    rw [map_smul,map_add]
    module
  have h := PParabolic.Existence.Internal.gradient_energy_midpoint_identity p (a+G u) (a+G v)
  simp_rw [PParabolic.Existence.Internal.gradient_energy_eq_norm_rpow] at h
  simp only [PParabolic.Analysis.Internal.euclideanMidpointDefect,PParabolic.Analysis.Internal.euclideanPEnergy] at h
  rw [he,map_smul,map_add]
  simp only [smul_eq_mul]
  linarith only [h]

/-- The original affine functional attains its minimum in the complete isometric carrier. -/
private theorem exists_affine_power_minimizer {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (G : X →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q (volume.restrict D))
    (a : Lp (PParabolic.HilbertVec n) p.q (volume.restrict D)) (L : X →L[ℝ] ℝ) :
    ∃ v : X, ∀ w : X,
      ‖a+G v‖^p.val/p.val-L v ≤ ‖a+G w‖^p.val/p.val-L w := by
  let J : X → ℝ := fun v => ‖a+G v‖^p.val/p.val-L v
  obtain ⟨K,hK⟩ := PParabolic.Elliptic.Internal.Comparison.affine_power_functional_lower_bound p D G a L
  have hb : BddBelow (range J) := by
    refine ⟨-K,?_⟩
    rintro _ ⟨v,rfl⟩
    have h := hK v
    have hn : 0 ≤ ‖a+G v‖^p.val/(2*p.val) :=
      div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (mul_pos (by norm_num) p.pos).le
    change -K ≤ ‖a+G v‖^p.val/p.val-L v
    linarith only [h,hn]
  let α : ℝ := sInf (range J)
  have hα (v : X) : α ≤ J v := csInf_le hb (mem_range_self v)
  obtain ⟨z,hz,hzt⟩ := PParabolic.Analysis.Internal.exists_minimizing_sequence J hb
  have hE : ∃ B : ℝ, ∀ k, ∫ x in D, ‖(a+G (z k)) x‖^p.val ≤ B := by
    refine ⟨(α+1+K)*(2*p.val),?_⟩
    intro k
    rw [PParabolic.Existence.Internal.gradient_energy_eq_norm_rpow]
    have hnear : J (z k) ≤ α+1 := (hz k).2.trans (by linarith only [PParabolic.Analysis.Internal.minimizingError_le_one k])
    have hlower := hK (z k)
    have hbound : ‖a+G (z k)‖^p.val/(2*p.val) ≤ α+1+K := by
      change J (z k) ≤ α+1 at hnear
      dsimp only [J] at hnear
      linarith only [hnear,hlower]
    exact (div_le_iff₀ (mul_pos (by norm_num) p.pos)).mp hbound
  let H : ℕ × ℕ → ℝ := fun jk => ∫ x in D,
    PParabolic.Analysis.Internal.euclideanMidpointDefect p ((a+G (z jk.1)) x) ((a+G (z jk.2)) x)
  have hHpos (jk : ℕ × ℕ) : 0 ≤ H jk :=
    integral_nonneg (fun x => PParabolic.Analysis.Internal.euclidean_midpoint_defect_nonneg p _ _)
  have hHbound (jk : ℕ × ℕ) : H jk ≤ (PParabolic.Analysis.Internal.minimizingError jk.1+PParabolic.Analysis.Internal.minimizingError jk.2)/2 := by
    have he := PParabolic.Elliptic.Internal.Comparison.affine_power_midpoint_identity p D G a L (z jk.1) (z jk.2)
    have hm := hα ((1/2:ℝ) • (z jk.1+z jk.2))
    change (J (z jk.1)+J (z jk.2))/2-J ((1/2:ℝ) • (z jk.1+z jk.2)) = H jk at he
    have hi := (hz jk.1).2
    have hj := (hz jk.2).2
    linarith only [he,hm,hi,hj]
  have ht : Tendsto (fun jk : ℕ × ℕ => (PParabolic.Analysis.Internal.minimizingError jk.1+PParabolic.Analysis.Internal.minimizingError jk.2)/2)
      (atTop ×ˢ atTop) (𝓝 0) := by
    simpa only [Function.comp_def,zero_add,zero_div] using!
      ((PParabolic.Analysis.Internal.minimizingError_tendsto_zero.comp tendsto_fst).add
        (PParabolic.Analysis.Internal.minimizingError_tendsto_zero.comp tendsto_snd)).div_const (2:ℝ)
  have hHlim := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht hHpos hHbound
  have hc := PParabolic.Analysis.Internal.cauchySeq_lp_of_euclidean_midpoint_defect_tendsto_zero p
    (fun k => a+G (z k)) hE hHlim
  have hcz : CauchySeq z := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hc ε hε
    refine ⟨N,?_⟩
    intro i hi j hj
    have hh := hN i hi j hj
    rw [dist_eq_norm] at hh ⊢
    have he : (a+G (z i))-(a+G (z j)) = G (z i-z j) := by rw [map_sub]; abel
    rw [he,G.norm_map] at hh
    exact hh
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hcz
  have hJ : Continuous J :=
    (((Real.continuous_rpow_const p.pos.le).comp (continuous_const.add G.continuous).norm).div_const p.val).sub L.continuous
  have hmin : J v = α := tendsto_nhds_unique ((hJ.tendsto v).comp hv) hzt
  exact ⟨v,fun w => hmin.le.trans (hα w)⟩

/-- The affine power minimizer, exposed for reuse by elliptic library results. -/
theorem _root_.PParabolic.Elliptic.Internal.Comparison.exists_affine_power_minimizer
    {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (G : X →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q (volume.restrict D))
    (a : Lp (PParabolic.HilbertVec n) p.q (volume.restrict D)) (L : X →L[ℝ] ℝ) :
    ∃ v : X, ∀ w : X,
      ‖a+G v‖^p.val/p.val-L v ≤ ‖a+G w‖^p.val/p.val-L w := by
  exact Wiener.Comparison.exists_affine_power_minimizer p D G a L

/-- First variations of the actual minimizer give its full affine Euler equation. -/
theorem _root_.PParabolic.Elliptic.Internal.Comparison.affine_power_minimizer_equation {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (G : X →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q (volume.restrict D))
    (a : Lp (PParabolic.HilbertVec n) p.q (volume.restrict D)) (L : X →L[ℝ] ℝ)
    (v : X) (hv : ∀ w : X, ‖a+G v‖^p.val/p.val-L v ≤ ‖a+G w‖^p.val/p.val-L w)
    (w : X) :
    (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p ((a+G v) x)) ((G w) x)) = L w := by
  let f : ℝ → ℝ := fun t => ‖a+G (v+t • w)‖^p.val/p.val-L (v+t • w)
  have he (t : ℝ) : ‖a+G (v+t • w)‖^p.val/p.val =
      ∫ x in D, ‖(a+G v) x+t • (G w) x‖^p.val/p.val := by
    rw [← PParabolic.Existence.Internal.gradient_energy_eq_norm_rpow,← integral_div]
    have hvec : a+G (v+t • w) = (a+G v)+t • G w := by
      rw [map_add,map_smul,add_assoc]
    rw [hvec]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (a+G v) (t • G w),Lp.coeFn_smul t (G w)] with x hx hy
    rw [hx,Pi.add_apply,hy,Pi.smul_apply]
  have hf : f = (fun t => (∫ x in D, ‖(a+G v) x+t • (G w) x‖^p.val/p.val)-(L v+t*L w)) := by
    funext t
    dsimp only [f]
    rw [he,map_add,map_smul,smul_eq_mul]
  have henergy := PParabolic.Equation.Internal.hasDerivAt_integral_gradient_energy p (Lp.memLp (a+G v)) (Lp.memLp (G w))
  have hload : HasDerivAt (fun t : ℝ => L v+t*L w) (L w) 0 := by
    simpa only [one_mul,id_eq] using! (((hasDerivAt_id (0:ℝ)).mul_const (L w)).const_add (L v))
  have hder : HasDerivAt f
      ((∫ x in D, inner ℝ (PParabolic.Equation.pFlux p ((a+G v) x)) ((G w) x))-L w) 0 := by
    rw [hf]
    exact henergy.sub hload
  have hlocal : IsLocalMin f 0 := by
    apply Eventually.of_forall
    intro t
    change f 0 ≤ f t
    simpa only [f,zero_smul,add_zero] using hv (v+t • w)
  exact sub_eq_zero.mp (hlocal.hasDerivAt_eq_zero hder)


/-- A continuous scalar function belongs to Lp on a bounded open spatial domain. -/
theorem _root_.PParabolic.Elliptic.Internal.Comparison.continuous_memLp_bounded_domain {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (f : PParabolic.Space n → ℝ) (hf : Continuous f) :
    MemLp f p.q (volume.restrict D) := by
  obtain ⟨χ,hχ,hc,_,_,hone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hb.isCompact_closure isOpen_univ
    (subset_univ (closure D))
  have hm := (((hχ.continuous.mul hf).memLp_of_hasCompactSupport hc.mul_right) :
    MemLp (fun x => χ x*f x) p.q volume).restrict D
  apply hm.ae_eq
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  change χ x*f x = f x
  rw [subset_of_mem_nhdsSet hone (subset_closure hx),one_mul]

/-- The prescribed smooth lifting has its literal physical gradient on D. -/
theorem _root_.PParabolic.Elliptic.Internal.Comparison.exists_smooth_lifting_w1p {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ ∞ g) :
    ∃ u : PParabolic.FunctionSpaces.W1pFunction D p.q, u.toFun = g ∧
      u.grad = (fun x i => fderiv ℝ g x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
  exact ⟨{
    toFun := g
    grad := fun x i => fderiv ℝ g x (PParabolic.FunctionSpaces.Internal.basisVec i)
    memLp := PParabolic.Elliptic.Internal.Comparison.continuous_memLp_bounded_domain p ho hb g hg.continuous
    gradMemLp := fun i => PParabolic.Elliptic.Internal.Comparison.continuous_memLp_bounded_domain p ho hb _
      ((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const)
    hasWeakGradient := PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono (subset_univ D)
      (fun _ => PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.of_contDiff_univ (hg.of_le (by norm_num))) },rfl,rfl⟩

/-- Affine Poisson existence is produced by actual minimization and first variations. -/
private theorem exists_affine_poisson_solution {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ ∞ g) :
    ∃ b : PParabolic.FunctionSpaces.W1pFunction D p.q, PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b ∧ PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D ho hb hl b := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨u,hu,_⟩ := PParabolic.Elliptic.Internal.Comparison.exists_smooth_lifting_w1p p ho hb g hg
  let X := PParabolic.FunctionSpaces.DirichletSpace hn p ho hb
  let G : X →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q (volume.restrict D) := PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry
  have hGu : MemLp (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q (volume.restrict D) :=
    MemLp.of_eval_piLp u.gradMemLp
  let a := hGu.toLp (fun x => PParabolic.HilbertVec.ofVec (u.grad x))
  let Q : X →L[ℝ] Lp ℝ p.q (volume.restrict D) :=
    ⟨PParabolic.FunctionSpaces.DirichletSpace.scalarLpLinear,PParabolic.FunctionSpaces.DirichletSpace.continuous_scalarLp⟩
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have h1 : MemLp (fun _ : PParabolic.Space n => (1:ℝ)) p.dual.q (volume.restrict D) := memLp_const 1
  let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict D) p.dual.q p.q
  let L : X →L[ℝ] ℝ := (P (h1.toLp (fun _ => (1:ℝ)))).comp Q
  have hL (z : X) : L z = ∫ x in D, z.scalarLp x := by
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [h1.coeFn_toLp] with x hx
    change h1.toLp _ x*(Q z) x = z.scalarLp x
    rw [hx,one_mul]
    rfl
  obtain ⟨z,hz⟩ := exists_affine_power_minimizer p D G a L
  obtain ⟨v,_,hvg⟩ := z.toClass.property
  let b : PParabolic.FunctionSpaces.W1pFunction D p.q := {
    toFun := fun x => u.toFun x+v.toFun x
    grad := fun x i => u.grad x i+v.grad x i
    memLp := u.memLp.add v.memLp
    gradMemLp := fun i => (u.gradMemLp i).add (v.gradMemLp i)
    hasWeakGradient := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp ho p u.memLp v.memLp u.gradMemLp v.gradMemLp
      u.hasWeakGradient v.hasWeakGradient }
  have hbgrad : (fun x => (a+G z) x) =ᵐ[volume.restrict D]
      (fun x => PParabolic.HilbertVec.ofVec (b.grad x)) := by
    filter_upwards [Lp.coeFn_add a (G z),hGu.coeFn_toLp,hvg] with x hx ha hv
    rw [hx,Pi.add_apply,ha]
    change PParabolic.HilbertVec.ofVec (u.grad x)+z.toClass.val.snd x = PParabolic.HilbertVec.ofVec (b.grad x)
    rw [hv]
    rfl
  refine ⟨b,⟨v,?_⟩,?_⟩
  · exact Eventually.of_forall fun x => by change u.toFun x+v.toFun x = g x+v.toFun x; rw [hu]
  · intro φ
    have hGφ : MemLp (fun x => PParabolic.HilbertVec.ofVec (φ.grad x)) p.q (volume.restrict D) :=
      MemLp.of_eval_piLp φ.gradMemLp
    let c : PParabolic.FunctionSpaces.ZeroTraceClass p ho := ⟨WithLp.toLp p.q (φ.memLp.toLp φ.toFun,
      hGφ.toLp (fun x => PParabolic.HilbertVec.ofVec (φ.grad x))),
      ⟨φ,φ.memLp.coeFn_toLp,hGφ.coeFn_toLp⟩⟩
    let w : X := PParabolic.FunctionSpaces.DirichletSpace.fromClass c
    have hwv : (fun x => w.scalarLp x) =ᵐ[volume.restrict D] φ.toFun := φ.memLp.coeFn_toLp
    have hwg : (fun x => (G w) x) =ᵐ[volume.restrict D]
        (fun x => PParabolic.HilbertVec.ofVec (φ.grad x)) := hGφ.coeFn_toLp
    have heq := PParabolic.Elliptic.Internal.Comparison.affine_power_minimizer_equation p D G a L z hz w
    rw [hL w] at heq
    have hleft : (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p ((a+G z) x)) ((G w) x)) =
        ∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x))) (PParabolic.HilbertVec.ofVec (φ.grad x)) := by
      apply integral_congr_ae
      filter_upwards [hbgrad,hwg] with x hx hy
      rw [hx,hy]
    rw [hleft,integral_congr_ae hwv] at heq
    exact heq

/-- The minimizer and uniqueness concern AE classes, never arbitrary representatives. -/
theorem _root_.PParabolic.Elliptic.Internal.Comparison.exists_poisson_minimizer_and_comparison {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ ∞ g) :
    (∃ b : PParabolic.FunctionSpaces.W1pFunction D p.q, PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b ∧ PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D ho hb hl b ∧
      (∀ v : PParabolic.FunctionSpaces.W1pFunction D p.q, PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g v →
        PParabolic.Elliptic.Internal.Comparison.poissonFunctional p D ho hb hl b ≤ PParabolic.Elliptic.Internal.Comparison.poissonFunctional p D ho hb hl v) ∧
      (∀ v : PParabolic.FunctionSpaces.W1pFunction D p.q, PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g v → PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D ho hb hl v →
        v.toFun =ᵐ[volume.restrict D] b.toFun)) ∧
    (∀ b1 b2 : PParabolic.FunctionSpaces.W1pFunction D p.q, PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D ho hb hl b1 → PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D ho hb hl b2 →
      (∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q, v.toW1pFunction.toFun =ᵐ[volume.restrict D]
        (fun x => max (b1.toFun x-b2.toFun x) 0)) →
      ∀ᵐ x ∂volume.restrict D, b1.toFun x ≤ b2.toFun x) := by
  have hcompare : ∀ b1 b2 : PParabolic.FunctionSpaces.W1pFunction D p.q, PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D ho hb hl b1 →
      PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D ho hb hl b2 →
      (∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q, v.toFun =ᵐ[volume.restrict D]
        (fun x => max (b1.toFun x-b2.toFun x) 0)) →
      ∀ᵐ x ∂volume.restrict D, b1.toFun x ≤ b2.toFun x := by
    intro b1 b2 he1 he2 hv
    obtain ⟨v,hv⟩ := hv
    exact PParabolic.Elliptic.Internal.Comparison.elliptic_comparison_of_positivePart_zeroTrace hn p ho hb b1 b2
      (fun T => (he1 T).trans (he2 T).symm) v hv
  refine ⟨?_,hcompare⟩
  obtain ⟨b,hbt,hbe⟩ : ∃ b : PParabolic.FunctionSpaces.W1pFunction D p.q,
      PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b ∧ PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D ho hb hl b := by
    exact Wiener.Comparison.exists_affine_poisson_solution hn p D ho hb hl g hg
  refine ⟨b,hbt,hbe,?_,?_⟩
  · intro v hvt
    exact Wiener.Comparison.poisson_minimizes_of_equation p D ho hb hl g b v hbt hvt hbe
  · intro v hvt hve
    exact Wiener.Comparison.elliptic_unique_of_same_affine_trace hn p ho hb g v b
      (fun T => (hve T).trans (hbe T).symm) hvt hbt

/-- Both boundary positive parts carry actual local zero trace and the correct PDE signs. -/
theorem _root_.PParabolic.Elliptic.Internal.Comparison.poisson_boundary_positive_parts {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ ∞ g)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q) (hbtrace : PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b)
    (hbeq : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D ho hb hl b) (x0 : PParabolic.Space n) (hx : x0 ∈ frontier D)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r0 : ℝ, 0 < r0 ∧ (∀ x ∈ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0, |g x-g x0| < ε) ∧
      let wp := fun x => max (b.toFun x-g x0-ε) 0
      let wm := fun x => max (g x0-ε-b.toFun x) 0
      let Gp := fun x => if g x0+ε < b.toFun x then PParabolic.HilbertVec.ofVec (b.grad x) else 0
      let Gm := fun x => if b.toFun x < g x0-ε then -PParabolic.HilbertVec.ofVec (b.grad x) else 0
      PParabolic.Elliptic.Internal.Comparison.HasLocalZeroTrace p D x0 r0 wp ∧ PParabolic.Elliptic.Internal.Comparison.HasLocalZeroTrace p D x0 r0 wm ∧
      PParabolic.Elliptic.Internal.Comparison.LocalEllipticSubsolution p D x0 r0 wp Gp 1 ∧
      PParabolic.Elliptic.Internal.Comparison.LocalEllipticSubsolution p D x0 r0 wm Gm 0 ∧
      PParabolic.Elliptic.Internal.Comparison.LocalEllipticSubsolution p D x0 r0 wm Gm 1 := by
  obtain ⟨_,_,_⟩ := And.intro hn (And.intro hl hx)
  obtain ⟨r0,hr0,hosc⟩ := PParabolic.Elliptic.Internal.Comparison.exists_centeredBall_oscillation_radius g hg.continuous x0 ε hε
  refine ⟨r0,hr0,hosc,?_⟩
  have hpbase := Wiener.Comparison.affine_positivePart_hasLocalZeroTrace p D ho g hg b hbtrace x0 r0 (g x0+ε) (by
    intro x hx
    have hh := (abs_lt.mp (hosc x hx)).2
    linarith only [hh])
  have hp : PParabolic.Elliptic.Internal.Comparison.HasLocalZeroTrace p D x0 r0 (fun x => max (b.toFun x-g x0-ε) 0) := by
    have heq : (fun x => max (b.toFun x-g x0-ε) 0) = (fun x => max (b.toFun x-(g x0+ε)) 0) := by
      funext x
      congr 1
      ring
    rw [heq]
    exact hpbase
  let bn : PParabolic.FunctionSpaces.W1pFunction D p.q := {
    toFun := fun x => -b.toFun x
    grad := fun x i => -b.grad x i
    memLp := b.memLp.neg
    gradMemLp := fun i => (b.gradMemLp i).neg
    hasWeakGradient := by
      simpa only [Pi.smul_apply,smul_eq_mul,neg_one_mul] using PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1) b.hasWeakGradient }
  have hntrace : ∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q, bn.toFun =ᵐ[volume.restrict D] (fun x => -g x+v.toFun x) := by
    obtain ⟨v,hv⟩ := hbtrace
    obtain ⟨vn,hvn,_⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_smul p (-1) v
    refine ⟨vn,?_⟩
    filter_upwards [hv] with x hx
    rw [hvn]
    change -b.toFun x = -g x+(-1)*v.toFun x
    rw [hx]
    ring
  have hmbase := Wiener.Comparison.affine_positivePart_hasLocalZeroTrace p D ho (fun x => -g x) hg.neg bn hntrace
    x0 r0 (-g x0+ε) (by
      intro x hx
      have hh := (abs_lt.mp (hosc x hx)).1
      linarith only [hh])
  have hm : PParabolic.Elliptic.Internal.Comparison.HasLocalZeroTrace p D x0 r0 (fun x => max (g x0-ε-b.toFun x) 0) := by
    have heq : (fun x => max (g x0-ε-b.toFun x) 0) =
        (fun x => max (bn.toFun x-(-g x0+ε)) 0) := by
      funext x
      congr 1
      change g x0-ε-b.toFun x = -b.toFun x-(-g x0+ε)
      ring
    rw [heq]
    exact hmbase
  let wp := fun x => max (b.toFun x-g x0-ε) 0
  let wm := fun x => max (g x0-ε-b.toFun x) 0
  let Gp := fun x => if g x0+ε < b.toFun x then PParabolic.HilbertVec.ofVec (b.grad x) else 0
  let Gm := fun x => if b.toFun x < g x0-ε then -PParabolic.HilbertVec.ofVec (b.grad x) else 0
  have hwpval : wp = (fun x => max (b.toFun x-(g x0+ε)) 0) := by
    funext x
    change max (b.toFun x-g x0-ε) 0 = max (b.toFun x-(g x0+ε)) 0
    congr 1
    ring
  have hpSob : PParabolic.Elliptic.Internal.Comparison.HasBoundarySobolev p D x0 r0 wp Gp := by
    rw [hwpval]
    exact Wiener.Comparison.full_positivePart_hasBoundarySobolev p D ho hb b (g x0+ε) x0 r0
  have hwmval : wm = (fun x => max (bn.toFun x-(-g x0+ε)) 0) := by
    funext x
    change max (g x0-ε-b.toFun x) 0 = max (-b.toFun x-(-g x0+ε)) 0
    congr 1
    ring
  have hGm : Gm = (fun x => if -g x0+ε < bn.toFun x then PParabolic.HilbertVec.ofVec (bn.grad x) else 0) := by
    funext x
    by_cases hx : b.toFun x < g x0-ε
    · have hc : -g x0+ε < bn.toFun x := by change -g x0+ε < -b.toFun x; linarith only [hx]
      simp only [Gm,if_pos hx,if_pos hc]
      rfl
    · have hc : ¬ -g x0+ε < bn.toFun x := by
        intro h
        apply hx
        change -g x0+ε < -b.toFun x at h
        linarith only [h]
      simp only [Gm,if_neg hx,if_neg hc]
  have hmSob : PParabolic.Elliptic.Internal.Comparison.HasBoundarySobolev p D x0 r0 wm Gm := by
    rw [hwmval,hGm]
    exact Wiener.Comparison.full_positivePart_hasBoundarySobolev p D ho hb bn (-g x0+ε) x0 r0
  have hsigns : (∀ φ : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (∀ᵐ x ∂volume.restrict D, 0 ≤ φ.toFun x) → HasCompactSupport φ.toFun →
      tsupport φ.toFun ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0 →
      (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (Gp x)) (PParabolic.HilbertVec.ofVec (φ.grad x))) ≤
        (1:ℝ)*∫ x in D, φ.toFun x) ∧
    (∀ φ : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (∀ᵐ x ∂volume.restrict D, 0 ≤ φ.toFun x) → HasCompactSupport φ.toFun →
      tsupport φ.toFun ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0 →
      (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (Gm x)) (PParabolic.HilbertVec.ofVec (φ.grad x))) ≤
        (0:ℝ)*∫ x in D, φ.toFun x) ∧
    (∀ φ : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (∀ᵐ x ∂volume.restrict D, 0 ≤ φ.toFun x) → HasCompactSupport φ.toFun →
      tsupport φ.toFun ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0 →
      (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (Gm x)) (PParabolic.HilbertVec.ofVec (φ.grad x))) ≤
        (1:ℝ)*∫ x in D, φ.toFun x) := by
    have hbplus (T : PParabolic.FunctionSpaces.W10pFunction D p.q) :
        (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x)))
          (PParabolic.HilbertVec.ofVec (T.grad x))) = (1:ℝ)*∫ x in D, T.toFun x := by
      simpa only [one_mul] using hbeq T
    have hbminus (T : PParabolic.FunctionSpaces.W10pFunction D p.q) :
        (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (bn.grad x)))
          (PParabolic.HilbertVec.ofVec (T.grad x))) = (-1:ℝ)*∫ x in D, T.toFun x := by
      have hodd (ξ : PParabolic.HilbertVec n) : PParabolic.Equation.pFlux p (-ξ) = -PParabolic.Equation.pFlux p ξ := by
        simp only [PParabolic.Equation.pFlux,norm_neg,smul_neg]
      change (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (-PParabolic.HilbertVec.ofVec (b.grad x)))
        (PParabolic.HilbertVec.ofVec (T.grad x))) = _
      simp_rw [hodd,inner_neg_left]
      rw [integral_neg,hbeq T,neg_one_mul]
    refine ⟨?_,?_,?_⟩
    · intro φ hφ _ _
      exact Wiener.Comparison.elliptic_positivePart_test_estimate p ho hb b 1 1 zero_le_one le_rfl hbplus
        (g x0+ε) φ hφ
    · intro φ hφ _ _
      rw [hGm]
      exact Wiener.Comparison.elliptic_positivePart_test_estimate p ho hb bn (-1) 0 le_rfl (by norm_num) hbminus
        (-g x0+ε) φ hφ
    · intro φ hφ _ _
      rw [hGm]
      exact Wiener.Comparison.elliptic_positivePart_test_estimate p ho hb bn (-1) 1 zero_le_one (by norm_num) hbminus
        (-g x0+ε) φ hφ
  exact ⟨hp,hm,⟨hpSob,hsigns.1⟩,⟨hmSob,hsigns.2.1⟩,⟨hmSob,hsigns.2.2⟩⟩
end Wiener.Comparison
