/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.Analysis.UniformBoundInterpolation
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Literal scalar kernels and Banach-valued time smoothing.
The bump is the explicit function exp(-1/(ε²-t²)) on |t|<ε, zero elsewhere,
normalized by its positive integral. No bump-function witness is selected.
These generic convolution facts do not construct the reflected raw profile or
assert strong Lp approximation or the Gelfand energy representative. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Function ContinuousLinearMap
open scoped ENNReal Topology ContDiff Convolution

namespace Wiener.Evolution

/-- The explicit unnormalized scalar time bump, on the positive width carrier. -/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.timeBump (ε : {r : ℝ // 0 < r}) (t : ℝ) : ℝ :=
  expNegInvGlue (ε.val ^ 2 - t ^ 2)

private theorem contDiff_timeBump (ε : {r : ℝ // 0 < r}) :
    ContDiff ℝ (⊤ : ℕ∞) (PParabolic.FunctionSpaces.Internal.Evolution.timeBump ε) :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

private theorem timeBump_nonneg (ε : {r : ℝ // 0 < r}) (t : ℝ) : 0 ≤ PParabolic.FunctionSpaces.Internal.Evolution.timeBump ε t :=
  expNegInvGlue.nonneg _

private theorem support_timeBump (ε : {r : ℝ // 0 < r}) :
    support (PParabolic.FunctionSpaces.Internal.Evolution.timeBump ε) = Ioo (-ε.val) ε.val := by
  ext t
  change ¬ (expNegInvGlue (ε.val ^ 2 - t ^ 2) = 0) ↔ -ε.val < t ∧ t < ε.val
  rw [expNegInvGlue.zero_iff_nonpos, not_le]
  constructor
  · intro h
    constructor <;> nlinarith [ε.property, sq_nonneg (t + ε.val), sq_nonneg (t - ε.val)]
  · rintro ⟨hl, hr⟩
    nlinarith [mul_pos (sub_pos.mpr hr) (show 0 < ε.val + t by linarith only [hl])]

private theorem hasCompactSupport_timeBump (ε : {r : ℝ // 0 < r}) :
    HasCompactSupport (PParabolic.FunctionSpaces.Internal.Evolution.timeBump ε) := by
  apply IsCompact.of_isClosed_subset isCompact_Icc isClosed_closure
  exact closure_minimal (by rw [support_timeBump]; exact Ioo_subset_Icc_self) isClosed_Icc

private theorem integrable_timeBump (ε : {r : ℝ // 0 < r}) : Integrable (PParabolic.FunctionSpaces.Internal.Evolution.timeBump ε) :=
  (contDiff_timeBump ε).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_timeBump ε)

private theorem integral_timeBump_pos (ε : {r : ℝ // 0 < r}) :
    0 < ∫ t, PParabolic.FunctionSpaces.Internal.Evolution.timeBump ε t := by
  rw [integral_pos_iff_support_of_nonneg (timeBump_nonneg ε) (integrable_timeBump ε),
    support_timeBump, Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (by linarith only [ε.property])

/-- The explicit nonnegative scalar time kernel of unit mass. -/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε : {r : ℝ // 0 < r}) (t : ℝ) : ℝ :=
  PParabolic.FunctionSpaces.Internal.Evolution.timeBump ε t / ∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeBump ε s

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg (ε : {r : ℝ // 0 < r}) (t : ℝ) : 0 ≤ PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε t :=
  div_nonneg (Wiener.Evolution.timeBump_nonneg ε t) (Wiener.Evolution.integral_timeBump_pos ε).le

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel (ε : {r : ℝ // 0 < r}) :
    ∫ t, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε t = 1 := by
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.timeKernel, integral_div, div_self (Wiener.Evolution.integral_timeBump_pos ε).ne']

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel (ε : {r : ℝ // 0 < r}) :
    ContDiff ℝ (⊤ : ℕ∞) (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) := (Wiener.Evolution.contDiff_timeBump ε).div_const _

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel (ε : {r : ℝ // 0 < r}) :
    support (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) = Ioo (-ε.val) ε.val := by
  ext t
  change PParabolic.FunctionSpaces.Internal.Evolution.timeBump ε t / (∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeBump ε s) ≠ 0 ↔ t ∈ Ioo (-ε.val) ε.val
  rw [div_ne_zero_iff]
  exact ⟨fun h => (congrArg (fun A : Set ℝ => t ∈ A) (Wiener.Evolution.support_timeBump ε)).mp h.1,
    fun h => ⟨(congrArg (fun A : Set ℝ => t ∈ A) (Wiener.Evolution.support_timeBump ε)).mpr h,
      (Wiener.Evolution.integral_timeBump_pos ε).ne'⟩⟩

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel (ε : {r : ℝ // 0 < r}) :
    HasCompactSupport (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) := by
  apply IsCompact.of_isClosed_subset isCompact_Icc isClosed_closure
  exact closure_minimal (by rw [PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel]; exact Ioo_subset_Icc_self) isClosed_Icc

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeKernel (ε : {r : ℝ // 0 < r}) : Integrable (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) :=
  (Wiener.Evolution.integrable_timeBump ε).div_const _

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Actual scalar convolution of a raw Banach-valued profile. -/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε : {r : ℝ // 0 < r}) (f : ℝ → X) : ℝ → X :=
  PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε ⋆[lsmul ℝ ℝ, volume] f

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing_eq_integral (ε : {r : ℝ // 0 < r}) (f : ℝ → X) (t : ℝ) :
    PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε f t = ∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s • f (t - s) := rfl

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeSmoothing (ε : {r : ℝ // 0 < r}) {f : ℝ → X}
    (hf : LocallyIntegrable f) : ContDiff ℝ (⊤ : ℕ∞) (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε f) :=
  (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel ε).contDiff_convolution_left (lsmul ℝ ℝ)
    (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel ε) hf

/-- The actual derivative is convolution with the scalar kernel derivative. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.hasDerivAt_timeSmoothing (ε : {r : ℝ // 0 < r}) {f : ℝ → X}
    (hf : LocallyIntegrable f) (t : ℝ) :
    HasDerivAt (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε f)
      ((deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) ⋆[lsmul ℝ ℝ, volume] f) t) t :=
  (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel ε).hasDerivAt_convolution_left (lsmul ℝ ℝ)
    ((PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel ε).of_le (by norm_num)) hf t

/-- The kernel fixes constant profiles exactly, including nonzero constants. -/
private theorem timeSmoothing_const [CompleteSpace X] (ε : {r : ℝ // 0 < r}) (v : X) (t : ℝ) :
    PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε (fun _ => v) t = v := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing_eq_integral, integral_smul_const, PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel, one_smul]

/-- The support of the explicit kernels shrinks to zero with their widths. -/
private theorem tendsto_support_timeKernel {ι : Type*} {l : Filter ι}
    {ε : ι → {r : ℝ // 0 < r}} (hε : Tendsto (fun i => (ε i).val) l (𝓝 0)) :
    Tendsto (fun i => support (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε i))) l (𝓝 (0 : ℝ)).smallSets := by
  rw [Metric.nhds_basis_ball.smallSets.tendsto_right_iff]
  intro δ hδ
  filter_upwards [hε.eventually (gt_mem_nhds hδ)] with i hi
  rw [PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel, Real.ball_eq_Ioo]
  simpa only [mem_powerset_iff, zero_sub, zero_add] using Ioo_subset_Ioo (neg_le_neg hi.le) hi.le

/-- Pointwise approximation for continuous Banach-valued functions. This does
not assert strong Lp approximation for a raw merely measurable profile. -/
private theorem tendsto_timeSmoothing_of_continuous [CompleteSpace X] {ι : Type*} {l : Filter ι}
    {ε : ι → {r : ℝ // 0 < r}} (hε : Tendsto (fun i => (ε i).val) l (𝓝 0))
    {f : ℝ → X} (hf : Continuous f) (t : ℝ) :
    Tendsto (fun i => PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε i) f t) l (𝓝 (f t)) :=
  convolution_tendsto_right
    (Eventually.of_forall fun i => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg (ε i))
    (Eventually.of_forall fun i => PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel (ε i))
    (tendsto_support_timeKernel hε)
    (Eventually.of_forall fun _ => hf.aestronglyMeasurable)
    ((hf.tendsto t).comp tendsto_snd) tendsto_const_nhds

/-- Convolution preserves an essential norm bound, without changing the bound
on exceptional raw-profile values or assuming pointwise boundedness. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.norm_timeSmoothing_le (ε : {r : ℝ // 0 < r}) {f : ℝ → X} {K : ℝ}
    (hbound : ∀ᵐ t ∂volume, ‖f t‖ ≤ K) (t : ℝ) :
    ‖PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε f t‖ ≤ K := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing_eq_integral]
  have htrans : ∀ᵐ s ∂volume, ‖f (t - s)‖ ≤ K :=
    (volume.measurePreserving_sub_left t).quasiMeasurePreserving.ae hbound
  calc
    ‖∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s • f (t - s)‖ ≤ ∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s * K := by
      apply norm_integral_le_of_norm_le ((PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeKernel ε).mul_const K)
      filter_upwards [htrans] with s hs
      rw [norm_smul, Real.norm_of_nonneg (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg ε s)]
      exact mul_le_mul_of_nonneg_left hs (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg ε s)
    _ = K := by rw [integral_mul_const, PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel, one_mul]

/-- Continuous linear maps commute with the actual convolution integral. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.map_timeSmoothing [CompleteSpace X] [CompleteSpace Y] (ε : {r : ℝ // 0 < r}) (L : X →L[ℝ] Y)
    {f : ℝ → X} (hf : LocallyIntegrable f) (t : ℝ) :
    L (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε f t) = PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε (L ∘ f) t := by
  have hi := (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel ε).convolutionExists_left (lsmul ℝ ℝ)
    (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel ε).continuous hf t
  calc
    L (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε f t) = ∫ s, L (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s • f (t - s)) :=
      (L.integral_comp_comm hi).symm
    _ = PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε (L ∘ f) t := by
      simp only [PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing_eq_integral, map_smul, Function.comp_def]

omit [NormedSpace ℝ X] in
/-- Finite source time converts strong Lp convergence to convergence of the
first norm moment, for every p>1. -/
private theorem tendsto_integral_norm_zero_of_time_Lp {b T : ℝ} (p : PParabolic.Exponent)
    {ι : Type*} {l : Filter ι} {f : ι → PParabolic.FunctionSpaces.Evolution.Time b T → X}
    (hf : ∀ i, MemLp (f i) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hlim : Tendsto (fun i => eLpNorm (f i) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) l (𝓝 0)) :
    Tendsto (fun i => ∫ t, ‖f i t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) l (𝓝 0) := by
  have hr : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.q.toReal := by
    simp only [ENNReal.toReal_one, PParabolic.Exponent.q_toReal, div_one]
    exact sub_nonneg.mpr ((div_le_one p.pos).mpr p.one_lt.le)
  have hfin : (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.q.toReal) ≠ (∞ : ℝ≥0∞) :=
    ENNReal.rpow_ne_top_of_nonneg hr (measure_ne_top _ _)
  have hu := ENNReal.Tendsto.mul_const hlim (Or.inr hfin)
  simp only [zero_mul] at hu
  have h1 : Tendsto (fun i => eLpNorm (f i) 1 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun _ => zero_le) (fun i =>
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ p.q_one_lt.le (hf i).aestronglyMeasurable)
  have hR := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  have he (i : ι) : (eLpNorm (f i) 1 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal =
      ∫ t, ‖f i t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    rw [(hf i).mono_exponent p.q_one_lt.le |>.eLpNorm_eq_integral_rpow_norm one_ne_zero
      ENNReal.one_ne_top]
    simp only [ENNReal.toReal_one, Real.rpow_one, inv_one,
      ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
  simpa only [Function.comp_def, he, ENNReal.toReal_zero] using hR

omit [NormedSpace ℝ X] in
/-- The genuine uniform essential H bound upgrades strong time Lp convergence
to L2 for every p>1, including p<2. This uses Lp→L1 followed by bounded
interpolation, rather than a p<2→L2 embedding. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.tendsto_time_L2_of_Lp_uniform_bound {b T : ℝ} (p : PParabolic.Exponent)
    {ι : Type*} {l : Filter ι} {f : ι → PParabolic.FunctionSpaces.Evolution.Time b T → X} {K : ℝ}
    (hf : ∀ i, MemLp (f i) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hbound : ∀ i, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖f i t‖ ≤ K)
    (hlim : Tendsto (fun i => eLpNorm (f i) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (f i) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) l (𝓝 0) := by
  have h := PParabolic.Analysis.Internal.tendsto_eLpNorm_zero_of_uniform_bound (by norm_num : (1 : ℝ) ≤ 2)
    (fun i => (hf i).integrable p.q_one_lt.le) hbound
    (Wiener.Evolution.tendsto_integral_norm_zero_of_time_Lp p hf hlim)
  simpa only [ENNReal.ofReal_ofNat] using h

end Wiener.Evolution
end
