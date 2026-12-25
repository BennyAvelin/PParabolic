/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.Analysis.TestFunctions.SmoothTest
public import PParabolic.Analysis.SmoothApproximation.TransitionPrimitive
public import Mathlib.MeasureTheory.Measure.Support
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
public import PParabolic.Equation.Weak.Basic.Definitions
import PParabolic.Analysis.SmoothCompactCutoff
import PParabolic.Analysis.FiniteLpConvergence
import PParabolic.Regularity.LocalEnergy.Weak.BoundedDifferenceSource
import PParabolic.FunctionSpaces.GelfandTriple.GelfandTimeSmoothing
import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Continuity
import PParabolic.Regularity.Analysis.SmoothApproximation.TimeConvolutionLp
import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
import PParabolic.Regularity.Continuity.LocalSourceBounds
import PParabolic.FunctionSpaces.TimeDependent.SobolevConvolution
import PParabolic.Equation.Weak.Testing.NonlinearTimeCutoff
import PParabolic.Equation.Weak.Testing.SignedShiftedPairing
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The signed energy distribution estimate from weak local-energy data.-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff Convolution

namespace PParabolic.Equation.LocalEnergy.Weak

private theorem energy_limit_compact_time_support {a b : ℝ} {θ : ℝ → ℝ}
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ Ioo a b)
    (hne : (tsupport θ).Nonempty) :
    ∃ c d : ℝ, a < c ∧ c < d ∧ d < b ∧ tsupport θ ⊆ Ioo c d := by
  obtain ⟨lo, hlo, hmin⟩ := hθc.isCompact.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨hi, hhi, hmax⟩ := hθc.isCompact.exists_isMaxOn hne continuous_id.continuousOn
  have halo := (hθs hlo).1
  have hhib := (hθs hhi).2
  have hlohi : lo ≤ hi := hmin hhi
  refine ⟨(a + lo) / 2, (hi + b) / 2, ?_, ?_, ?_, ?_⟩ <;> try linarith
  intro t ht
  have hlot : lo ≤ t := hmin ht
  have hthi : t ≤ hi := hmax ht
  constructor <;> linarith

private theorem energy_limit_J_lipschitz : LipschitzWith 1 PParabolic.Analysis.smoothTransitionPrimitive := by
  apply lipschitzWith_of_nnnorm_deriv_le
    (fun r => (PParabolic.Analysis.hasDerivAt_smoothTransitionPrimitive r).differentiableAt)
  intro r
  rw [(PParabolic.Analysis.hasDerivAt_smoothTransitionPrimitive r).deriv]
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs,
    abs_of_nonneg (Real.smoothTransition.nonneg r)]
  exact Real.smoothTransition.le_one r

private theorem energy_limit_pass_to_limit
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {n : ℕ} (p : Exponent) (w : α → ℝ) (g A : α → HilbertVec n)
    (ws : ℕ → α → ℝ) (gs As : ℕ → α → HilbertVec n)
    (hw : MemLp w p.q μ) (hg : MemLp g p.q μ) (hA : MemLp A p.dual.q μ)
    (hws : ∀ j, MemLp (ws j) p.q μ) (hgs : ∀ j, MemLp (gs j) p.q μ)
    (hAs : ∀ j, MemLp (As j) p.dual.q μ)
    (hwlim : Tendsto (fun j => eLpNorm (ws j - w) p.q μ) atTop (𝓝 0))
    (hglim : Tendsto (fun j => eLpNorm (gs j - g) p.q μ) atTop (𝓝 0))
    (hAlim : Tendsto (fun j => eLpNorm (As j - A) p.dual.q μ) atTop (𝓝 0))
    (hwtop : MemLp w ∞ μ) (hwstop : ∀ j, MemLp (ws j) ∞ μ)
    (θ θd : α → ℝ) (hθd : MemLp θd ∞ μ)
    (hθtop : MemLp θ ∞ μ) (Cθ : ℝ)
    (hθbound : ∀ z, ‖θ z‖ ≤ Cθ)
    (hineq : ∀ᶠ j : ℕ in atTop,
      (∫ z, -PParabolic.Analysis.smoothTransitionPrimitive (ws j z) * θd z ∂μ) +
        ∫ z, θ z * inner ℝ (As j z)
          (deriv Real.smoothTransition (ws j z) • gs j z) ∂μ ≤ 0) :
    (∫ z, -PParabolic.Analysis.smoothTransitionPrimitive (w z) * θd z ∂μ) +
      ∫ z, θ z * inner ℝ (A z)
        (deriv Real.smoothTransition (w z) • g z) ∂μ ≤ 0 := by
  classical
  obtain ⟨L, hL0, hL⟩ := PParabolic.Analysis.exists_nonneg_bound_abs_deriv_smoothTransition
  have hN : ContDiff ℝ 1 Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).of_le (by norm_num)
  have hNderivCont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)
  have hNtop (f : α → ℝ) (hf : MemLp f ∞ μ) :
      MemLp (fun z => deriv Real.smoothTransition (f z)) ∞ μ := by
    apply memLp_top_of_bound (hNderivCont.comp_aestronglyMeasurable hf.aestronglyMeasurable) L
    filter_upwards [] with z
    exact hL (f z)
  have hB (j : ℕ) : MemLp
      (fun z => deriv Real.smoothTransition (ws j z) • gs j z) p.q μ :=
    (hNtop (ws j) (hwstop j)).smul (hgs j)
  have hBlim :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.tendsto_deriv_smul
      p (fun j => (hws j).aestronglyMeasurable) hw.aestronglyMeasurable hgs hg hwlim hglim hN hL
  have hBmem : MemLp
      (fun z => deriv Real.smoothTransition (w z) • g z) p.q μ :=
    (hNtop w hwtop).smul hg

  have hWone := PParabolic.Analysis.Internal.LocalEnergy.Weak.tendsto_eLpNorm_one_of_finite_exponent
    μ p ws w hws hw hwlim
  have hJzero : PParabolic.Analysis.smoothTransitionPrimitive 0 = 0 := by simp [PParabolic.Analysis.smoothTransitionPrimitive]
  have hJbound (r : ℝ) : ‖PParabolic.Analysis.smoothTransitionPrimitive r‖ ≤ ‖r‖ := by
    have h := energy_limit_J_lipschitz.dist_le_mul r 0
    simpa [dist_eq_norm, hJzero] using h
  have hJint (f : α → ℝ) (hf : MemLp f p.q μ) :
      Integrable (fun z => PParabolic.Analysis.smoothTransitionPrimitive (f z)) μ := by
    have hfint := hf.integrable p.q_one_lt.le
    apply hfint.norm.mono'
      (energy_limit_J_lipschitz.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    filter_upwards [] with z
    exact hJbound (f z)
  let S : α → ℝ := fun z => -PParabolic.Analysis.smoothTransitionPrimitive (w z)
  let Ss : ℕ → α → ℝ := fun j z => -PParabolic.Analysis.smoothTransitionPrimitive (ws j z)
  have hSint : Integrable S μ := by simpa [S] using (hJint w hw).neg
  have hSsint (j : ℕ) : Integrable (Ss j) μ := by
    simpa [Ss] using (hJint (ws j) (hws j)).neg
  have hJlim : Tendsto (fun j => eLpNorm
      (fun z => PParabolic.Analysis.smoothTransitionPrimitive (w z) - PParabolic.Analysis.smoothTransitionPrimitive (ws j z)) 1 μ)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hWone
      (fun _ => zero_le)
    intro j
    apply eLpNorm_mono_ae (((hJint w hw).sub (hJint (ws j) (hws j))).aestronglyMeasurable)
    filter_upwards [] with z
    have h := energy_limit_J_lipschitz.dist_le_mul (w z) (ws j z)
    simpa [dist_eq_norm, norm_sub_rev] using h
  have hSlim : Tendsto (fun j => eLpNorm (Ss j - S) 1 μ) atTop (𝓝 0) := by
    have heq (j : ℕ) :
        eLpNorm (Ss j - S) 1 μ = eLpNorm
          (fun z => PParabolic.Analysis.smoothTransitionPrimitive (w z) - PParabolic.Analysis.smoothTransitionPrimitive (ws j z)) 1 μ := by
      apply eLpNorm_congr_ae
      filter_upwards [] with z
      simp [Ss, S]
      abel_nf
    simpa only [heq] using hJlim
  have hfirst := PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_integral_inner_of_eLpNorm_one_sub
    μ Ss S θd hSsint hSint hθd hSlim

  let V : α → HilbertVec n := fun z => θ z •
    (deriv Real.smoothTransition (w z) • g z)
  let Vs : ℕ → α → HilbertVec n := fun j z => θ z •
    (deriv Real.smoothTransition (ws j z) • gs j z)
  have hVmem : MemLp V p.q μ := by
    exact hθtop.smul hBmem
  have hVsmem (j : ℕ) : MemLp (Vs j) p.q μ := by
    exact hθtop.smul (hB j)
  have hVlim : Tendsto (fun j => eLpNorm (Vs j - V) p.q μ) atTop (𝓝 0) := by
    have hscaled := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal Cθ) hBlim
      (Or.inr ENNReal.ofReal_ne_top)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using hscaled)
      (fun _ => zero_le)
    intro j
    change eLpNorm (Vs j - V) p.q μ ≤ ENNReal.ofReal Cθ *
      eLpNorm (fun x => deriv Real.smoothTransition (ws j x) • gs j x -
        deriv Real.smoothTransition (w x) • g x) p.q μ
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hVsmem j).sub hVmem).aestronglyMeasurable _ p.q
    filter_upwards [] with z
    have he : Vs j z - V z = θ z •
        (deriv Real.smoothTransition (ws j z) • gs j z -
          deriv Real.smoothTransition (w z) • g z) := by
      simp [Vs, V, smul_sub]
    change ‖Vs j z - V z‖ ≤ _
    rw [he, norm_smul]
    exact mul_le_mul_of_nonneg_right (hθbound z) (norm_nonneg _)
  have hpair := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_dual_inner_of_eLpNorm
    p hA hVmem
    (Eventually.of_forall fun j => ⟨hAs j, hVsmem j⟩) hAlim hVlim
  have hpairInt : Integrable (fun z => inner ℝ (A z) (V z)) μ :=
    PParabolic.Analysis.Internal.integrable_dual_inner p hA hVmem
  have hfirstTarget := hfirst.2.2
  have hsumlim : Tendsto (fun j =>
      (∫ z, inner ℝ (Ss j z) (θd z) ∂μ) +
        ∫ z, inner ℝ (As j z) (Vs j z) ∂μ)
      atTop (𝓝 ((∫ z, inner ℝ (S z) (θd z) ∂μ) +
        ∫ z, inner ℝ (A z) (V z) ∂μ)) := hfirstTarget.add hpair
  have hineq' : ∀ᶠ j : ℕ in atTop,
      (∫ z, inner ℝ (Ss j z) (θd z) ∂μ) +
        ∫ z, inner ℝ (As j z) (Vs j z) ∂μ ≤ 0 := by
    filter_upwards [hineq] with j hj
    simpa [Ss, Vs, real_inner_smul_right, smul_smul, mul_comm,
      mul_left_comm, mul_assoc] using hj
  have hle := isClosed_Iic.mem_of_tendsto hsumlim hineq'
  have htarget :
      (∫ z, -PParabolic.Analysis.smoothTransitionPrimitive (w z) * θd z ∂μ) +
        ∫ z, θ z * inner ℝ (A z)
          (deriv Real.smoothTransition (w z) • g z) ∂μ =
      (∫ z, inner ℝ (S z) (θd z) ∂μ) +
        ∫ z, inner ℝ (A z) (V z) ∂μ := by
    congr 1
    · apply integral_congr_ae
      filter_upwards [] with z
      simp [S]
      ring
    · apply integral_congr_ae
      filter_upwards [] with z
      simp [V, real_inner_smul_right, smul_smul, mul_assoc]
  rw [htarget]
  simpa using hle

private def energyLimitKernelRadius (j : ℕ) : {r : ℝ // 0 < r} :=
  ⟨1 / ((j : ℝ) + 1), by positivity⟩


private theorem energy_limit_kernel_radius_tendsto :
    Tendsto (fun j : ℕ => (energyLimitKernelRadius j).val) atTop (𝓝 0) := by
  simpa only [energyLimitKernelRadius, Subtype.coe_mk] using
    (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0))

/-- For a signed weak identity whose positive source is supported in a region where the
state is nonpositive on the cylinder, the nonlinear energy pairing is nonpositive
for every nonnegative smooth time test compactly supported in the time interval.
-/
theorem height_mass_energy_distribution
    {n : ℕ} (p : Exponent) (D : Set (Space n))
    (hDopen : IsOpen D) (hDbounded : Bornology.IsBounded D)
    (b T : ℝ) (hT : b < T)
    (w : Space n × ℝ → ℝ)
    (hw : MemLp w p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hwBound : MemLp w (∞ : ℝ≥0∞) (volume.restrict (D ×ˢ Ioo b T)))
    (g : Space n × ℝ → HilbertVec n)
    (hg : MemLp g p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hZT : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∃ s : FunctionSpaces.W10pFunction D p.q,
        (fun x => w (x,t)) =ᵐ[FunctionSpaces.spatialMeasure D]
          s.toW1pFunction.toFun ∧
        (fun x => g (x,t)) =ᵐ[FunctionSpaces.spatialMeasure D]
          fun x => HilbertVec.ofVec (s.toW1pFunction.grad x))
    (A : Space n × ℝ → HilbertVec n)
    (hA : MemLp A p.dual.q (volume.restrict (D ×ˢ Ioo b T)))
    (K : Set (Space n × ℝ)) (hKcompact : IsCompact K)
    (ν μ : Measure (D ×ˢ Ioi b))
    [IsLocallyFiniteMeasure ν] [Measure.Regular ν]
    [IsLocallyFiniteMeasure μ] [Measure.Regular μ]
    (hνsupport : ν.support ⊆ Subtype.val ⁻¹' K)
    (hidentity : ∀ f : Analysis.smoothTestSubmodule (D ×ˢ Ioo b T),
      Integrable (fun z =>
        -w z * Equation.LocalEnergy.Weak.testTimeDerivative f.val z +
          inner ℝ (A z) (Equation.LocalEnergy.Weak.testSpatialGradient f.val z))
        (volume.restrict (D ×ˢ Ioo b T)) ∧
      Integrable (fun z : D ×ˢ Ioi b => f.val z.val) ν ∧
      Integrable (fun z : D ×ˢ Ioi b => f.val z.val) μ ∧
      (∫ z in D ×ˢ Ioo b T,
        -w z * Equation.LocalEnergy.Weak.testTimeDerivative f.val z +
          inner ℝ (A z) (Equation.LocalEnergy.Weak.testSpatialGradient f.val z)) =
        (∫ z : D ×ˢ Ioi b, f.val z.val ∂ν) -
          ∫ z : D ×ˢ Ioi b, f.val z.val ∂μ)
    (O : Set (Space n × ℝ)) (hOopen : IsOpen O)
    (hKO : K ⊆ O) (hOU : O ⊆ D ×ˢ Ioi b)
    (hwO : ∀ z, z ∈ O ∩ (D ×ˢ Ioo b T) → w z ≤ 0)
    (θ : ℝ → ℝ) (hθsmooth : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hθcompact : HasCompactSupport θ)
    (hθsupport : tsupport θ ⊆ Ioo b T)
    (hθnonneg : ∀ t, 0 ≤ θ t) :
    (∫ z in D ×ˢ Ioo b T, -PParabolic.Analysis.smoothTransitionPrimitive (w z) * deriv θ z.2) +
      ∫ z in D ×ˢ Ioo b T, θ z.2 * inner ℝ (A z)
        (deriv Real.smoothTransition (w z) • g z) ≤ 0 := by
  classical
  by_cases hθne : (tsupport θ).Nonempty
  swap
  · have hθzero : θ = 0 := by
      funext t
      by_contra ht
      exact hθne ⟨t, subset_tsupport (f := θ) (Function.mem_support.mpr ht)⟩
    subst θ
    simp

  let Q : Set (Space n × ℝ) := D ×ˢ Ioo b T
  let μQ : Measure (Space n × ℝ) := volume.restrict Q
  let Qh (h : ℝ) : Set (Space n × ℝ) := D ×ˢ Ioo (b + h) (T - h)
  let Kh (h : ℝ) : Set (Space n × ℝ) :=
    {y | ∃ z ∈ K, ∃ s : ℝ, |s| ≤ h ∧ y = (z.1, z.2 + s)}
  let θQ : Space n × ℝ → ℝ := fun z => θ z.2
  let θdQ : Space n × ℝ → ℝ := fun z => deriv θ z.2
  have hQmeas : MeasurableSet Q := hDopen.measurableSet.prod measurableSet_Ioo
  have hQbounded : Bornology.IsBounded Q := hDbounded.prod (Metric.isBounded_Ioo b T)
  let : IsFiniteMeasure μQ := isFiniteMeasure_restrict.mpr hQbounded.measure_lt_top.ne
  have hμQ : (volume.prod volume).restrict Q = μQ := by
    rfl

  obtain ⟨lo, hi, hblo, hlohi, hhib, hθtight⟩ :=
    energy_limit_compact_time_support hθcompact hθsupport hθne
  let δθ := min (lo - b) (T - hi)
  have hδθ : 0 < δθ := by
    dsimp [δθ]
    exact lt_min (sub_pos.mpr hblo) (sub_pos.mpr hhib)

  obtain ⟨χ, hχsmooth, hχcompact, hχO, hχ01, hχnear⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hKcompact hOopen hKO
  obtain ⟨V, hVopen, hKV, hχV⟩ := (eventually_nhdsSet_iff_exists.mp hχnear)
  obtain ⟨δK, hδKpos, hδKV⟩ := hKcompact.exists_thickening_subset_open hVopen hKV
  obtain ⟨δO, hδOpos, hδOχ⟩ :=
    hχcompact.isCompact.exists_thickening_subset_open hOopen hχO
  let δ₀ := min δK (min δO (min δθ ((T - b) / 2)))
  have hδ₀ : 0 < δ₀ := by
    dsimp [δ₀]
    refine lt_min hδKpos ?_
    refine lt_min hδOpos ?_
    refine lt_min hδθ ?_
    linarith
  let δ := δ₀ / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδK : δ < δK := by
    dsimp [δ, δ₀]
    calc
      min δK (min δO (min δθ ((T - b) / 2))) / 2 <
          min δK (min δO (min δθ ((T - b) / 2))) := by linarith [hδ₀]
      _ ≤ δK := min_le_left _ _
  have hδO : δ < δO := by
    dsimp [δ, δ₀]
    calc
      min δK (min δO (min δθ ((T - b) / 2))) / 2 <
          min δK (min δO (min δθ ((T - b) / 2))) := by linarith [hδ₀]
      _ ≤ δO := (min_le_right _ _).trans (min_le_left _ _)
  have hδtime : δ < δθ := by
    dsimp [δ, δ₀]
    calc
      min δK (min δO (min δθ ((T - b) / 2))) / 2 <
          min δK (min δO (min δθ ((T - b) / 2))) := by linarith [hδ₀]
      _ ≤ δθ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδhorizon : δ < (T - b) / 2 := by
    dsimp [δ, δ₀]
    calc
      min δK (min δO (min δθ ((T - b) / 2))) / 2 <
          min δK (min δO (min δθ ((T - b) / 2))) := by linarith [hδ₀]
      _ ≤ (T - b) / 2 := by
        exact (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))

  let hseq : ℕ → ℝ := fun j => (energyLimitKernelRadius j).val
  have hseqpos (j : ℕ) : 0 < hseq j := (energyLimitKernelRadius j).property
  have hseqlim : Tendsto hseq atTop (𝓝 0) := energy_limit_kernel_radius_tendsto
  have hsmall : ∀ᶠ j : ℕ in atTop, hseq j < δ := hseqlim.eventually (gt_mem_nhds hδ)
  have hsmall_data (j : ℕ) (hj : hseq j < δ) :
      hseq j < δK ∧ hseq j < δO ∧ hseq j < δθ ∧ hseq j < (T - b) / 2 := by
    exact ⟨hj.trans hδK, hj.trans hδO, hj.trans hδtime, hj.trans hδhorizon⟩

  let κ : ℕ → ℝ → ℝ := fun j => FunctionSpaces.Internal.Evolution.timeKernel
    ⟨hseq j, hseqpos j⟩
  let wExt : Space n × ℝ → ℝ := Q.indicator w
  let gExt : Space n × ℝ → HilbertVec n := Q.indicator g
  let AExt : Space n × ℝ → HilbertVec n := Q.indicator A
  let ws : ℕ → Space n × ℝ → ℝ := fun j z =>
    ∫ s : ℝ, κ j s * wExt (z.1, z.2 - s)
  let gs : ℕ → Space n × ℝ → HilbertVec n := fun j z =>
    ∫ s : ℝ, κ j s • gExt (z.1, z.2 - s)
  let As : ℕ → Space n × ℝ → HilbertVec n := fun j z =>
    ∫ s : ℝ, κ j s • AExt (z.1, z.2 - s)
  let Hs : ℕ → Space n × ℝ → ℝ := fun j z =>
    ∫ s : ℝ, deriv (κ j) s * wExt (z.1, z.2 - s)

  have hwExt : MemLp wExt p.q (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (memLp_indicator_iff_restrict hQmeas.nullMeasurableSet).2 hw
  have hgExt : MemLp gExt p.q (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (memLp_indicator_iff_restrict hQmeas.nullMeasurableSet).2 hg
  have hAExt : MemLp AExt p.dual.q (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (memLp_indicator_iff_restrict hQmeas.nullMeasurableSet).2 hA
  have hwEss : eLpNormEssSup w μQ < (⊤ : ℝ≥0∞) := by
    simpa only [eLpNorm_exponent_top hwBound.aestronglyMeasurable] using hwBound.eLpNorm_lt_top
  obtain ⟨M₀, hM₀⟩ := (eLpNormEssSup_lt_top_iff_isBoundedUnder).mp hwEss
  have hwBoundQ' : ∀ᵐ z ∂μQ, ‖w z‖ ≤ (M₀ : ℝ) := by
    filter_upwards [hM₀] with z hz
    exact_mod_cast hz
  let M := max (M₀ : ℝ) 0
  have hM : 0 ≤ M := le_max_right _ _
  have hwBoundQ : ∀ᵐ z ∂μQ, ‖w z‖ ≤ M := by
    filter_upwards [hwBoundQ'] with z hz
    exact hz.trans (le_max_left _ _)
  have hwBoundAll : ∀ᵐ z ∂(volume.prod volume), ‖wExt z‖ ≤ M := by
    have hinside := (ae_restrict_iff' hQmeas).mp hwBoundQ
    filter_upwards [hinside] with z hz
    by_cases hzQ : z ∈ Q
    · simpa [wExt, hzQ] using (hz hzQ)
    · simp [wExt, hzQ, hM]

  have hκcont (j : ℕ) : Continuous (κ j) :=
    (FunctionSpaces.Internal.Evolution.contDiff_timeKernel ⟨hseq j, hseqpos j⟩).continuous
  have hκsmooth (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (κ j) :=
    FunctionSpaces.Internal.Evolution.contDiff_timeKernel ⟨hseq j, hseqpos j⟩
  have hκsupp (j : ℕ) : HasCompactSupport (κ j) :=
    FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel ⟨hseq j, hseqpos j⟩
  have hκnonneg (j : ℕ) (s : ℝ) : 0 ≤ κ j s :=
    FunctionSpaces.Internal.Evolution.timeKernel_nonneg ⟨hseq j, hseqpos j⟩ s
  have hκint (j : ℕ) : ∫ s : ℝ, κ j s = 1 :=
    FunctionSpaces.Internal.Evolution.integral_timeKernel ⟨hseq j, hseqpos j⟩
  have hκradius (j : ℕ) (s : ℝ) (hs : κ j s ≠ 0) : |s| ≤ hseq j := by
    have hm : s ∈ Function.support (κ j) := Function.mem_support.mpr hs
    have hm' : s ∈ Ioo (-hseq j) (hseq j) := by
      simpa [κ, FunctionSpaces.Internal.Evolution.support_timeKernel] using hm
    exact abs_le.mpr ⟨by linarith [hm'.1], by linarith [hm'.2]⟩
  have hκderivSmooth (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (deriv (κ j)) :=
    (contDiff_infty_iff_deriv.mp (hκsmooth j)).2
  have hκderivCont (j : ℕ) : Continuous (deriv (κ j)) :=
    (hκsmooth j).continuous_deriv (by simp)
  have hκderivSupp (j : ℕ) : HasCompactSupport (deriv (κ j)) := (hκsupp j).deriv
  have hκprops (j : ℕ) :
      (Continuous (κ j) ∧ HasCompactSupport (κ j) ∧ (∀ s, 0 ≤ κ j s) ∧
        (∫ s, κ j s) = 1) := ⟨hκcont j, hκsupp j, hκnonneg j, hκint j⟩

  have hWlimAll :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_time_convolution_sub
      (volume : Measure (Space n)) p hwExt (κ := κ) (r := hseq)
      hκcont hκsupp hκnonneg hκint hseqlim hκradius
  have hGlimAll :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_time_convolution_sub
      (volume : Measure (Space n)) p hgExt (κ := κ) (r := hseq)
      hκcont hκsupp hκnonneg hκint hseqlim hκradius
  have hAlimAll :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_time_convolution_sub
      (volume : Measure (Space n)) p.dual hAExt (κ := κ) (r := hseq)
      hκcont hκsupp hκnonneg hκint hseqlim hκradius

  have hwseq (j : ℕ) : MemLp (ws j) p.q μQ := by
    have hfull : MemLp (ws j) p.q (volume.prod volume) := by
      have h := (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution
        (volume : Measure (Space n)) p hwExt (hκcont j) (hκsupp j) (hκnonneg j) (hκint j)).1
      simpa [ws, wExt, κ, smul_eq_mul] using h
    have h := hfull.mono_measure (μ := volume.prod volume) (ν := μQ) (by
      rw [← hμQ]
      exact Measure.restrict_le_self)
    exact h
  have hgseq (j : ℕ) : MemLp (gs j) p.q μQ := by
    have hfull : MemLp (gs j) p.q (volume.prod volume) := by
      have h := (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution
        (volume : Measure (Space n)) p hgExt (hκcont j) (hκsupp j) (hκnonneg j) (hκint j)).1
      simpa [gs, gExt, κ] using h
    exact hfull.mono_measure (μ := volume.prod volume) (ν := μQ) (by
      rw [← hμQ]
      exact Measure.restrict_le_self)
  have hAseq (j : ℕ) : MemLp (As j) p.dual.q μQ := by
    have hfull : MemLp (As j) p.dual.q (volume.prod volume) := by
      have h := (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution
        (volume : Measure (Space n)) p.dual hAExt (hκcont j) (hκsupp j) (hκnonneg j) (hκint j)).1
      simpa [As, AExt, κ] using h
    exact hfull.mono_measure (μ := volume.prod volume) (ν := μQ) (by
      rw [← hμQ]
      exact Measure.restrict_le_self)

  have hwseqtop (j : ℕ) : MemLp (ws j) ∞ μQ := by
    have hfull := (PParabolic.Regularity.Internal.LocalEnergy.Weak.joint_time_convolution_bound
      (volume : Measure (Space n)) hwExt.aestronglyMeasurable hwBoundAll (hκcont j) (hκsupp j)).2.2
    exact hfull.mono_measure (μ := volume.prod volume) (ν := μQ) (by
      rw [← hμQ]
      exact Measure.restrict_le_self)
  have hHseqtop (j : ℕ) : MemLp (Hs j) ∞ μQ := by
    have hfull := (PParabolic.Regularity.Internal.LocalEnergy.Weak.joint_time_convolution_bound
      (volume : Measure (Space n)) hwExt.aestronglyMeasurable hwBoundAll (hκderivCont j) (hκderivSupp j)).2.2
    exact hfull.mono_measure (μ := volume.prod volume) (ν := μQ) (by
      rw [← hμQ]
      exact Measure.restrict_le_self)

  have hWlim : Tendsto (fun j => eLpNorm (ws j - w) p.q μQ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hWlimAll
      (fun _ => zero_le)
    intro j
    rw [← hμQ]
    have hext : wExt =ᵐ[(volume.prod volume).restrict Q] w := by
      filter_upwards [ae_restrict_mem hQmeas] with z hz
      simp [wExt, hz]
    have hrfl : ws j =ᵐ[(volume.prod volume).restrict Q] ws j := EventuallyEq.rfl
    calc
      eLpNorm (fun z => ws j z - w z) p.q ((volume.prod volume).restrict Q) =
          eLpNorm (fun z => ws j z - wExt z) p.q ((volume.prod volume).restrict Q) :=
        eLpNorm_congr_ae (hrfl.sub hext.symm)
      _ ≤ eLpNorm (fun z => ws j z - wExt z) p.q (volume.prod volume) :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = eLpNorm (fun z => (∫ s, κ j s • wExt (z.1,z.2-s)) - wExt z)
          p.q (volume.prod volume) := by congr 1
  have hGlim : Tendsto (fun j => eLpNorm (gs j - g) p.q μQ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGlimAll
      (fun _ => zero_le)
    intro j
    rw [← hμQ]
    have hext : gExt =ᵐ[(volume.prod volume).restrict Q] g := by
      filter_upwards [ae_restrict_mem hQmeas] with z hz
      simp [gExt, hz]
    calc
      eLpNorm (fun z => gs j z - g z) p.q ((volume.prod volume).restrict Q) =
          eLpNorm (fun z => gs j z - gExt z) p.q ((volume.prod volume).restrict Q) :=
        eLpNorm_congr_ae (EventuallyEq.rfl.sub hext.symm)
      _ ≤ eLpNorm (fun z => gs j z - gExt z) p.q (volume.prod volume) :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = eLpNorm (fun z => (∫ s, κ j s • gExt (z.1,z.2-s)) - gExt z)
          p.q (volume.prod volume) := by congr 1
  have hAlim : Tendsto (fun j => eLpNorm (As j - A) p.dual.q μQ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hAlimAll
      (fun _ => zero_le)
    intro j
    rw [← hμQ]
    have hext : AExt =ᵐ[(volume.prod volume).restrict Q] A := by
      filter_upwards [ae_restrict_mem hQmeas] with z hz
      simp [AExt, hz]
    calc
      eLpNorm (fun z => As j z - A z) p.dual.q ((volume.prod volume).restrict Q) =
          eLpNorm (fun z => As j z - AExt z) p.dual.q ((volume.prod volume).restrict Q) :=
        eLpNorm_congr_ae (EventuallyEq.rfl.sub hext.symm)
      _ ≤ eLpNorm (fun z => As j z - AExt z) p.dual.q (volume.prod volume) :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = eLpNorm (fun z => (∫ s, κ j s • AExt (z.1,z.2-s)) - AExt z)
          p.dual.q (volume.prod volume) := by congr 1

  have hχ01' (z : Space n × ℝ) : 0 ≤ χ z ∧ χ z ≤ 1 := by
    simpa only [Set.mem_Icc] using hχ01 z
  have hχsupport : tsupport χ ⊆ O := hχO
  have hχnearJ (j : ℕ) (hj : hseq j < δK) : Kh (hseq j) ⊆ interior (χ ⁻¹' {1}) := by
    intro y hy
    obtain ⟨z, hzK, s, hs, rfl⟩ := hy
    have hyThick : (z.1, z.2 + s) ∈ Metric.thickening δK K := by
      rw [Metric.mem_thickening_iff]
      refine ⟨z, hzK, ?_⟩
      rw [dist_prod_same_left, Real.dist_eq]
      calc
        |z.2 + s - z.2| = |s| := by congr 1; ring
        _ ≤ hseq j := hs
        _ < δK := hj
    have hthickSubset : Metric.thickening δK K ⊆ χ ⁻¹' {1} := by
      intro y hy
      exact hχV y (hδKV hy)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [Metric.isOpen_thickening.mem_nhds hyThick] with y hy
    exact hχV y (hδKV hy)

  have hcut (j : ℕ) (hj : hseq j < δO) :
      ∀ᵐ z ∂volume.restrict (Qh (hseq j)), z ∈ tsupport χ → ws j z ≤ 0 := by
    filter_upwards [] with z hzχ
    apply integral_nonpos_of_ae
    filter_upwards [] with s
    by_cases hsκ : κ j s = 0
    · simp [hsκ]
    · have hsrad : |s| ≤ hseq j := hκradius j s hsκ
      have hyThick : (z.1, z.2 - s) ∈ Metric.thickening δO (tsupport χ) := by
        rw [Metric.mem_thickening_iff]
        refine ⟨z, hzχ, ?_⟩
        rw [dist_prod_same_left, Real.dist_eq]
        calc
          |z.2 - s - z.2| = |s| := by
            rw [show z.2 - s - z.2 = -s by ring, abs_neg]
          _ ≤ hseq j := hsrad
          _ < δO := hj
      have hyO : (z.1, z.2 - s) ∈ O := hδOχ hyThick
      have hval : wExt (z.1, z.2 - s) ≤ 0 := by
        by_cases hyQ : (z.1, z.2 - s) ∈ Q
        · change Q.indicator w (z.1, z.2 - s) ≤ 0
          rw [Set.indicator_of_mem hyQ]
          exact hwO _ ⟨hyO, by simpa [Q] using hyQ⟩
        · simp [wExt, Set.indicator_of_notMem hyQ]
      exact mul_nonpos_of_nonneg_of_nonpos (hκnonneg j s) hval

  have hthetaBoundBase : ∃ C : ℝ, ∀ t, ‖θ t‖ ≤ C :=
    hθcompact.exists_bound_of_continuous hθsmooth.continuous
  obtain ⟨C₀, hC₀⟩ := hthetaBoundBase
  let Cθ := max C₀ 0
  have hCθbound : ∀ z, ‖θQ z‖ ≤ Cθ := by
    intro z
    exact (hC₀ z.2).trans (le_max_left _ _)
  have hθtop : MemLp θQ ∞ μQ := by
    apply memLp_top_of_bound ((hθsmooth.continuous.comp continuous_snd).aestronglyMeasurable) Cθ
    filter_upwards [] with z
    exact hCθbound z
  have hθdcont : Continuous (deriv θ) := hθsmooth.continuous_deriv (by simp)
  have hθdBoundBase : ∃ C : ℝ, ∀ t, ‖deriv θ t‖ ≤ C :=
    (hθcompact.deriv).exists_bound_of_continuous hθdcont
  obtain ⟨Cθd₀, hCθd₀⟩ := hθdBoundBase
  let Cθd := max Cθd₀ 0
  have hθdtop : MemLp θdQ ∞ μQ := by
    apply memLp_top_of_bound ((hθdcont.comp continuous_snd).aestronglyMeasurable) Cθd
    filter_upwards [] with z
    exact (hCθd₀ z.2).trans (le_max_left _ _)

  have hconvSlices (j : ℕ) :
      ∀ t, ∃ s : FunctionSpaces.W10pFunction D p.q,
        (fun x => ws j (x,t)) =ᵐ[FunctionSpaces.spatialMeasure D]
          s.toW1pFunction.toFun ∧
        (fun x => gs j (x,t)) =ᵐ[FunctionSpaces.spatialMeasure D]
          fun x => HilbertVec.ofVec (s.toW1pFunction.grad x) := by
    exact PParabolic.FunctionSpaces.Evolution.exists_common_sobolev_slice_at_each_time_of_time_convolution p hDopen w g hw hg hZT
      (hseq j) (hseqpos j)

  have hQhmeas (j : ℕ) : MeasurableSet (Qh (hseq j)) :=
    hDopen.measurableSet.prod measurableSet_Ioo
  have hQhsub (j : ℕ) : Qh (hseq j) ⊆ Q := by
    intro z hz
    rcases hz.2 with ⟨hl, hr⟩
    change z.1 ∈ D ∧ z.2 ∈ Ioo b T
    refine ⟨hz.1, ?_⟩
    constructor <;> linarith [hl, hr, hseqpos j]

  have hwsOn (j : ℕ) : MemLp (ws j) p.q (volume.restrict (Qh (hseq j))) := by
    exact (hwseq j).mono_measure (Measure.restrict_mono (hQhsub j) le_rfl)
  have hgsOn (j : ℕ) : MemLp (gs j) p.q (volume.restrict (Qh (hseq j))) := by
    exact (hgseq j).mono_measure (Measure.restrict_mono (hQhsub j) le_rfl)
  have hAsOn (j : ℕ) : MemLp (As j) p.dual.q (volume.restrict (Qh (hseq j))) := by
    exact (hAseq j).mono_measure (Measure.restrict_mono (hQhsub j) le_rfl)
  have hwtopOn (j : ℕ) : MemLp (ws j) ∞ (volume.restrict (Qh (hseq j))) := by
    exact (hwseqtop j).mono_measure (Measure.restrict_mono (hQhsub j) le_rfl)
  have hHtopOn (j : ℕ) : MemLp (Hs j) ∞ (volume.restrict (Qh (hseq j))) := by
    exact (hHseqtop j).mono_measure (Measure.restrict_mono (hQhsub j) le_rfl)

  have hderiv (j : ℕ) :
      ∀ᵐ x ∂FunctionSpaces.spatialMeasure D,
        (∀ t ∈ Ioo (b + hseq j) (T - hseq j),
          HasDerivAt (fun s => ws j (x,s)) (Hs j (x,t)) t) ∧
        ContinuousOn (fun t => Hs j (x,t)) (Ioo (b + hseq j) (T - hseq j)) := by
    have hsections := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_memLp_time_fibers
      (volume : Measure (Space n)) p hwExt
    have hsectionsD : ∀ᵐ x ∂FunctionSpaces.spatialMeasure D,
        MemLp (fun t : ℝ => wExt (x,t)) p.q volume := by
      have hsectionsV : ∀ᵐ x ∂(volume : Measure (Space n)),
          MemLp (fun t : ℝ => wExt (x,t)) p.q volume := hsections
      simpa [FunctionSpaces.spatialMeasure] using
        hsectionsV.filter_mono (ae_mono Measure.restrict_le_self)
    filter_upwards [hsectionsD] with x hx
    have hfiberLoc : LocallyIntegrable (fun t : ℝ => wExt (x,t)) :=
      hx.locallyIntegrable p.q_one_lt.le
    have hconvSmooth : ContDiff ℝ (⊤ : ℕ∞)
        (fun t => Hs j (x,t)) := by
      change ContDiff ℝ (⊤ : ℕ∞)
        ((deriv (κ j) ⋆[ContinuousLinearMap.lsmul ℝ (E := ℝ) ℝ, volume]
          (fun t => wExt (x,t))))
      exact (hκderivSupp j).contDiff_convolution_left
        (ContinuousLinearMap.lsmul ℝ (E := ℝ) ℝ) (hκderivSmooth j) hfiberLoc
    refine ⟨?_, hconvSmooth.continuous.continuousOn⟩
    intro t ht
    have hder := FunctionSpaces.Internal.Evolution.hasDerivAt_timeSmoothing
      ⟨hseq j, hseqpos j⟩ hfiberLoc t
    have hwsEq : (fun s => ws j (x,s)) =
        FunctionSpaces.Internal.Evolution.timeSmoothing ⟨hseq j, hseqpos j⟩
          (fun s => wExt (x,s)) := by
      funext s
      rfl
    rw [hwsEq]
    have hval : (deriv (FunctionSpaces.Internal.Evolution.timeKernel
        ⟨hseq j, hseqpos j⟩) ⋆[ContinuousLinearMap.lsmul ℝ (E := ℝ) ℝ, volume]
        (fun s => wExt (x,s))) t = Hs j (x,t) := by
      simp [Hs, κ, wExt, convolution, smul_eq_mul]
    rw [← hval]
    exact hder

  have hineq : ∀ᶠ j : ℕ in atTop,
      (∫ z, -PParabolic.Analysis.smoothTransitionPrimitive (ws j z) * θdQ z ∂μQ) +
        ∫ z, θQ z * inner ℝ (As j z)
          (deriv Real.smoothTransition (ws j z) • gs j z) ∂μQ ≤ 0 := by
    filter_upwards [hsmall] with j hjδ
    obtain ⟨hjK, hjO, hjθ, hjhalf⟩ := hsmall_data j hjδ
    have hjrange : hseq j ∈ Ioo 0 ((T - b) / 2) := ⟨hseqpos j, hjhalf⟩
    have hjχ : Kh (hseq j) ⊆ interior (χ ⁻¹' {1}) := hχnearJ j hjK
    have hjθsupport : tsupport θ ⊆ Ioo (b + hseq j) (T - hseq j) := by
      intro t ht
      constructor
      · have htlo := (hθtight ht).1
        have hmargin : hseq j < lo - b := hjθ.trans_le (min_le_left _ _)
        linarith
      · have hthi := (hθtight ht).2
        have hmargin : hseq j < T - hi := hjθ.trans_le (min_le_right _ _)
        linarith
    have hshift :
        ∀ f : Analysis.smoothTestSubmodule
            (spaceTimeCylinder D (b + hseq j) (T - hseq j)),
          (∀ z, 0 ≤ f.val z) → Disjoint (tsupport f.val) (Kh (hseq j)) →
          (∫ z in Qh (hseq j), Hs j z * f.val z) +
            ∫ z in Qh (hseq j),
              inner ℝ (As j z) (Equation.LocalEnergy.Weak.testSpatialGradient f.val z) ≤ 0 := by
      intro f hf hsep
      have hsign := PParabolic.Equation.LocalEnergy.Weak.weak_pairing_nonpos_of_separated_support p D hDopen hDbounded b T hT w hw
        hwBound A hA K hKcompact (hKO.trans hOU) ν μ hνsupport hidentity hjrange f hf
        (Set.disjoint_iff_inter_eq_empty.mp hsep)
      have hQhjBounded : Bornology.IsBounded (Qh (hseq j)) :=
        hDbounded.prod (Metric.isBounded_Ioo (b + hseq j) (T - hseq j))
      let : IsFiniteMeasure (volume.restrict (Qh (hseq j))) :=
        isFiniteMeasure_restrict.mpr hQhjBounded.measure_lt_top.ne
      have hfTop : MemLp f.val ∞ (volume.restrict (Qh (hseq j))) := by
        have hfull : MemLp f.val ∞ (volume : Measure (Space n × ℝ)) :=
          f.property.1.continuous.memLp_of_hasCompactSupport f.property.2.1
        exact hfull.mono_measure Measure.restrict_le_self
      have hHsInt : Integrable (Hs j) (volume.restrict (Qh (hseq j))) :=
        memLp_one_iff_integrable.mp ((hHtopOn j).mono_exponent (by norm_num))
      have hHfInt : Integrable (fun z => Hs j z * f.val z)
          (volume.restrict (Qh (hseq j))) := by
        have htemp : Integrable ((fun z => f.val z) * Hs j)
            (volume.restrict (Qh (hseq j))) := hHsInt.mul_of_top_right hfTop
        have heq : ((fun z => f.val z) * Hs j) =ᵐ[volume.restrict (Qh (hseq j))]
            (fun z => Hs j z * f.val z) :=
          Eventually.of_forall fun z => mul_comm _ _
        exact htemp.congr heq
      have hgrad : MemLp (Equation.LocalEnergy.Weak.testSpatialGradient f.val)
          p.q (volume.restrict (Qh (hseq j))) := by
        have hfull := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient
          f.property.1 f.property.2.1 p.q (volume : Measure (Space n × ℝ))
        exact hfull.mono_measure Measure.restrict_le_self
      have hpairInt : Integrable (fun z => inner ℝ (As j z)
          (Equation.LocalEnergy.Weak.testSpatialGradient f.val z))
          (volume.restrict (Qh (hseq j))) :=
        PParabolic.Analysis.Internal.integrable_dual_inner p (hAsOn j) hgrad
      have hsum := integral_add hHfInt hpairInt
      have hsign' :
          (∫ z in Qh (hseq j), Hs j z * f.val z +
            inner ℝ (As j z) (Equation.LocalEnergy.Weak.testSpatialGradient f.val z)) ≤ 0 := by
        simpa [Qh, Hs, As, wExt, AExt, κ, PParabolic.spaceTimeCylinder] using hsign
      rw [hsum] at hsign'
      exact hsign'
    have hH4 := PParabolic.Equation.LocalEnergy.Weak.height_mass_nonlinear_cutoff_test p D hDopen hDbounded
      b T (hseq j) (hseqpos j) hjhalf (ws j) (gs j) (As j) (Hs j)
      (by simpa [Qh] using hwsOn j) (by simpa [Qh] using hgsOn j)
      (by simpa [Qh] using hAsOn j) (by simpa [Qh] using hwtopOn j)
      (by simpa [Qh] using hHtopOn j)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact hconvSlices j t)
      (hderiv j) (Kh (hseq j)) hshift χ hχsmooth hχcompact hχ01' hjχ
      (hcut j hjO) θ hθsmooth hθcompact hjθsupport hθnonneg
    have hfirstEq :
        (∫ z in Q, -PParabolic.Analysis.smoothTransitionPrimitive (ws j z) * θdQ z) =
          ∫ z in Qh (hseq j), -PParabolic.Analysis.smoothTransitionPrimitive (ws j z) * θdQ z := by
      rw [← integral_indicator hQmeas, ← integral_indicator (hQhmeas j)]
      apply integral_congr_ae
      filter_upwards [] with z
      by_cases hz : z ∈ Qh (hseq j)
      · simp [hz, hQhsub j hz]
      · by_cases hq : z ∈ Q
        · have ht : z.2 ∉ tsupport θ := by
            intro ht
            have := hjθsupport ht
            exact hz ⟨hq.1, ⟨this.1, this.2⟩⟩
          simp [hz, hq, θdQ, deriv_of_notMem_tsupport ht]
        · simp [hz, hq]
    have hsecondEq :
        (∫ z in Q, θQ z * inner ℝ (As j z)
          (deriv Real.smoothTransition (ws j z) • gs j z)) =
          ∫ z in Qh (hseq j), θQ z * inner ℝ (As j z)
          (deriv Real.smoothTransition (ws j z) • gs j z) := by
      rw [← integral_indicator hQmeas, ← integral_indicator (hQhmeas j)]
      apply integral_congr_ae
      filter_upwards [] with z
      by_cases hz : z ∈ Qh (hseq j)
      · simp [hz, hQhsub j hz]
      · by_cases hq : z ∈ Q
        · have ht : z.2 ∉ tsupport θ := by
            intro ht
            have := hjθsupport ht
            exact hz ⟨hq.1, ⟨this.1, this.2⟩⟩
          simp [hz, hq, θQ, image_eq_zero_of_notMem_tsupport ht]
        · simp [hz, hq]
    rw [hfirstEq, hsecondEq]
    simpa [θQ, θdQ] using hH4

  exact energy_limit_pass_to_limit p w g A ws gs As hw hg hA hwseq hgseq hAseq
    hWlim hGlim hAlim hwBound hwseqtop θQ θdQ hθdtop hθtop Cθ hCθbound hineq

end PParabolic.Equation.LocalEnergy.Weak
