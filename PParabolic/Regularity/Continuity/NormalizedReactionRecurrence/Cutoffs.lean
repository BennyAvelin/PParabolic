/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.PerronLegacy.CutoffPair
public import PParabolic.Equation.Scaling.Tests
import PParabolic.Regularity.Continuity.BackwardTruncationCutoffs
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity

public section
noncomputable section
open Set MeasureTheory
open Wiener.LocalEnergy
open Wiener.LocalEnergy.Weak
open scoped NNReal
namespace Wiener.Resolutivity.Regularity

/-- Time dilation preserves the spatial cutoff data and multiplies the
time-derivative bound by the inverse dilation. -/
private theorem dr810_time_rescale_core {n : ℕ} {ζ : PParabolic.Space n × ℝ → ℝ}
    (hζsmooth : ContDiff ℝ (⊤ : ℕ∞) ζ)
    {Llip : ℝ≥0} (hζlip : LipschitzWith Llip ζ)
    (hζcompact : HasCompactSupport ζ)
    (hζrange : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1)
    {S : Set (PParabolic.Space n)}
    (hζsupport : ∀ t, tsupport (fun x => ζ (x,t)) ⊆ S)
    {C Ltime : ℝ}
    (hζgrad : ∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ C)
    (hζtime : ∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ Ltime)
    (θ : ℝ) (hθ : 0 < θ) :
    let ζθ : PParabolic.Space n × ℝ → ℝ := fun z => ζ (z.1,z.2/θ)
    ContDiff ℝ (⊤ : ℕ∞) ζθ ∧
      LipschitzWith (Llip * max 1 ‖θ⁻¹‖₊) ζθ ∧
      HasCompactSupport ζθ ∧
      (∀ z, 0 ≤ ζθ z ∧ ζθ z ≤ 1) ∧
      (∀ t, tsupport (fun x => ζθ (x,t)) ⊆ S) ∧
      (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζθ z‖ ≤ C) ∧
      (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζθ z| ≤ Ltime/θ) := by
  let ζθ : PParabolic.Space n × ℝ → ℝ := fun z => ζ (z.1,z.2/θ)
  let H := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph (0 : PParabolic.Space n) 0
    (by norm_num : (0:ℝ) < 1) hθ
  have hcomp : ζθ = ζ ∘ ⇑H.symm := by
    funext z
    simp [ζθ,H,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph_symm_apply]
  have hpre : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : PParabolic.Space n × ℝ => (z.1,z.2/θ)) := by
    fun_prop
  have hζθsmooth : ContDiff ℝ (⊤ : ℕ∞) ζθ := by
    change ContDiff ℝ (⊤ : ℕ∞) (ζ ∘ fun z : PParabolic.Space n × ℝ => (z.1,z.2/θ))
    exact hζsmooth.comp hpre
  have htimeLip : LipschitzWith ‖θ⁻¹‖₊ (fun t : ℝ => θ⁻¹ • t) :=
    lipschitzWith_smul (θ⁻¹ : ℝ)
  have htimeLip' : LipschitzWith ‖θ⁻¹‖₊
      (fun z : PParabolic.Space n × ℝ => θ⁻¹ • z.2) := by
    simpa only [Function.comp_def, mul_one] using
      htimeLip.comp (LipschitzWith.prod_snd :
        LipschitzWith 1 (Prod.snd : PParabolic.Space n × ℝ → ℝ))
  have hmap : LipschitzWith (max 1 ‖θ⁻¹‖₊)
      (fun z : PParabolic.Space n × ℝ => (z.1,θ⁻¹ • z.2)) :=
    LipschitzWith.prodMk LipschitzWith.prod_fst htimeLip'
  have hζθlip : LipschitzWith (Llip * max 1 ‖θ⁻¹‖₊) ζθ := by
    have h := hζlip.comp hmap
    simpa [ζθ,Function.comp_def,div_eq_mul_inv,smul_eq_mul,mul_comm] using h
  have hζθcompact : HasCompactSupport ζθ := by
    rw [hcomp]
    exact hζcompact.comp_homeomorph H.symm
  have hζθrange : ∀ z, 0 ≤ ζθ z ∧ ζθ z ≤ 1 := by
    intro z
    exact hζrange (z.1,z.2/θ)
  have hζθsupport : ∀ t, tsupport (fun x => ζθ (x,t)) ⊆ S := by
    intro t
    exact hζsupport (t/θ)
  have hpush : PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0 : PParabolic.Space n) 0 1 θ ζ = ζθ := by
    funext z
    simp [PParabolic.Equation.LocalEnergy.Scaling.pushedTest,ζθ]
  have hζθgrad : ∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζθ z‖ ≤ C := by
    intro z
    have hgradEq : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζθ z =
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ (z.1,z.2/θ) := by
      rw [← hpush,PParabolic.Equation.Internal.LocalEnergy.Scaling.testSpatialGradient_pushedTest
        (0 : PParabolic.Space n) 0 1 θ hζsmooth z]
      simp
    rw [hgradEq]
    exact hζgrad (z.1,z.2/θ)
  have hζθtime : ∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζθ z| ≤ Ltime/θ := by
    intro z
    have htimeEq : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζθ z =
        θ⁻¹ * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ (z.1,z.2/θ) := by
      rw [← hpush,PParabolic.Equation.Internal.LocalEnergy.Scaling.testTimeDerivative_pushedTest
        (0 : PParabolic.Space n) 0 1 θ hζsmooth z]
      simp
    rw [htimeEq,abs_mul,abs_of_pos (inv_pos.mpr hθ)]
    calc
      θ⁻¹ * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ (z.1,z.2/θ)| ≤ θ⁻¹ * Ltime :=
        mul_le_mul_of_nonneg_left (hζtime (z.1,z.2/θ)) (inv_pos.mpr hθ).le
      _ = Ltime/θ := by ring
  exact ⟨hζθsmooth,hζθlip,hζθcompact,hζθrange,
    hζθsupport,hζθgrad,hζθtime⟩

/-- A time cutoff that vanishes below `-w` still vanishes below the
theta-scaled endpoint after time dilation. -/
private theorem dr810_time_rescale {n : ℕ} {ζ : PParabolic.Space n × ℝ → ℝ}
    (hζsmooth : ContDiff ℝ (⊤ : ℕ∞) ζ)
    {Llip : ℝ≥0} (hζlip : LipschitzWith Llip ζ)
    (hζcompact : HasCompactSupport ζ)
    (hζrange : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1)
    {w : ℝ}
    (hζbottom : ∀ x t, t ≤ -w → ζ (x,t) = 0)
    {S : Set (PParabolic.Space n)}
    (hζsupport : ∀ t, tsupport (fun x => ζ (x,t)) ⊆ S)
    {C Ltime : ℝ}
    (hζgrad : ∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ C)
    (hζtime : ∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ Ltime)
    (θ : ℝ) (hθ : 0 < θ) :
    let ζθ : PParabolic.Space n × ℝ → ℝ := fun z => ζ (z.1,z.2/θ)
    ContDiff ℝ (⊤ : ℕ∞) ζθ ∧
      LipschitzWith (Llip * max 1 ‖θ⁻¹‖₊) ζθ ∧
      HasCompactSupport ζθ ∧
      (∀ z, 0 ≤ ζθ z ∧ ζθ z ≤ 1) ∧
      (∀ x t, t ≤ -θ*w → ζθ (x,t) = 0) ∧
      (∀ t, tsupport (fun x => ζθ (x,t)) ⊆ S) ∧
      (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζθ z‖ ≤ C) ∧
      (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζθ z| ≤ Ltime/θ) := by
  let ζθ : PParabolic.Space n × ℝ → ℝ := fun z => ζ (z.1,z.2/θ)
  have hcore := dr810_time_rescale_core hζsmooth hζlip hζcompact hζrange
    hζsupport hζgrad hζtime θ hθ
  rcases hcore with ⟨hsm,hLip,hcompact,hRange,hSupport,hGrad,hTime⟩
  have hbottom : ∀ x t, t ≤ -θ*w → ζθ (x,t) = 0 := by
    intro x t ht
    apply hζbottom x (t/θ)
    exact (div_le_iff₀ hθ).2 (by nlinarith [ht])
  exact ⟨hsm,hLip,hcompact,hRange,hbottom,hSupport,hGrad,hTime⟩

private theorem dr810_spatial_ramp_support {n : ℕ} (x₀ : PParabolic.Space n)
    {R' R'' : ℝ} (hRR : R' < R'') :
    Function.support (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'') ⊆
      Metric.ball x₀ R'' := by
  intro x hx
  rw [Metric.mem_ball]
  by_contra hnot
  have hnum : R''-dist x x₀ ≤ 0 := by linarith
  have harg : (R''-dist x x₀)/(R''-R') ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hnum (sub_nonneg.mpr hRR.le)
  have hzero : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp
      ((R''-dist x x₀)/(R''-R')) = 0 := by
    simp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp]
    rw [min_eq_left (harg.trans (by norm_num : (0:ℝ)≤1))]
    exact max_eq_left harg
  exact hx (by simpa [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp] using hzero)

private theorem dr810_spatial_ramp_compact_support {n : ℕ} (x₀ : PParabolic.Space n)
    {R' R'' : ℝ} (hRR : R' < R'') :
    HasCompactSupport (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'') := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ R'')
  intro x hx
  exact Metric.ball_subset_closedBall (dr810_spatial_ramp_support x₀ hRR hx)

private theorem dr810_smooth_spatial_support {n : ℕ} (p : PParabolic.Exponent)
    {f : PParabolic.Space n → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (x₀ : PParabolic.Space n) {R : ℝ}
    (hfs : Function.support f ⊆ Metric.ball x₀ R) :
    Function.support (PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ f) ⊆
      Metric.ball x₀ (R+δ.val) := by
  have hmem : MemLp f p.q volume := hf.memLp_of_hasCompactSupport hc
  intro x hx
  obtain ⟨z,hkernel,y,hy,hadd⟩ := support_convolution_subset
    (L := ContinuousLinearMap.lsmul ℝ ℝ) hx
  change PParabolic.Analysis.Internal.SpatialLpMollification.kernel n δ z ≠ 0 at hkernel
  rw [Metric.mem_ball]
  rw [← hadd]
  calc
    dist (z+y) x₀ ≤ dist (z+y) y + dist y x₀ := dist_triangle _ _ _
    _ = dist z 0 + dist y x₀ := by
      have heq : dist (z+y) y = dist z 0 := by
        simpa only [zero_add] using (dist_add_right z 0 y)
      rw [heq]
    _ < δ.val+R := by
      have hz : dist z 0 ≤ δ.val := by
        simpa only [dist_zero_right] using
          (PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero δ hkernel)
      exact add_lt_add_of_le_of_lt hz (Metric.mem_ball.mp (hfs hy))
    _ = R+δ.val := by ring

private theorem dr810_smooth_cutoff_spatial_support {n : ℕ} (p : PParabolic.Exponent)
    (x₀ : PParabolic.Space n) (R' R'' : ℝ) (hRR : R' < R'')
    (δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    Function.support
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial x₀ R' R'' δ) ⊆
      Metric.ball x₀ (R''+δ.val) := by
  have hf : Continuous (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'') := by
    unfold PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp
    fun_prop
  have hc := dr810_spatial_ramp_compact_support x₀ hRR
  have hs := dr810_spatial_ramp_support x₀ hRR
  have hsup := dr810_smooth_spatial_support p hf hc δ x₀ hs
  change Function.support (PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'')) ⊆ _
  exact hsup

private theorem dr810_zeta_slice_margin {n : ℕ} (p : PParabolic.Exponent)
    (x₀ : PParabolic.Space n) (r : ℝ) (_hr : 0 < r) (j : ℕ)
    (δx : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (δt : {r : ℝ // 0 < r})
    (hinner : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j <
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j)
    (hδ : δx.val = PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta r j/128) :
    ∀ t, tsupport (fun x => PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff
        p r x₀ 0 j δx δt (x,t)) ⊆
      Metric.closedBall x₀
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j -
          15*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta r j/128) := by
  intro t
  have hsp := dr810_smooth_cutoff_spatial_support p x₀
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j)
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j) hinner δx
  have hsupp : Function.support (fun x => PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff
      p r x₀ 0 j δx δt (x,t)) ⊆
      Metric.ball x₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j + δx.val) := by
    intro x hx
    have hval : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial x₀
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j)
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j) δx x ≠ 0 := by
      change PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff
        p r x₀ 0 j δx δt (x,t) ≠ 0 at hx
      unfold PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffPair at hx
      change PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest _ _ (x,t) ≠ 0 at hx
      unfold PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest at hx
      exact (mul_ne_zero_iff.mp hx).1
    exact hsp hval
  have heq : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j + δx.val =
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j -
        15*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta r j/128 := by
    simp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius,
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius,
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta]
    rw [hδ]
    simp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta,
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius,
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius]
    ring
  rw [heq] at hsupp
  exact closure_minimal (hsupp.trans Metric.ball_subset_closedBall)
    Metric.isClosed_closedBall

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr810_scaled_radius_pos (j : ℕ) :
    0 < (4+4*(1/2:ℝ)^j) /
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j := by
  have hnum : 0 < 4+4*(1/2:ℝ)^j := by positivity
  have hden : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j :=
    lt_of_lt_of_le (by norm_num) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds j).1
  exact div_pos hnum hden

/-- Rescale the time coordinate of the cutoff pair by `theta / 8^p`. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr810_step2_scaled_cutoffs {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (_hp1 : 1 < p.val) (_hp2 : p.val < 2)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (1/2:ℝ) 1) (j : ℕ) :
    let a : ℝ := (1/2:ℝ)^j
    let rj : ℝ := 4+4*a
    let rnext : ℝ := 4+2*a
    let qj := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j
    let R : ℝ := rj/qj
    let T : ℝ := θ/(8:ℝ)^p.val
    let hR : 0 < R := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr810_scaled_radius_pos j
    let δx := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius R hR j
    let δt := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p R hR j
    let η₀ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff (n := n) p R 0 0 j δx δt
    let ζ₀ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff (n := n) p R 0 0 j δx δt
    let η : PParabolic.Space n × ℝ → ℝ := fun z => η₀ (z.1,z.2/T)
    let ζ : PParabolic.Space n × ℝ → ℝ := fun z => ζ₀ (z.1,z.2/T)
    let Cn : ℝ := 64*(n:ℝ)
    let Cp : ℝ := 2*(8:ℝ)^p.val*
      (64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8)
    let ε : ℝ := 15*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta R j/128
    (∃ Lζ : ℝ≥0, LipschitzWith Lζ ζ) ∧
    (∃ Lη : ℝ≥0, LipschitzWith Lη η) ∧
    ContDiff ℝ (⊤:ℕ∞) ζ ∧ ContDiff ℝ (⊤:ℕ∞) η ∧
    HasCompactSupport ζ ∧ HasCompactSupport η ∧
    (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) ∧ (∀ z, 0 ≤ η z ∧ η z ≤ 1) ∧
    (∀ x t, t ≤ -θ*(rj/8)^p.val → ζ (x,t)=0) ∧
    0 < ε ∧
    (∀ t, tsupport (fun x => ζ (x,t)) ⊆ Metric.closedBall (0:PParabolic.Space n) (rj-ε)) ∧
    (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ Cn*(2:ℝ)^j) ∧
    (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖ ≤ Cn*(2:ℝ)^j) ∧
    (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ Cp*(2:ℝ)^j) ∧
    (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η z| ≤ Cp*(2:ℝ)^j) ∧
    (∀ x t, dist x 0 < rnext → -θ*(rnext/8)^p.val < t → t < 0 → η (x,t)=1) ∧
    (∃ W : Set (PParabolic.Space n × ℝ), IsOpen W ∧
      (∀ z, z ∈ tsupport η → z.2 ≤ 0 → z ∈ W) ∧
      (∀ z ∈ W, ζ z = 1)) := by
  let a : ℝ := (1/2:ℝ)^j
  let rj : ℝ := 4+4*a
  let rnext : ℝ := 4+2*a
  let qj := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j
  let qnext := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius (j+1)
  let R : ℝ := rj/qj
  let T : ℝ := θ/(8:ℝ)^p.val
  let hR : 0 < R := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr810_scaled_radius_pos j
  let δx := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius R hR j
  let δt := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p R hR j
  let η₀ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff (n := n) p R 0 0 j δx δt
  let ζ₀ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff (n := n) p R 0 0 j δx δt
  let η : PParabolic.Space n × ℝ → ℝ := fun z => η₀ (z.1,z.2/T)
  let ζ : PParabolic.Space n × ℝ → ℝ := fun z => ζ₀ (z.1,z.2/T)
  let Cn : ℝ := 64*(n:ℝ)
  let Cp : ℝ := 2*(8:ℝ)^p.val*
    (64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8)
  let ε : ℝ := 15*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta R j/128
  have ha : 0 < a := by dsimp [a]; positivity
  have ha_le : a ≤ 1 := by
    dsimp [a]
    exact pow_le_one₀ (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1)
  have hrj : 0 < rj := by dsimp [rj]; linarith
  have hrj4 : 4 ≤ rj := by
    dsimp [rj]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) ha.le)
  have hq := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds j
  have hqpos : 0 < qj := lt_of_lt_of_le (by norm_num) hq.1
  have hRge : 1 ≤ R := by
    dsimp [R]
    apply (le_div_iff₀ hqpos).2
    calc
      1*qj = qj := by ring
      _ ≤ 1 := hq.2
      _ ≤ rj := by linarith [hrj4]
  have hRcur : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius R j = rj := by
    dsimp [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius,R]
    change rj/qj*qj = rj
    exact div_mul_cancel₀ rj hqpos.ne'
  have hqj : qj = 3/4+a/4 := by
    dsimp [qj,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius]
    have hp2 : (1/2:ℝ)^2 = 1/4 := by norm_num
    rw [pow_add,hp2]
    dsimp [a]
    ring
  have hqnext : qnext = 3/4+a/8 := by
    dsimp [qnext,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius]
    have hindex : j+1+2=j+3 := by omega
    have hp3 : (1/2:ℝ)^3 = 1/8 := by norm_num
    change 3/4+(1/2:ℝ)^(j+1+2) = 3/4+a/8
    rw [hindex,pow_add,hp3]
    dsimp [a]
    ring
  have hnextRadius : rnext <
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius R (j+1) := by
    have hprod : (4+2*a)*(3/4+a/4) < (4+4*a)*(3/4+a/8) := by
      have hdiff : (4+4*a)*(3/4+a/8)-(4+2*a)*(3/4+a/4)=a := by ring
      dsimp [rnext,rj] at *
      nlinarith [ha]
    have hratio : 4+2*a < ((4+4*a)*(3/4+a/8))/(3/4+a/4) :=
      (lt_div_iff₀ (by positivity : (0:ℝ)<3/4+a/4)).2 hprod
    change rnext < (rj/qj)*qnext
    rw [hqj,hqnext]
    dsimp [rj,rnext]
    simpa [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using hratio
  have h8pos : 0 < (8:ℝ)^p.val := Real.rpow_pos_of_pos (by norm_num) _
  have hθpos : 0 < θ := lt_of_lt_of_le (by norm_num) hθ.1
  have hT : 0 < T := by dsimp [T]; exact div_pos hθpos h8pos
  have hTinv : T⁻¹ ≤ 2*(8:ℝ)^p.val := by
    dsimp [T]
    rw [inv_div]
    apply (div_le_iff₀ hθpos).2
    nlinarith [hθ.1]
  have hTcur : T*rj^p.val = θ*(rj/8)^p.val := by
    dsimp [T]
    rw [Real.div_rpow (le_of_lt hrj) (by norm_num : (0:ℝ)≤8)]
    field_simp [h8pos.ne']
  have hTnext : T*(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius R (j+1))^p.val =
      θ*((PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius R (j+1))/8)^p.val := by
    dsimp [T]
    rw [Real.div_rpow (le_of_lt (lt_trans (by positivity : (0:ℝ)<rnext) hnextRadius))
      (by norm_num : (0:ℝ)≤8)]
    field_simp [h8pos.ne']
  have hDelta := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_radius_buffers R hR j
  have hDeltaPos : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta R j := hDelta.2.1
  have hZetaInnerOuter :
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius R j <
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius R j := hDelta.2.2.2.2.2.1
  have hδx : δx.val = PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta R j/128 := by rfl
  have hMarginBase := Wiener.Resolutivity.Regularity.dr810_zeta_slice_margin (n := n) p (0:PParabolic.Space n) R hR j
    δx δt hZetaInnerOuter hδx
  obtain ⟨Cns,Cps,hCns,hCps,hCnpos,hCppos,hsource⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.dr42_step2_cutoff_pair (n := n) p hn
  have hAll := hsource R hR 0 0 j
  rcases hAll with ⟨_,_,_,_,_,hCutPair,hEtaPlateau,hZetaNest,hBottom,_,
    hEtaSlices,hGradEta,hGradZeta,hTimeEta,hTimeZeta⟩
  rcases hCutPair with ⟨hEtaFacts,hZetaFacts⟩
  have hEtaLip := hEtaFacts.2.2.1
  have hZetaLip := hZetaFacts.2.2.1
  have hEtaRange : ∀ z, 0 ≤ η₀ z ∧ η₀ z ≤ 1 := by
    intro z
    simpa [η₀,δx,δt] using hEtaFacts.2.2.2.1 z
  have hZetaRange : ∀ z, 0 ≤ ζ₀ z ∧ ζ₀ z ≤ 1 := by
    intro z
    simpa [ζ₀,δx,δt] using hZetaFacts.2.2.2.1 z
  have hZetaBottom : ∀ x t, t ≤ -(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius R j)^p.val →
      ζ₀ (x,t)=0 := by
    intro x t ht
    exact hBottom x t (by simpa using ht)
  have hZetaMarginBase' : ∀ t, tsupport (fun x => ζ₀ (x,t)) ⊆
      Metric.closedBall (0:PParabolic.Space n)
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius R j -
          15*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta R j/128) := by
    intro t
    simpa [ζ₀,δx,δt] using hMarginBase t
  have hEtaSlice : ∀ t, tsupport (fun x => η₀ (x,t)) ⊆
      Metric.closedBall (0:PParabolic.Space n)
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius R j) := by
    intro t
    exact (hEtaSlices t).2.2.trans Metric.ball_subset_closedBall
  have hZetaScale := Wiener.Resolutivity.Regularity.dr810_time_rescale hZetaFacts.1 hZetaLip hZetaFacts.2.1
    hZetaRange hZetaBottom hZetaMarginBase' hGradZeta hTimeZeta T hT
  have hEtaScale := Wiener.Resolutivity.Regularity.dr810_time_rescale_core hEtaFacts.1 hEtaLip hEtaFacts.2.1
    hEtaRange hEtaSlice hGradEta hTimeEta T hT
  rcases hZetaScale with ⟨hZetaSmooth,hZetaScaledLip,hZetaCompact,hZetaScaledRange,
    hZetaScaledBottom,hZetaScaledSupport,hZetaScaledGrad,hZetaScaledTime⟩
  rcases hEtaScale with ⟨hEtaSmooth,hEtaScaledLip,hEtaCompact,hEtaScaledRange,
    hEtaScaledSupport,hEtaScaledGrad,hEtaScaledTime⟩
  have hRadPos : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius R j := by
    rw [hRcur]
    exact hrj
  have hRpow : 1 ≤ R^p.val := by
    rw [← Real.one_rpow p.val]
    exact Real.rpow_le_rpow (by norm_num) hRge p.pos.le
  have hGradZeta : ∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ Cn*(2:ℝ)^j := by
    intro z
    have hs := hZetaScaledGrad z
    have hdiv : Cns*(2:ℝ)^j/R ≤ Cns*(2:ℝ)^j := by
      exact div_le_self (by positivity) hRge
    calc
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ Cns*(2:ℝ)^j/R := hs
      _ ≤ Cns*(2:ℝ)^j := hdiv
      _ = Cn*(2:ℝ)^j := by rw [hCns]
  have hGradEta' : ∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖ ≤ Cn*(2:ℝ)^j := by
    intro z
    have hs := hEtaScaledGrad z
    have hdiv : Cns*(2:ℝ)^j/R ≤ Cns*(2:ℝ)^j := by
      exact div_le_self (by positivity) hRge
    calc
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖ ≤ Cns*(2:ℝ)^j/R := hs
      _ ≤ Cns*(2:ℝ)^j := hdiv
      _ = Cn*(2:ℝ)^j := by rw [hCns]
  have hTimeZeta' : ∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ Cp*(2:ℝ)^j := by
    intro z
    have hs := hZetaScaledTime z
    have hbound : T⁻¹*(Cps*(2:ℝ)^j/R^p.val) ≤
        (2*(8:ℝ)^p.val)*(Cps*(2:ℝ)^j) := by
      calc
        _ ≤ T⁻¹*(Cps*(2:ℝ)^j) := by
          apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hT).le
          exact div_le_self (by positivity) hRpow
        _ ≤ (2*(8:ℝ)^p.val)*(Cps*(2:ℝ)^j) :=
          mul_le_mul_of_nonneg_right hTinv (by positivity)
    have hcoef : (2*(8:ℝ)^p.val)*(Cps*(2:ℝ)^j) = Cp*(2:ℝ)^j := by
      rw [hCps]
      dsimp [Cp]
      ring
    calc
      |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ (Cps*(2:ℝ)^j/R^p.val)/T := hs
      _ = T⁻¹*(Cps*(2:ℝ)^j/R^p.val) := by rw [div_eq_mul_inv,mul_comm]
      _ ≤ T⁻¹*(Cps*(2:ℝ)^j) := by
        apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hT).le
        exact div_le_self (by positivity) hRpow
      _ ≤ (2*(8:ℝ)^p.val)*(Cps*(2:ℝ)^j) :=
        mul_le_mul_of_nonneg_right hTinv (by positivity)
      _ = Cp*(2:ℝ)^j := hcoef
  have hTimeEta' : ∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η z| ≤ Cp*(2:ℝ)^j := by
    intro z
    have hs := hEtaScaledTime z
    have hcoef : (2*(8:ℝ)^p.val)*(Cps*(2:ℝ)^j) = Cp*(2:ℝ)^j := by
      rw [hCps]
      dsimp [Cp]
      ring
    calc
      |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η z| ≤ (Cps*(2:ℝ)^j/R^p.val)/T := hs
      _ = T⁻¹*(Cps*(2:ℝ)^j/R^p.val) := by rw [div_eq_mul_inv,mul_comm]
      _ ≤ T⁻¹*(Cps*(2:ℝ)^j) := by
        apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hT).le
        exact div_le_self (by positivity) hRpow
      _ ≤ (2*(8:ℝ)^p.val)*(Cps*(2:ℝ)^j) :=
        mul_le_mul_of_nonneg_right hTinv (by positivity)
      _ = Cp*(2:ℝ)^j := hcoef
  have hEps : 0 < ε := by
    dsimp [ε]
    positivity
  have hMargin : ∀ t, tsupport (fun x => ζ (x,t)) ⊆
      Metric.closedBall (0:PParabolic.Space n) (rj-ε) := by
    intro t
    have hEq : rj-ε = PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius R j -
        15*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta R j/128 := by
      dsimp [ε]
      rw [← hRcur]
    simpa [ζ,hEq] using hZetaScaledSupport t
  have hZetaBottomFinal : ∀ x t, t ≤ -θ*(rj/8)^p.val → ζ (x,t)=0 := by
    intro x t ht
    have hTcur' : T*(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius R j)^p.val =
        θ*(rj/8)^p.val := by rw [hRcur]; exact hTcur
    have harg : t ≤ -T*(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius R j)^p.val := by
      have heq : -θ*(rj/8)^p.val =
          -T*(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius R j)^p.val := by
        nlinarith [hTcur']
      exact ht.trans_eq heq
    exact hZetaScaledBottom x t harg
  have hEtaPlateauFinal : ∀ x t, dist x 0 < rnext →
      -θ*(rnext/8)^p.val < t → t < 0 → η (x,t)=1 := by
    intro x t hx ht htop
    have hx' : dist x 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius R (j+1) :=
      lt_trans hx hnextRadius
    have hpow : (rnext/8)^p.val <
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius R (j+1)/8)^p.val := by
      exact Real.rpow_lt_rpow (by positivity)
        (div_lt_div_of_pos_right hnextRadius (by norm_num)) p.pos
    have hscaled : -T*(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius R (j+1))^p.val < t := by
      have hmul := mul_lt_mul_of_pos_left hpow hθpos
      have hlow : -θ*((PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius R (j+1))/8)^p.val <
          -θ*(rnext/8)^p.val := by
        simpa only [neg_mul] using (neg_lt_neg hmul)
      have htimeEq : -T*(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius R (j+1))^p.val =
          -θ*((PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius R (j+1))/8)^p.val := by
        calc
          _ = -(T*(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius R (j+1))^p.val) := by ring
          _ = -(θ*((PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius R (j+1))/8)^p.val) := by
            rw [hTnext]
          _ = _ := by ring
      rw [htimeEq]
      exact lt_trans hlow ht
    have htime : -(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius R (j+1))^p.val < t/T := by
      apply (lt_div_iff₀ hT).2
      calc
        -(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius R (j+1))^p.val*T =
            -T*(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius R (j+1))^p.val := by ring
        _ < t := hscaled
    have htop' : t/T < 0 := div_neg_of_neg_of_pos htop hT
    have hsource := hEtaPlateau x (t/T) hx' (by simpa using htime) htop'
    simpa [η,η₀,δx,δt] using hsource
  let hH := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph (0:PParabolic.Space n) 0
    (by norm_num : (0:ℝ)<1) hT
  have hEtaComp : η = η₀ ∘ ⇑hH.symm := by
    funext z
    simp [η,hH,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph_symm_apply]
  have hZetaComp : ζ = ζ₀ ∘ ⇑hH.symm := by
    funext z
    simp [ζ,hH,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph_symm_apply]
  rcases hZetaNest with ⟨W₀,hW₀open,hEtaInW,hZetaOne⟩
  let W : Set (PParabolic.Space n × ℝ) := hH.symm ⁻¹' W₀
  have hWopen : IsOpen W := hW₀open.preimage hH.symm.continuous
  have hEtaTsupport : tsupport η = hH.symm ⁻¹' tsupport η₀ := by
    rw [hEtaComp,tsupport_comp_eq_preimage η₀ hH.symm]
  have hEtaInW' : ∀ z, z ∈ tsupport η → z.2 ≤ 0 → z ∈ W := by
    intro z hz ht
    have hsrc : hH.symm z ∈ tsupport η₀ := by
      rw [hEtaTsupport] at hz
      exact hz
    have hsrcTime : (hH.symm z).2 ≤ 0 := by
      simp [hH,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph_symm_apply]
      exact div_nonpos_of_nonpos_of_nonneg ht hT.le
    exact hEtaInW (hH.symm z) hsrc hsrcTime
  have hZetaOne' : ∀ z ∈ W, ζ z = 1 := by
    intro z hz
    have hsrc : hH.symm z ∈ W₀ := hz
    have hone := hZetaOne (hH.symm z) hsrc
    simpa only [hZetaComp,Function.comp_apply] using hone
  refine ⟨⟨_,hZetaScaledLip⟩,⟨_,hEtaScaledLip⟩,hZetaSmooth,hEtaSmooth,
    hZetaCompact,hEtaCompact,hZetaScaledRange,hEtaScaledRange,hZetaBottomFinal,
    hEps,hMargin,hGradZeta,hGradEta',hTimeZeta',hTimeEta',hEtaPlateauFinal,?_⟩
  exact ⟨W,hWopen,hEtaInW',hZetaOne'⟩

private theorem dr810_endpoint_gap (p : PParabolic.Exponent) (θ : ℝ)
    (hθ : θ ∈ Set.Icc (1/2:ℝ) 1) (j : ℕ) :
    let a : ℝ := (1/2:ℝ)^j
    let rj : ℝ := 4+4*a
    let rnext : ℝ := 4+4*(1/2:ℝ)^(j+1)
    let cp : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p *
      (1/2:ℝ)^(p.val-1) / 8
    0 < cp ∧ cp*a ≤ θ*((rj/8)^p.val-(rnext/8)^p.val) := by
  dsimp only
  let a : ℝ := (1/2:ℝ)^j
  let rj : ℝ := 4+4*a
  let rnext : ℝ := 4+4*(1/2:ℝ)^(j+1)
  let cp : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p *
    (1/2:ℝ)^(p.val-1) / 8
  have ha : 0 < a := by dsimp [a]; positivity
  have hn : 4+4*(1/2:ℝ)^(j+1)=4+2*a := by
    dsimp [a]
    rw [pow_succ]
    ring
  let x : ℝ := (4+2*a)/8
  let y : ℝ := (4+4*a)/8
  have hx : (3/4:ℝ)*(1/2:ℝ) ≤ x := by
    dsimp [x]
    nlinarith [ha]
  have hxy : x ≤ y := by
    dsimp [x,y]
    nlinarith [ha]
  have hgap := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_cutoff_power_gap p
    (1/2:ℝ) x y (by norm_num) hx hxy
  have hdiff : y-x=a/4 := by dsimp [x,y]; ring
  have hscaled : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p *
      (1/2:ℝ)^(p.val-1)*(a/4) ≤ y^p.val-x^p.val := by
    calc
      _ = PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p *
          (1/2:ℝ)^(p.val-1)*(y-x) := by rw [hdiff]
      _ ≤ y^p.val-x^p.val := hgap.2
  have hscaledPos : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p *
      (1/2:ℝ)^(p.val-1)*(a/4) := by
    exact mul_pos (mul_pos hgap.1
      (Real.rpow_pos_of_pos (by norm_num) _)) (by positivity)
  have hgapPos : 0 < y^p.val-x^p.val := hscaledPos.trans_le hscaled
  have hcp : 0 < cp := by
    dsimp [cp]
    exact div_pos (mul_pos hgap.1
      (Real.rpow_pos_of_pos (by norm_num) _)) (by norm_num)
  have hfinal : cp*a ≤ θ*(y^p.val-x^p.val) := by
    dsimp [cp]
    calc
      _ = (1/2:ℝ) *
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p *
            (1/2:ℝ)^(p.val-1)*(a/4)) := by ring
      _ ≤ (1/2:ℝ)*(y^p.val-x^p.val) :=
        mul_le_mul_of_nonneg_left hscaled (by norm_num)
      _ ≤ θ*(y^p.val-x^p.val) :=
        mul_le_mul_of_nonneg_right hθ.1 hgapPos.le
  have hy : y=rj/8 := by dsimp [y,rj]
  have hx' : x=rnext/8 := by
    calc
      x = (4+2*a)/8 := rfl
      _ = (4+4*(1/2:ℝ)^(j+1))/8 := by rw [← hn]
      _ = rnext/8 := rfl
  exact ⟨hcp, by simpa only [hy,hx'] using hfinal⟩

/-- The cutoff construction and endpoint gap for the backward measure-to-point
estimate. -/
private theorem dr810_step2_claim1 {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (hp1 : 1 < p.val) (hp2 : p.val < 2)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (1/2:ℝ) 1) (j : ℕ)
    (V : PParabolic.Space n × ℝ → ℝ) :
    let a : ℝ := (1/2:ℝ)^j
    let rj : ℝ := 4+4*a
    let rnext : ℝ := 4+2*a
    let qj := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j
    let R : ℝ := rj/qj
    let T : ℝ := θ/(8:ℝ)^p.val
    let hR : 0 < R := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr810_scaled_radius_pos j
    let δx := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius R hR j
    let δt := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p R hR j
    let η₀ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff (n := n) p R 0 0 j δx δt
    let ζ₀ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff (n := n) p R 0 0 j δx δt
    let η : PParabolic.Space n × ℝ → ℝ := fun z => η₀ (z.1,z.2/T)
    let ζ : PParabolic.Space n × ℝ → ℝ := fun z => ζ₀ (z.1,z.2/T)
    let Cn : ℝ := 64*(n:ℝ)
    let Cp : ℝ := 2*(8:ℝ)^p.val*
      (64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8)
    let ε : ℝ := 15*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta R j/128
    let kj : ℝ := (1/2:ℝ)+(1/2:ℝ)^(j+1)
    let Qj : Set (PParabolic.Space n × ℝ) :=
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube (0:PParabolic.Space n) rj ×ˢ
        Set.Ioo (-θ*(rj/8)^p.val) 0
    let Aj : Set (PParabolic.Space n × ℝ) := Qj ∩ {z | V z < kj}
    rj = 4+4*(1/2:ℝ)^j ∧
    rnext = 4+4*(1/2:ℝ)^(j+1) ∧
    kj = (1/2:ℝ)+(1/2:ℝ)^(j+1) ∧
    Qj = PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube (0:PParabolic.Space n) rj ×ˢ
      Set.Ioo (-θ*(rj/8)^p.val) 0 ∧
    Aj = Qj ∩ {z | V z < kj} ∧
    (∃ Lζ : ℝ≥0, LipschitzWith Lζ ζ) ∧
    (∃ Lη : ℝ≥0, LipschitzWith Lη η) ∧
    ContDiff ℝ (⊤:ℕ∞) ζ ∧ ContDiff ℝ (⊤:ℕ∞) η ∧
    HasCompactSupport ζ ∧ HasCompactSupport η ∧
    (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) ∧ (∀ z, 0 ≤ η z ∧ η z ≤ 1) ∧
    (∀ x t, t ≤ -θ*(rj/8)^p.val → ζ (x,t)=0) ∧
    0 < ε ∧
    (∀ t, tsupport (fun x => ζ (x,t)) ⊆ Metric.closedBall (0:PParabolic.Space n) (rj-ε)) ∧
    (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ Cn*(2:ℝ)^j) ∧
    (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖ ≤ Cn*(2:ℝ)^j) ∧
    (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ Cp*(2:ℝ)^j) ∧
    (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η z| ≤ Cp*(2:ℝ)^j) ∧
    (∀ x t, dist x 0 < rnext → -θ*(rnext/8)^p.val < t → t < 0 → η (x,t)=1) ∧
    (∃ W : Set (PParabolic.Space n × ℝ), IsOpen W ∧
      (∀ z, z ∈ tsupport η → z.2 ≤ 0 → z ∈ W) ∧
      (∀ z ∈ W, ζ z = 1)) ∧
    (let cp : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p *
        (1/2:ℝ)^(p.val-1) / 8;
      0 < cp ∧ cp*a ≤ θ*((rj/8)^p.val-(rnext/8)^p.val)) := by
  let a : ℝ := (1/2:ℝ)^j
  let rj : ℝ := 4+4*a
  let rnext : ℝ := 4+2*a
  let qj := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j
  let R : ℝ := rj/qj
  let T : ℝ := θ/(8:ℝ)^p.val
  let hR : 0 < R := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr810_scaled_radius_pos j
  let δx := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius R hR j
  let δt := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p R hR j
  let η₀ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff (n := n) p R 0 0 j δx δt
  let ζ₀ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff (n := n) p R 0 0 j δx δt
  let η : PParabolic.Space n × ℝ → ℝ := fun z => η₀ (z.1,z.2/T)
  let ζ : PParabolic.Space n × ℝ → ℝ := fun z => ζ₀ (z.1,z.2/T)
  let Cn : ℝ := 64*(n:ℝ)
  let Cp : ℝ := 2*(8:ℝ)^p.val*
    (64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8)
  let ε : ℝ := 15*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta R j/128
  let kj : ℝ := (1/2:ℝ)+(1/2:ℝ)^(j+1)
  let rnext_source : ℝ := 4+4*(1/2:ℝ)^(j+1)
  let Qj : Set (PParabolic.Space n × ℝ) :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube (0:PParabolic.Space n) rj ×ˢ
      Set.Ioo (-θ*(rj/8)^p.val) 0
  let Aj : Set (PParabolic.Space n × ℝ) := Qj ∩ {z | V z < kj}
  have hcut := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr810_step2_scaled_cutoffs p hn hp1 hp2 θ hθ j
  have hgap := dr810_endpoint_gap p θ hθ j
  have hrj : rj=4+4*(1/2:ℝ)^j := by dsimp [rj,a]
  have hkj : kj=(1/2:ℝ)+(1/2:ℝ)^(j+1) := by rfl
  have hrnext : rnext=4+4*(1/2:ℝ)^(j+1) := by
    dsimp [rnext,a]
    rw [pow_succ]
    ring
  have hQj : Qj = PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube
      (0:PParabolic.Space n) rj ×ˢ Set.Ioo (-θ*(rj/8)^p.val) 0 := by rfl
  have hAj : Aj=Qj ∩ {z | V z < kj} := by rfl
  have hnext : rnext = rnext_source := by
    dsimp [rnext,rnext_source,a]
    rw [pow_succ]
    ring
  have hcut' :
      (∃ Lζ : ℝ≥0, LipschitzWith Lζ ζ) ∧
      (∃ Lη : ℝ≥0, LipschitzWith Lη η) ∧
      ContDiff ℝ (⊤:ℕ∞) ζ ∧ ContDiff ℝ (⊤:ℕ∞) η ∧
      HasCompactSupport ζ ∧ HasCompactSupport η ∧
      (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) ∧ (∀ z, 0 ≤ η z ∧ η z ≤ 1) ∧
      (∀ x t, t ≤ -θ*(rj/8)^p.val → ζ (x,t)=0) ∧
      0 < ε ∧
      (∀ t, tsupport (fun x => ζ (x,t)) ⊆ Metric.closedBall (0:PParabolic.Space n) (rj-ε)) ∧
      (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤ Cn*(2:ℝ)^j) ∧
      (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖ ≤ Cn*(2:ℝ)^j) ∧
      (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤ Cp*(2:ℝ)^j) ∧
      (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η z| ≤ Cp*(2:ℝ)^j) ∧
      (∀ x t, dist x 0 < rnext → -θ*(rnext/8)^p.val < t → t < 0 → η (x,t)=1) ∧
      (∃ W : Set (PParabolic.Space n × ℝ), IsOpen W ∧
        (∀ z, z ∈ tsupport η → z.2 ≤ 0 → z ∈ W) ∧ (∀ z ∈ W, ζ z = 1)) := by
    simpa only [η,ζ,η₀,ζ₀,δx,δt,T,R,rj,a,qj] using hcut
  have hgap' : let cp : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p *
      (1/2:ℝ)^(p.val-1) / 8;
      0 < cp ∧ cp*a ≤ θ*((rj/8)^p.val-(rnext/8)^p.val) := by
    simpa [a,rj,rnext,rnext_source,hnext] using hgap
  rcases hcut' with ⟨hLζ,hLη,hSmoothζ,hSmoothη,hCompactζ,hCompactη,
    hRangeζ,hRangeη,hBottomζ,hε,hMargin,hGradζ,hGradη,hTimeζ,hTimeη,
    hPlateau,hNested⟩
  exact ⟨hrj,hrnext,hkj,hQj,hAj,hLζ,hLη,hSmoothζ,hSmoothη,
    hCompactζ,hCompactη,hRangeζ,hRangeη,hBottomζ,hε,hMargin,hGradζ,hGradη,
    hTimeζ,hTimeη,hPlateau,hNested,hgap'⟩

end Wiener.Resolutivity.Regularity
end
