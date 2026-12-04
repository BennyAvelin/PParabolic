/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
import PParabolic.Regularity.Analysis.SmoothApproximation.TimeConvolutionL1
import PParabolic.Regularity.Analysis.SmoothApproximation.TimeConvolutionLp
import PParabolic.Regularity.Analysis.SmoothApproximation.TimeDerivativeConvolution
import PParabolic.Regularity.LocalEnergy.Weak.BoundedDifferenceSource

public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
public import PParabolic.Equation.Weak.Basic.Definitions

/-! Fixed-kernel time convolution estimates and smooth approximation for parabolic profiles. -/

@[expose] public section

noncomputable section

open ContinuousLinearMap
open MeasureTheory Set Filter
open scoped ENNReal Topology Convolution Pointwise

namespace PParabolic.FunctionSpaces.Evolution

/-- The literal scalar time convolution
used by the fixed kernel approximation theorem. -/
def timeKernelConvolution {n : ℕ} (κ : ℝ → ℝ)
    (f : PParabolic.Space n × ℝ → ℝ) : PParabolic.Space n × ℝ → ℝ :=
  fun z => ∫ s : ℝ, κ s * f (z.1, z.2 - s)

/-- The literal Bochner-valued fixed time
convolution used for spatial gradients. -/
def timeKernelConvolutionVector {n : ℕ} (κ : ℝ → ℝ)
    (f : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) :
    PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
  fun z => ∫ s : ℝ, κ s • f (z.1, z.2 - s)

private theorem signed_time_convolution_bound {n : ℕ}
    (p : PParabolic.Exponent) {f : PParabolic.Space n × ℝ → ℝ}
    (hf : MemLp f p.q volume) {κ : ℝ → ℝ} (hκ : Continuous κ)
    (hκc : HasCompactSupport κ) (hm : 0 < ∫ s, |κ s|) :
    MemLp (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ f) p.q volume ∧
      eLpNorm (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ f) p.q volume ≤
        ENNReal.ofReal (∫ s, |κ s|) * eLpNorm f p.q volume := by
  let m : ℝ := ∫ s, |κ s|
  let r : ℝ → ℝ := fun s => |κ s| / m
  have hr : Continuous r := hκ.abs.div_const m
  have hrC : HasCompactSupport r := by
    have hEq : r = |κ| * (fun _ : ℝ => m⁻¹) := by
      funext t
      change |κ t| / m = |κ t| * m⁻¹
      exact div_eq_mul_inv _ _
    rw [hEq]
    exact HasCompactSupport.mul_right hκc.abs
  have hrP : ∀ s, 0 ≤ r s := fun s => div_nonneg (abs_nonneg _) hm.le
  have hrI : (∫ s, r s) = 1 := by
    change (∫ s, |κ s| / m) = 1
    rw [integral_div, div_self hm.ne']
  let B := fun z : PParabolic.Space n × ℝ =>
    ∫ s : ℝ, r s • ‖f (z.1, z.2 - s)‖
  have hB : MemLp B p.q volume ∧ eLpNorm B p.q volume ≤ eLpNorm f p.q volume := by
    have hfprod : MemLp f p.q
        ((volume : Measure (PParabolic.Space n)).prod volume) := by
      simpa only [← Measure.volume_eq_prod] using hf
    have hnorm := hfprod.norm
    simpa only [← Measure.volume_eq_prod, B, eLpNorm_norm] using
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution
        (volume : Measure (PParabolic.Space n)) p hnorm hr hrC hrP hrI)
  have hAmeas : AEStronglyMeasurable (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ f) volume := by
    exact (hκ.aestronglyMeasurable.comp_snd.mul
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.aestronglyMeasurable_joint_time_sub
        (volume : Measure (PParabolic.Space n)) volume hf.1)).integral_prod_right'
  have hpoint (z : PParabolic.Space n × ℝ) :
      ‖PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ f z‖ ≤ ‖m • B z‖ := by
    calc
      _ ≤ ∫ s : ℝ, ‖κ s * f (z.1, z.2 - s)‖ := norm_integral_le_integral_norm _
      _ = m • B z := by
        change (∫ s : ℝ, ‖κ s * f (z.1, z.2 - s)‖) =
          m • (∫ s : ℝ, r s • ‖f (z.1, z.2 - s)‖)
        rw [← integral_smul]
        apply integral_congr_ae
        filter_upwards with s
        rw [norm_mul, Real.norm_eq_abs (κ s)]
        simp only [r, smul_eq_mul]
        field_simp [show m ≠ 0 from hm.ne']
      _ ≤ _ := le_abs_self _
  have hnorm : eLpNorm (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ f) p.q volume ≤
      eLpNorm (m • B) p.q volume := eLpNorm_mono_ae (Eventually.of_forall hpoint)
  refine ⟨⟨hAmeas, hnorm.trans_lt (hB.1.const_smul m).2⟩, hnorm.trans ?_⟩
  calc
    _ = ENNReal.ofReal m * eLpNorm B p.q volume := by
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (show 0 ≤ m from hm.le)]
    _ ≤ _ := calc
      _ ≤ ENNReal.ofReal m * eLpNorm f p.q volume :=
        mul_le_mul_of_nonneg_left hB.2 (by positivity)
      _ = _ := by simp only [m]

private theorem signed_time_convolution_sub_ae {n : ℕ}
    {f g : PParabolic.Space n × ℝ → ℝ} (hf : Integrable f volume)
    (hg : Integrable g volume) {κ : ℝ → ℝ} (hκ : Continuous κ)
    (hκc : HasCompactSupport κ) :
    PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ (f - g) =ᵐ[volume]
      PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ f - PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ g := by
  have hfp : Integrable f ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hf
  have hgp : Integrable g ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hg
  have hx : ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), ∀ t : ℝ,
      (∫ s : ℝ, κ s * (f - g) (x, t - s)) =
        (∫ s : ℝ, κ s * f (x, t - s)) - ∫ s : ℝ, κ s * g (x, t - s) := by
    filter_upwards [hfp.prod_right_ae, hgp.prod_right_ae] with x hfx hgx
    intro t
    have hIf : Integrable (fun s : ℝ => κ s * f (x, t - s)) volume :=
      hκc.convolutionExists_left (lsmul ℝ ℝ) hκ hfx.locallyIntegrable t
    have hIg : Integrable (fun s : ℝ => κ s * g (x, t - s)) volume :=
      hκc.convolutionExists_left (lsmul ℝ ℝ) hκ hgx.locallyIntegrable t
    calc
      _ = ∫ s : ℝ, (κ s * f (x, t - s) - κ s * g (x, t - s)) := by
        apply integral_congr_ae
        filter_upwards with s
        simp only [Pi.sub_apply, mul_sub]
      _ = _ := integral_sub hIf hIg
  have hz := (Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure (PParabolic.Space n))) (ν := (volume : Measure ℝ))).ae hx
  rw [← Measure.volume_eq_prod] at hz
  filter_upwards [hz] with z hzx
  exact hzx z.2

private theorem time_convolution_sub_ae {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : PParabolic.Exponent) {f g : PParabolic.Space n × ℝ → X}
    (hf : MemLp f p.q volume) (hg : MemLp g p.q volume)
    {κ : ℝ → ℝ} (hκ : Continuous κ) (hκc : HasCompactSupport κ) :
    (fun z : PParabolic.Space n × ℝ =>
      ∫ s : ℝ, κ s • (f - g) (z.1,z.2-s)) =ᵐ[volume]
      (fun z => (∫ s : ℝ, κ s • f (z.1,z.2-s)) -
        ∫ s : ℝ, κ s • g (z.1,z.2-s)) := by
  have hfp : MemLp f p.q ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hf
  have hgp : MemLp g p.q ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hg
  have hx : ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), ∀ t : ℝ,
      (∫ s : ℝ, κ s • (f - g) (x,t-s)) =
        (∫ s : ℝ, κ s • f (x,t-s)) - ∫ s : ℝ, κ s • g (x,t-s) := by
    filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.ae_memLp_time_fibers
        (volume : Measure (PParabolic.Space n)) p hfp,
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_memLp_time_fibers
        (volume : Measure (PParabolic.Space n)) p hgp] with x hfx hgx
    intro t
    have hIf : Integrable (fun s : ℝ => κ s • f (x,t-s)) volume :=
      hκc.convolutionExists_left (lsmul ℝ ℝ : ℝ →L[ℝ] X →L[ℝ] X)
        hκ (hfx.locallyIntegrable Fact.out) t
    have hIg : Integrable (fun s : ℝ => κ s • g (x,t-s)) volume :=
      hκc.convolutionExists_left (lsmul ℝ ℝ : ℝ →L[ℝ] X →L[ℝ] X)
        hκ (hgx.locallyIntegrable Fact.out) t
    calc
      _ = ∫ s : ℝ, (κ s • f (x,t-s) - κ s • g (x,t-s)) := by
        apply integral_congr_ae
        filter_upwards with s
        simp only [Pi.sub_apply, smul_sub]
      _ = _ := integral_sub hIf hIg
  have hz := (Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure (PParabolic.Space n))) (ν := (volume : Measure ℝ))).ae hx
  rw [← Measure.volume_eq_prod] at hz
  filter_upwards [hz] with z hzx
  exact hzx z.2

private theorem time_convolution_difference_le {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : PParabolic.Exponent) {f g : PParabolic.Space n × ℝ → X}
    (hf : MemLp f p.q volume) (hg : MemLp g p.q volume)
    {κ : ℝ → ℝ} (hκ : Continuous κ) (hκc : HasCompactSupport κ)
    (hκn : ∀ s, 0 ≤ κ s) (hκi : ∫ s, κ s = 1) :
    eLpNorm (fun z : PParabolic.Space n × ℝ =>
      (∫ s : ℝ, κ s • f (z.1,z.2-s)) - ∫ s : ℝ, κ s • g (z.1,z.2-s))
        p.q volume ≤ eLpNorm (f-g) p.q volume := by
  have hfp : MemLp (f-g) p.q
      ((volume : Measure (PParabolic.Space n)).prod volume) := by
    have hf' : MemLp f p.q ((volume : Measure (PParabolic.Space n)).prod volume) := by
      simpa only [← Measure.volume_eq_prod] using hf
    have hg' : MemLp g p.q ((volume : Measure (PParabolic.Space n)).prod volume) := by
      simpa only [← Measure.volume_eq_prod] using hg
    exact hf'.sub hg'
  have hbound := PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution
    (volume : Measure (PParabolic.Space n)) p hfp hκ hκc hκn hκi |>.2
  have heq := PParabolic.FunctionSpaces.Evolution.time_convolution_sub_ae p hf hg hκ hκc
  calc
    _ = eLpNorm (fun z : PParabolic.Space n × ℝ =>
        ∫ s : ℝ, κ s • (f-g) (z.1,z.2-s)) p.q volume :=
      (eLpNorm_congr_ae heq).symm
    _ ≤ _ := by
      simpa only [← Measure.volume_eq_prod] using hbound

private theorem time_convolution_memLp {n : ℕ}
    (p : PParabolic.Exponent) {f : PParabolic.Space n × ℝ → ℝ}
    (hf : MemLp f p.q volume) {κ : ℝ → ℝ} (hκ : Continuous κ)
    (hκc : HasCompactSupport κ) (hκn : ∀ s, 0 ≤ κ s) (hκi : ∫ s, κ s = 1) :
    MemLp (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ f) p.q volume := by
  let B := fun z : PParabolic.Space n × ℝ =>
    ∫ s : ℝ, κ s • ‖f (z.1,z.2-s)‖
  have hB : MemLp B p.q volume ∧ eLpNorm B p.q volume ≤ eLpNorm f p.q volume := by
    have hfprod : MemLp f p.q
        ((volume : Measure (PParabolic.Space n)).prod volume) := by
      simpa only [← Measure.volume_eq_prod] using hf
    have hnorm := hfprod.norm
    simpa only [← Measure.volume_eq_prod, B, eLpNorm_norm] using
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution
        (volume : Measure (PParabolic.Space n)) p hnorm hκ hκc hκn hκi)
  have hAmeas : AEStronglyMeasurable (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ f) volume := by
    exact (hκ.aestronglyMeasurable.comp_snd.mul
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.aestronglyMeasurable_joint_time_sub
        (volume : Measure (PParabolic.Space n)) volume hf.1)).integral_prod_right'
  have hpoint (z : PParabolic.Space n × ℝ) :
      ‖PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ f z‖ ≤ ‖B z‖ := by
    have hBpos : 0 ≤ B z := integral_nonneg (fun s => smul_nonneg (hκn s) (norm_nonneg _))
    calc
      _ ≤ ∫ s : ℝ, ‖κ s * f (z.1,z.2-s)‖ := norm_integral_le_integral_norm _
      _ = B z := by
        simp only [B, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hκn _), smul_eq_mul]
      _ = ‖B z‖ := by rw [Real.norm_eq_abs, abs_of_nonneg hBpos]
  have hnorm : eLpNorm (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ f) p.q volume ≤
      eLpNorm B p.q volume := eLpNorm_mono_ae (Eventually.of_forall hpoint)
  exact ⟨hAmeas, hnorm.trans_lt hB.1.2⟩

private theorem derivative_kernel_mass_pos {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρc : HasCompactSupport ρ)
    (hρmass : ∫ s, ρ s = 1) : 0 < ∫ s : ℝ, |deriv ρ s| := by
  have hnonzero : ∃ x, ρ x ≠ 0 := by
    by_contra h
    have hzero : ρ = 0 := by
      funext x
      exact Classical.not_not.mp (not_exists.mp h x)
    rw [hzero] at hρmass
    norm_num at hρmass
  obtain ⟨x,hx⟩ := hnonzero
  have hnotAll : tsupport ρ ≠ (Set.univ : Set ℝ) := hρc.isCompact.ne_univ
  have houtside : ∃ y, y ∉ tsupport ρ := by
    by_contra h
    have heq : tsupport ρ = (Set.univ : Set ℝ) := by
      ext y
      simp only [Set.mem_univ, iff_true]
      exact Classical.not_not.mp (not_exists.mp h y)
    exact hnotAll heq
  obtain ⟨y,hy⟩ := houtside
  have hy0 : ρ y = 0 := image_eq_zero_of_notMem_tsupport hy
  have hxy : x ≠ y := by
    intro he
    have hx0 : ρ x = 0 := he ▸ hy0
    exact hx hx0
  have hderiv : ∃ z, deriv ρ z ≠ 0 := by
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · obtain ⟨z,hz,hzder⟩ := exists_deriv_eq_slope ρ hlt
        hρ.continuous.continuousOn (hρ.differentiable (by norm_num)).differentiableOn
      refine ⟨z, ?_⟩
      rw [hzder]
      exact div_ne_zero (sub_ne_zero.mpr (by intro he; exact hx (by linarith [he,hy0])))
        (sub_ne_zero.mpr (ne_of_gt hlt))
    · obtain ⟨z,hz,hzder⟩ := exists_deriv_eq_slope ρ hlt
        hρ.continuous.continuousOn (hρ.differentiable (by norm_num)).differentiableOn
      refine ⟨z, ?_⟩
      rw [hzder]
      exact div_ne_zero (sub_ne_zero.mpr (by intro he; exact hx (by linarith [he,hy0])))
        (sub_ne_zero.mpr (ne_of_gt hlt))
  obtain ⟨z,hz⟩ := hderiv
  exact (hρ.continuous_deriv (by norm_num)).abs
    |>.integral_pos_of_hasCompactSupport_nonneg_nonzero hρc.deriv.abs
      (fun s => abs_nonneg _) (abs_ne_zero.mpr hz)

private theorem time_convolution_contDiff {n : ℕ}
    {α β : ℝ} (u : PParabolic.Space n × ℝ → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (_huc : HasCompactSupport u)
    (hus : tsupport u ⊆ (Set.univ : Set (PParabolic.Space n)) ×ˢ Icc α β)
    (κ : ℝ → ℝ) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) :
    ContDiff ℝ (⊤ : ℕ∞) (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ u) := by
  have hgs : ∀ x : PParabolic.Space n, ∀ t : ℝ,
      x ∈ (Set.univ : Set (PParabolic.Space n)) → t ∉ Icc α β → u (x,t) = 0 := by
    intro x t _ ht
    apply image_eq_zero_of_notMem_tsupport
    intro hz
    exact ht (hus hz).2
  have hg : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : PParabolic.Space n × ℝ => u q) (Set.univ ×ˢ (Set.univ : Set ℝ)) := by
    simpa only [Set.prod_univ, Set.univ_prod, id_eq] using hu.contDiffOn
  rw [← contDiffOn_univ]
  have hconv := contDiffOn_convolution_right_with_param (L := lsmul ℝ ℝ)
    (μ := (volume : Measure ℝ))
    isOpen_univ isCompact_Icc hgs hκ.continuous.locallyIntegrable hg
  have hconv' : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : PParabolic.Space n × ℝ =>
        (κ ⋆[lsmul ℝ ℝ, (volume : Measure ℝ)] (fun t => u (q.1,t))) q.2)
      Set.univ := by
    simpa using hconv
  change ContDiffOn ℝ (⊤ : ℕ∞)
    (fun q : PParabolic.Space n × ℝ => ∫ s : ℝ, κ s * u (q.1, q.2-s)) Set.univ
  exact hconv'

private theorem time_convolution_fderiv {n : ℕ}
    {D : Set (PParabolic.Space n)} {α β : ℝ}
    (u : PParabolic.Space n × ℝ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (_huc : HasCompactSupport u) (hus : tsupport u ⊆ D ×ˢ Icc α β)
    (κ : ℝ → ℝ) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (z : PParabolic.Space n × ℝ)
    (w : PParabolic.Space n × ℝ) :
    fderiv ℝ (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ u) z w =
      ∫ s : ℝ, κ s * fderiv ℝ u (z.1,z.2-s) w := by
  have hgs : ∀ x : PParabolic.Space n, ∀ t : ℝ,
      x ∈ (Set.univ : Set (PParabolic.Space n)) → t ∉ Icc α β → u (x,t) = 0 := by
    intro x t _ ht
    apply image_eq_zero_of_notMem_tsupport
    intro hz
    exact ht (hus hz).2
  have hg : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : PParabolic.Space n × ℝ => u q) (Set.univ ×ˢ (Set.univ : Set ℝ)) := by
    simpa only [Set.prod_univ, Set.univ_prod, id_eq] using hu.contDiffOn
  have hg1 : ContDiffOn ℝ 1
      (fun q : PParabolic.Space n × ℝ => u q) (Set.univ ×ˢ (Set.univ : Set ℝ)) := by
    simpa only [Set.prod_univ, Set.univ_prod, id_eq] using
      (hu.of_le (by norm_num)).contDiffOn
  let dg : ℝ → (PParabolic.Space n × ℝ →L[ℝ] ℝ) :=
    fun t => fderiv ℝ u (z.1,t)
  have hzero (t : ℝ) (ht : t ∉ Icc α β) : dg t = 0 := by
    apply (hasFDerivAt_zero_of_eventually_const 0 ?_).fderiv
    have hnot : (z.1,t) ∉ tsupport u := by
      intro hz
      exact ht (hus hz).2
    have hneigh : (tsupport u)ᶜ ∈ 𝓝 (z.1,t) :=
      (isClosed_closure.isOpen_compl.mem_nhds hnot)
    filter_upwards [hneigh] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hdc : Continuous dg :=
    (hu.continuous_fderiv (by norm_num)).comp (continuous_const.prodMk continuous_id)
  have hds : HasCompactSupport dg := by
    have hsupp : Function.support dg ⊆ Icc α β := by
      intro t ht
      by_contra htime
      exact (Function.mem_support.mp ht) (hzero t htime)
    change IsCompact (closure (Function.support dg))
    exact isCompact_Icc.of_isClosed_subset isClosed_closure
      (closure_minimal hsupp isClosed_Icc)
  have hfd := hasFDerivAt_convolution_right_with_param (L := lsmul ℝ ℝ)
    (μ := (volume : Measure ℝ)) (s := (Set.univ : Set (PParabolic.Space n)))
    (k := Icc α β) isOpen_univ isCompact_Icc hgs
    hκ.continuous.locallyIntegrable hg1 z (Set.mem_univ _)
  have hfd' := congrArg (fun A : (PParabolic.Space n × ℝ) →L[ℝ] ℝ => A w)
    hfd.fderiv
  have hsame : PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ u = fun q =>
      (κ ⋆[lsmul ℝ ℝ, (volume : Measure ℝ)] (fun t => u (q.1,t))) q.2 := by
    funext q
    rfl
  calc
    _ = fderiv ℝ (fun q =>
        (κ ⋆[lsmul ℝ ℝ, (volume : Measure ℝ)] (fun t => u (q.1,t))) q.2) z w := by
      rw [hsame]
    _ = ((κ ⋆[ContinuousLinearMap.precompR (PParabolic.Space n × ℝ)
          (lsmul ℝ ℝ), (volume : Measure ℝ)]
          (fun t => fderiv ℝ u (z.1,t))) z.2) w := hfd'
    _ = ∫ s : ℝ, κ s * fderiv ℝ u (z.1,z.2-s) w := by
      rw [convolution_precompR_apply (L := lsmul ℝ ℝ)
        (E'' := PParabolic.Space n × ℝ) hκ.continuous.locallyIntegrable hds hdc z.2 w]
      rfl

private theorem time_convolution_has_compactsupport {n : ℕ}
    {D : Set (PParabolic.Space n)} {α β r : ℝ}
    (u : PParabolic.Space n × ℝ → ℝ) (huc : HasCompactSupport u)
    (hus : tsupport u ⊆ D ×ˢ Icc α β)
    (κ : ℝ → ℝ) (hκs : tsupport κ ⊆ Icc (-r) r) :
    HasCompactSupport (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ u) ∧
      tsupport (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ u) ⊆
        (Prod.fst '' tsupport u) ×ˢ Icc (α-r) (β+r) := by
  let K : Set (PParabolic.Space n) := Prod.fst '' tsupport u
  have hK : IsCompact K := by
    dsimp only [K]
    exact huc.isCompact.image continuous_fst
  have hKR : IsCompact (K ×ˢ Icc (α-r) (β+r)) := hK.prod isCompact_Icc
  have hclosure :
      closure (Function.support (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ u)) ⊆
        K ×ˢ Icc (α-r) (β+r) := by
    apply closure_minimal ?_ hKR.isClosed
    intro z hz
    by_contra hnot
    have hzero : PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ u z = 0 := by
      by_cases hx : z.1 ∈ K
      · have ht : z.2 ∉ Icc (α-r) (β+r) := by
          intro ht
          exact hnot ⟨hx, ht⟩
        have hsec : Function.support (fun t : ℝ => u (z.1,t)) ⊆ Icc α β := by
          intro t ht'
          have hmem : (z.1,t) ∈ Function.support u := Function.mem_support.mpr ht'
          exact (hus (subset_tsupport u hmem)).2
        have hκsupp : Function.support κ ⊆ Icc (-r) r :=
          fun s hs => hκs (subset_tsupport κ hs)
        have hconv : Function.support
            (κ ⋆[lsmul ℝ ℝ, (volume : Measure ℝ)] fun t => u (z.1,t)) ⊆
              Function.support κ + Function.support (fun t : ℝ => u (z.1,t)) :=
          support_convolution_subset (L := lsmul ℝ ℝ)
        have hnotconv : z.2 ∉ Function.support
            (κ ⋆[lsmul ℝ ℝ, (volume : Measure ℝ)] fun t => u (z.1,t)) := by
          intro hmem
          obtain ⟨s₁, hs₁, s₂, hs₂, hsum⟩ := Set.mem_add.mp (hconv hmem)
          have h₁ := hκsupp hs₁
          have h₂ := hsec hs₂
          change s₁ + s₂ = z.2 at hsum
          rcases h₁ with ⟨h₁l,h₁u⟩
          rcases h₂ with ⟨h₂l,h₂u⟩
          apply ht
          constructor <;> linarith
        have heq : PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ u z =
            (κ ⋆[lsmul ℝ ℝ, (volume : Measure ℝ)] fun t => u (z.1,t)) z.2 := by
          rfl
        rw [heq]
        by_contra hne
        exact hnotconv (Function.mem_support.mpr hne)
      · have hpoint (t : ℝ) : u (z.1,t) = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hz
          apply hx
          exact ⟨(z.1,t), hz, rfl⟩
        simp only [PParabolic.FunctionSpaces.Evolution.timeKernelConvolution]
        rw [show (fun s : ℝ => κ s * u (z.1,z.2-s)) = 0 by
          funext s
          simp [hpoint]]
        simp
    exact (Function.mem_support.mp hz) hzero
  have hts : tsupport (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ u) ⊆
      K ×ˢ Icc (α-r) (β+r) := by
    simpa only [tsupport] using hclosure
  have hcompact : HasCompactSupport (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ u) :=
    hKR.of_isClosed_subset isClosed_closure hclosure
  exact ⟨hcompact, by simpa only [K] using hts⟩

private theorem kernel_derivative_identity {n : ℕ} {α β : ℝ}
    (u : PParabolic.Space n × ℝ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hus : tsupport u ⊆ (Set.univ : Set (PParabolic.Space n)) ×ˢ Icc α β)
    (κ : ℝ → ℝ) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hκc : HasCompactSupport κ) :
    ∀ z : PParabolic.Space n × ℝ,
      PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (deriv κ) u z =
        PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ
          (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative u) z := by
  intro z
  let f : ℝ → ℝ := fun t => u (z.1,t)
  have hfc : HasCompactSupport f := by
    apply isCompact_Icc.of_isClosed_subset isClosed_closure
    apply closure_minimal
    · intro t ht
      have hmem : (z.1,t) ∈ Function.support u := by
        change u (z.1,t) ≠ 0 at ht
        exact ht
      exact (hus (subset_tsupport u hmem)).2
    · exact isClosed_Icc
  have hφ : ContDiff ℝ (⊤ : ℕ∞) f := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => u (z.1,t))
    exact hu.comp (contDiff_const.prodMk contDiff_id)
  have hfloc : LocallyIntegrable f volume := hφ.continuous.locallyIntegrable
  have hκloc : LocallyIntegrable κ (volume : Measure ℝ) :=
    hκ.continuous.locallyIntegrable
  have hρleft := hκc.hasDerivAt_convolution_left (L := lsmul ℝ ℝ)
    (hκ.of_le (by norm_num)) hfloc z.2
  have hρright := hfc.hasDerivAt_convolution_right (L := lsmul ℝ ℝ)
    hκloc (hφ.of_le (by norm_num)) z.2
  have hsec (t : ℝ) :
      HasDerivAt f
        (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative u (z.1,t)) t := by
    have huat : HasFDerivAt u (fderiv ℝ u (z.1,t)) (z.1,t) :=
      (hu.differentiable (by norm_num)).differentiableAt.hasFDerivAt
    have hcurve : HasDerivAt (fun s : ℝ => (z.1,s)) (0,1) t := by
      simpa using (hasDerivAt_const t z.1).prodMk (hasDerivAt_id t)
    have htemp := huat.comp_hasDerivAt t hcurve
    change HasDerivAt (fun s : ℝ => u (z.1,s)) _ t at htemp
    simpa only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative] using htemp
  have hderiv_eq : deriv f = fun t : ℝ =>
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative u (z.1,t) := by
    funext t
    exact (hsec t).deriv
  have heq : (deriv κ ⋆[lsmul ℝ ℝ, (volume : Measure ℝ)] f) z.2 =
      (κ ⋆[lsmul ℝ ℝ, (volume : Measure ℝ)] deriv f) z.2 := by
    exact hρleft.unique hρright
  rw [hderiv_eq] at heq
  rw [convolution_def, convolution_def] at heq
  simpa only [f, PParabolic.FunctionSpaces.Evolution.timeKernelConvolution, lsmul_apply, smul_eq_mul] using heq

private theorem time_derivative_formula {n : ℕ} {D : Set (PParabolic.Space n)}
    {α β : ℝ} (u : PParabolic.Space n × ℝ → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (huc : HasCompactSupport u)
    (hus : tsupport u ⊆ D ×ˢ Icc α β) (κ : ℝ → ℝ)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) :
    ∀ z : PParabolic.Space n × ℝ,
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ u) z =
        PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ
          (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative u) z := by
  intro z
  change fderiv ℝ (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ u) z (0,1) = _
  rw [PParabolic.FunctionSpaces.Evolution.time_convolution_fderiv u hu huc hus κ hκ z (0,1)]
  rfl

private theorem spatial_gradient_continuous {n : ℕ}
    {u : PParabolic.Space n × ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    Continuous (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient u) := by
  exact (PParabolic.HilbertVec.ofVecL n).continuous.comp
    (continuous_pi (fun i =>
      (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const))

private theorem spatial_gradient_has_compactsupport {n : ℕ}
    {u : PParabolic.Space n × ℝ → ℝ} (_hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (huc : HasCompactSupport u) :
    HasCompactSupport (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient u) := by
  have hs : Function.support (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient u) ⊆
      tsupport u := by
    intro z hz
    by_contra hzu
    have hzero : fderiv ℝ u z = 0 := fderiv_of_notMem_tsupport ℝ hzu
    apply hz
    apply PiLp.ext
    intro i
    simp [PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient, hzero]
  change IsCompact (closure
    (Function.support (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient u)))
  exact huc.isCompact.of_isClosed_subset isClosed_closure
    (closure_minimal (by simpa only [tsupport] using hs) isClosed_closure)

private theorem spatial_gradient_formula {n : ℕ} {D : Set (PParabolic.Space n)}
    {α β : ℝ} (u : PParabolic.Space n × ℝ → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (huc : HasCompactSupport u)
    (hus : tsupport u ⊆ D ×ˢ Icc α β) (κ : ℝ → ℝ)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hκc : HasCompactSupport κ) :
    ∀ z : PParabolic.Space n × ℝ,
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ u) z =
        PParabolic.FunctionSpaces.Evolution.timeKernelConvolutionVector κ
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient u) z := by
  intro z
  let grad := PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient u
  have hgradC := PParabolic.FunctionSpaces.Evolution.spatial_gradient_continuous hu
  have hgradLoc : LocallyIntegrable (fun t : ℝ => grad (z.1,t)) volume :=
    (hgradC.comp (continuous_const.prodMk continuous_id)).locallyIntegrable
  have hInt : Integrable (fun s : ℝ => κ s • grad (z.1,z.2-s)) volume :=
    hκc.convolutionExists_left
      (lsmul ℝ ℝ : ℝ →L[ℝ] PParabolic.HilbertVec n →L[ℝ] PParabolic.HilbertVec n)
      hκ.continuous hgradLoc z.2
  apply PiLp.ext
  intro i
  have hcoordInt : (∫ s : ℝ, κ s • grad (z.1,z.2-s)) i =
      ∫ s : ℝ, κ s * grad (z.1,z.2-s) i := by
    simpa only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] using
      (ContinuousLinearMap.integral_comp_comm
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i) hInt).symm
  change fderiv ℝ (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ u) z
      (PParabolic.FunctionSpaces.Internal.basisVec i,0) = _
  calc
    _ = ∫ s : ℝ, κ s * fderiv ℝ u (z.1,z.2-s)
        (PParabolic.FunctionSpaces.Internal.basisVec i,0) :=
          PParabolic.FunctionSpaces.Evolution.time_convolution_fderiv u hu huc hus κ hκ z
            (PParabolic.FunctionSpaces.Internal.basisVec i,0)
    _ = ∫ s : ℝ, κ s * grad (z.1,z.2-s) i := by
      rfl
    _ = _ := hcoordInt.symm

/-- Smooth each compactly supported
approximant by one fixed time kernel and retain the value, spatial-gradient, and time-derivative
limits. -/
theorem exists_smooth_fixed_timeKernel_approximation {n : ℕ}
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (α β : ℝ) (_hαβ : α < β)
    (f ell : PParabolic.Space n × ℝ → ℝ)
    (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (r : ℝ) (_hr : 0 < r) (ρ : ℝ → ℝ)
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hρs : tsupport ρ ⊆ Icc (-r) r)
    (hρn : ∀ s, 0 ≤ ρ s) (hρmass : ∫ s, ρ s = 1)
    (hu : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (u i))
    (huc : ∀ i, HasCompactSupport (u i))
    (hus : ∀ i, tsupport (u i) ⊆ D ×ˢ Icc α β)
    (hf : MemLp f p.q volume) (hf2 : MemLp f 2 volume) (hf1 : MemLp f 1 volume)
    (hg : MemLp g p.q volume)
    (_hell2 : MemLp ell 2 volume) (hell1 : MemLp ell 1 volume)
    (hvalp : Tendsto (fun i => eLpNorm (u i - f) p.q volume) atTop (𝓝 0))
    (hval2 : Tendsto (fun i => eLpNorm (u i - f) 2 volume) atTop (𝓝 0))
    (hval1 : Tendsto (fun i => eLpNorm (u i - f) 1 volume) atTop (𝓝 0))
    (hgrad : Tendsto (fun i => eLpNorm
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (u i) - g) p.q volume)
        atTop (𝓝 0))
    (htime : Tendsto (fun i => eLpNorm
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (u i) - ell) 1 volume)
        atTop (𝓝 0)) :
    let v : ℕ → PParabolic.Space n × ℝ → ℝ :=
      fun i => PParabolic.FunctionSpaces.Evolution.timeKernelConvolution ρ (u i)
    let Cρf : PParabolic.Space n × ℝ → ℝ := PParabolic.FunctionSpaces.Evolution.timeKernelConvolution ρ f
    let Cρg : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
      PParabolic.FunctionSpaces.Evolution.timeKernelConvolutionVector ρ g
    let Cρell : PParabolic.Space n × ℝ → ℝ := PParabolic.FunctionSpaces.Evolution.timeKernelConvolution ρ ell
    (∀ i, ContDiff ℝ (⊤ : ℕ∞) (v i) ∧ HasCompactSupport (v i) ∧
      tsupport (v i) ⊆ (Prod.fst '' tsupport (u i)) ×ˢ Icc (α-r) (β+r)) ∧
    Tendsto (fun i => eLpNorm (v i - Cρf) p.q volume) atTop (𝓝 0) ∧
    Tendsto (fun i => eLpNorm
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v i) - Cρg) p.q volume)
        atTop (𝓝 0) ∧
    Tendsto (fun i => eLpNorm
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (v i) - Cρell) 2 volume)
        atTop (𝓝 0) := by
  let V : ℕ → PParabolic.Space n × ℝ → ℝ :=
    fun i => PParabolic.FunctionSpaces.Evolution.timeKernelConvolution ρ (u i)
  let Fρ : PParabolic.Space n × ℝ → ℝ := PParabolic.FunctionSpaces.Evolution.timeKernelConvolution ρ f
  let Gρ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
    PParabolic.FunctionSpaces.Evolution.timeKernelConvolutionVector ρ g
  let Lρ : PParabolic.Space n × ℝ → ℝ := PParabolic.FunctionSpaces.Evolution.timeKernelConvolution ρ ell
  have hρc : HasCompactSupport ρ := by
    apply isCompact_Icc.of_isClosed_subset isClosed_closure
    exact closure_minimal (fun s hs => hρs (subset_tsupport ρ hs)) isClosed_Icc
  have huIcc (i : ℕ) : tsupport (u i) ⊆
      (Set.univ : Set (PParabolic.Space n)) ×ˢ Icc α β :=
    (hus i).trans (Set.prod_mono (subset_univ D) subset_rfl)
  have hUiMemLp (i : ℕ) (q : ℝ≥0∞) : MemLp (u i) q volume :=
    (hu i).continuous.memLp_of_hasCompactSupport (huc i)
  have hgradCont (i : ℕ) : Continuous
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (u i)) :=
    PParabolic.FunctionSpaces.Evolution.spatial_gradient_continuous (hu i)
  have hgradCompact (i : ℕ) : HasCompactSupport
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (u i)) :=
    PParabolic.FunctionSpaces.Evolution.spatial_gradient_has_compactsupport (hu i) (huc i)
  have hgradMemLp (i : ℕ) : MemLp
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (u i)) p.q volume :=
    (hgradCont i).memLp_of_hasCompactSupport (hgradCompact i)
  have htimeCont (i : ℕ) : Continuous
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (u i)) := by
    change Continuous (fun z => fderiv ℝ (u i) z (0,1))
    exact (hu i).continuous_fderiv (by norm_num) |>.clm_apply continuous_const
  have htimeCompact (i : ℕ) : HasCompactSupport
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (u i)) := by
    change HasCompactSupport (fun z => fderiv ℝ (u i) z (0,1))
    exact (huc i).fderiv_apply ℝ (0,1)
  have htimeMemLp1 (i : ℕ) : MemLp
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (u i)) 1 volume :=
    (htimeCont i).memLp_of_hasCompactSupport (htimeCompact i)
  have huInt (i : ℕ) : Integrable (u i) volume :=
    memLp_one_iff_integrable.mp (hUiMemLp i 1)
  have htimeInt (i : ℕ) : Integrable
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (u i)) volume :=
    memLp_one_iff_integrable.mp (htimeMemLp1 i)
  have hρ'cont : Continuous (deriv ρ) := hρ.continuous_deriv (by norm_num)
  have hρ'compact : HasCompactSupport (deriv ρ) := hρc.deriv
  have hρ'mass : 0 < ∫ s : ℝ, |deriv ρ s| :=
    PParabolic.FunctionSpaces.Evolution.derivative_kernel_mass_pos hρ hρc hρmass
  let pTwo : PParabolic.Exponent := ⟨2, by norm_num⟩
  have hpTwo : pTwo.q = 2 := by norm_num [pTwo, PParabolic.Exponent.q]
  have hCρ'fMem : MemLp (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (deriv ρ) f) 1 volume := by
    apply memLp_one_iff_integrable.mpr
    have hi := PParabolic.Regularity.Internal.LocalEnergy.Weak.integrable_signed_joint_time_convolution
      (memLp_one_iff_integrable.mp hf1)
      (hρ'cont.integrable_of_hasCompactSupport hρ'compact)
    exact hi.1
  have hCρellMem : MemLp Lρ 1 volume := by
    apply memLp_one_iff_integrable.mpr
    have hi := PParabolic.Regularity.Internal.LocalEnergy.Weak.integrable_signed_joint_time_convolution
      (memLp_one_iff_integrable.mp hell1)
      (hρ.continuous.integrable_of_hasCompactSupport hρc)
    exact hi.1
  have hρ'uiMem (i : ℕ) :
      MemLp (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (deriv ρ) (u i)) 1 volume := by
    apply memLp_one_iff_integrable.mpr
    have hi := PParabolic.Regularity.Internal.LocalEnergy.Weak.integrable_signed_joint_time_convolution
      (huInt i) (hρ'cont.integrable_of_hasCompactSupport hρ'compact)
    exact hi.1
  have hFρMem : MemLp Fρ p.q volume :=
    PParabolic.FunctionSpaces.Evolution.time_convolution_memLp p hf hρ.continuous hρc hρn hρmass
  have hvalueBound (i : ℕ) : eLpNorm (V i - Fρ) p.q volume ≤
      eLpNorm (u i - f) p.q volume := by
    change eLpNorm (fun z => PParabolic.FunctionSpaces.Evolution.timeKernelConvolution ρ (u i) z -
      PParabolic.FunctionSpaces.Evolution.timeKernelConvolution ρ f z) p.q volume ≤ eLpNorm (u i-f) p.q volume
    exact PParabolic.FunctionSpaces.Evolution.time_convolution_difference_le p (hUiMemLp i p.q) hf
      hρ.continuous hρc hρn hρmass
  have hvalueLimit : Tendsto (fun i => eLpNorm (V i - Fρ) p.q volume)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvalp
      (fun _ => zero_le)
    intro i
    exact hvalueBound i
  have hgradientFormula (i : ℕ) (z : PParabolic.Space n × ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (V i) z =
        PParabolic.FunctionSpaces.Evolution.timeKernelConvolutionVector ρ
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (u i)) z := by
    exact PParabolic.FunctionSpaces.Evolution.spatial_gradient_formula (u i) (hu i) (huc i) (hus i) ρ hρ hρc z
  have hgradientBound (i : ℕ) : eLpNorm
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (V i) - Gρ) p.q volume ≤
        eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (u i) - g)
          p.q volume := by
    calc
      _ = eLpNorm
          (PParabolic.FunctionSpaces.Evolution.timeKernelConvolutionVector ρ
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (u i)) -
            PParabolic.FunctionSpaces.Evolution.timeKernelConvolutionVector ρ g) p.q volume := by
          apply eLpNorm_congr_ae
          filter_upwards with z
          simp only [Gρ, Pi.sub_apply, hgradientFormula]
      _ ≤ _ := PParabolic.FunctionSpaces.Evolution.time_convolution_difference_le p (hgradMemLp i) hg
        hρ.continuous hρc hρn hρmass
  have hgradientLimit : Tendsto (fun i => eLpNorm
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (V i) - Gρ) p.q volume)
        atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgrad
      (fun _ => zero_le)
    intro i
    exact hgradientBound i
  have hkernelSeq (i : ℕ) (z : PParabolic.Space n × ℝ) :
      PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (deriv ρ) (u i) z =
        PParabolic.FunctionSpaces.Evolution.timeKernelConvolution ρ
          (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (u i)) z :=
    PParabolic.FunctionSpaces.Evolution.kernel_derivative_identity (u i) (hu i) (huIcc i) ρ hρ hρc z
  have htimeFormula (i : ℕ) (z : PParabolic.Space n × ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (V i) z =
        PParabolic.FunctionSpaces.Evolution.timeKernelConvolution ρ
          (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (u i)) z :=
    PParabolic.FunctionSpaces.Evolution.time_derivative_formula (u i) (hu i) (huc i) (hus i) ρ hρ z
  have hCρ'lim : Tendsto (fun i => eLpNorm
      (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (deriv ρ) (u i) -
        PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (deriv ρ) f) 1 volume) atTop (𝓝 0) :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_fixed_time_kernel_sub_one
      (fun i => huInt i) (memLp_one_iff_integrable.mp hf1) hval1 hρ'cont hρ'compact
  have hCρtimeLim : Tendsto (fun i => eLpNorm
      (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution ρ
        (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (u i)) - Lρ)
        1 volume) atTop (𝓝 0) :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_fixed_time_kernel_sub_one
      (fun i => htimeInt i) (memLp_one_iff_integrable.mp hell1) htime
      hρ.continuous hρc
  have hCρ'lim' : Tendsto (fun i => eLpNorm
      (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (deriv ρ) f -
        PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (deriv ρ) (u i)) 1 volume) atTop (𝓝 0) := by
    apply Tendsto.congr' ?_ hCρ'lim
    filter_upwards with i
    calc
      _ = eLpNorm (-(PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (deriv ρ) f -
          PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (deriv ρ) (u i))) 1 volume := by
        congr 1
        funext z
        simp only [Pi.neg_apply, Pi.sub_apply]
        ring
      _ = _ := by rw [eLpNorm_neg]
  have hidentityNorm : eLpNorm
      (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (deriv ρ) f - Lρ) 1 volume = 0 := by
    let A := PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (deriv ρ) f
    let B := Lρ
    let Ai := fun i => PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (deriv ρ) (u i)
    have hAiB (i : ℕ) : eLpNorm (Ai i - B) 1 volume =
        eLpNorm (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution ρ
          (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (u i)) - B) 1 volume := by
      apply eLpNorm_congr_ae
      filter_upwards with z
      simp only [Ai, B]
      exact congrArg (fun y : ℝ => y-Lρ z) (hkernelSeq i z)
    have hlimAiB : Tendsto (fun i => eLpNorm (Ai i - B) 1 volume) atTop (𝓝 0) := by
      apply Tendsto.congr' ?_ hCρtimeLim
      filter_upwards with i
      exact (hAiB i).symm
    have hlimAAi : Tendsto (fun i => eLpNorm (A - Ai i) 1 volume) atTop (𝓝 0) := by
      apply Tendsto.congr' ?_ hCρ'lim'
      filter_upwards with i
      simp only [A, Ai]
    have hsum : Tendsto (fun i => eLpNorm (A - Ai i) 1 volume +
        eLpNorm (Ai i - B) 1 volume) atTop (𝓝 0) := by
      simpa using hlimAAi.add hlimAiB
    have htri (i : ℕ) : eLpNorm (A-B) 1 volume ≤
        eLpNorm (A-Ai i) 1 volume + eLpNorm (Ai i-B) 1 volume := by
      have hadd := eLpNorm_add_le ((hCρ'fMem.sub (hρ'uiMem i)).1)
        ((hρ'uiMem i).sub hCρellMem).1 (by norm_num : (1:ℝ≥0∞) ≤ 1)
      have heq : A-B = (A-Ai i) + (Ai i-B) := by
        funext z
        simp only [Pi.add_apply, Pi.sub_apply]
        ring
      calc
        eLpNorm (A-B) 1 volume = eLpNorm ((A-Ai i)+(Ai i-B)) 1 volume := by rw [heq]
        _ ≤ _ := hadd
    have hconst : Tendsto (fun _ : ℕ => eLpNorm (A-B) 1 volume) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
        (fun _ => zero_le) htri
    exact tendsto_nhds_unique tendsto_const_nhds hconst
  have hidentity : PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (deriv ρ) f =ᵐ[volume] Lρ := by
    have hsubmem := hCρ'fMem.sub hCρellMem
    have hzero := (eLpNorm_eq_zero_iff hsubmem.1 one_ne_zero).mp hidentityNorm
    filter_upwards [hzero] with z hz
    exact sub_eq_zero.mp hz
  have hUiTwo (i : ℕ) : MemLp (u i) 2 volume := hUiMemLp i 2
  have hkernelL2Bound (i : ℕ) :
      eLpNorm (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (deriv ρ) (u i) -
        PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (deriv ρ) f) 2 volume ≤
      ENNReal.ofReal (∫ s : ℝ, |deriv ρ s|) * eLpNorm (u i - f) 2 volume := by
    have hUiDiff : MemLp (u i-f) pTwo.q volume := by
      simpa only [hpTwo] using (hUiTwo i).sub hf2
    have hsigned := PParabolic.FunctionSpaces.Evolution.signed_time_convolution_bound pTwo
      hUiDiff hρ'cont hρ'compact hρ'mass
    have hae := PParabolic.FunctionSpaces.Evolution.signed_time_convolution_sub_ae (huInt i)
      (memLp_one_iff_integrable.mp hf1) hρ'cont hρ'compact
    calc
      _ = eLpNorm (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (deriv ρ) (u i-f)) pTwo.q volume := by
        rw [hpTwo]
        exact (eLpNorm_congr_ae hae).symm
      _ ≤ ENNReal.ofReal (∫ s : ℝ, |deriv ρ s|) *
          eLpNorm (u i-f) pTwo.q volume := hsigned.2
      _ = _ := by rw [hpTwo]
  have hL2upper : Tendsto (fun i =>
      ENNReal.ofReal (∫ s : ℝ, |deriv ρ s|) * eLpNorm (u i-f) 2 volume)
      atTop (𝓝 0) := by
    have hfac : ENNReal.ofReal (∫ s : ℝ, |deriv ρ s|) ≠ ∞ := ENNReal.ofReal_ne_top
    simpa only [mul_comm, zero_mul] using
      ENNReal.Tendsto.mul_const hval2 (Or.inr hfac)
  have hL2kernelLimit : Tendsto (fun i => eLpNorm
      (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (deriv ρ) (u i) -
        PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (deriv ρ) f) 2 volume) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL2upper
      (fun _ => zero_le)
    intro i
    exact hkernelL2Bound i
  have htimeDiffAE (i : ℕ) :
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (V i) - Lρ) =ᵐ[volume]
        (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (deriv ρ) (u i) -
          PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (deriv ρ) f) := by
    filter_upwards [hidentity] with z hz
    simp only [Pi.sub_apply]
    calc
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (V i) z - Lρ z =
          PParabolic.FunctionSpaces.Evolution.timeKernelConvolution ρ
            (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (u i)) z - Lρ z :=
        congrArg (fun x : ℝ => x-Lρ z) (htimeFormula i z)
      _ = PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (deriv ρ) (u i) z - Lρ z :=
        congrArg (fun x : ℝ => x-Lρ z) (hkernelSeq i z).symm
      _ = PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (deriv ρ) (u i) z -
          PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (deriv ρ) f z :=
        congrArg (fun y : ℝ => PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (deriv ρ) (u i) z-y) hz.symm
  have htimeLimit : Tendsto (fun i => eLpNorm
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (V i) - Lρ) 2 volume)
      atTop (𝓝 0) := by
    apply Tendsto.congr' ?_ hL2kernelLimit
    filter_upwards with i
    exact (eLpNorm_congr_ae (htimeDiffAE i)).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (PParabolic.FunctionSpaces.Evolution.timeKernelConvolution ρ (u i)) :=
      PParabolic.FunctionSpaces.Evolution.time_convolution_contDiff (u i) (hu i) (huc i) (huIcc i) ρ hρ
    obtain ⟨hcompact, hsupport⟩ :=
      PParabolic.FunctionSpaces.Evolution.time_convolution_has_compactsupport (u i) (huc i) (hus i) ρ hρs
    exact ⟨hsm, hcompact, hsupport⟩
  · simpa only [V, Fρ] using hvalueLimit
  · simpa only [V, Gρ] using hgradientLimit
  · simpa only [V, Lρ] using htimeLimit

end PParabolic.FunctionSpaces.Evolution
