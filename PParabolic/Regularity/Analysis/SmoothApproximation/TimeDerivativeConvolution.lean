/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Analysis.SmoothApproximation.TimeConvolutionL1
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal Topology Convolution BoundedContinuousFunction
namespace Wiener.LocalEnergy.Weak

private theorem time_convolution_derivative_eq_of_weak_identity {n : ℕ} (p : PParabolic.Exponent)
    {f h : PParabolic.Space n × ℝ → ℝ} (hfp : MemLp f p.q volume)
    (hf : Integrable f volume) (hh : Integrable h volume)
    {M : ℝ} (hfM : ∀ᵐ z ∂volume, ‖f z‖ ≤ M)
    (htime : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ z, f z*fderiv ℝ φ z (0,1)) = -(∫ z, h z*φ z))
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ) :
    (fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, deriv κ s*f (z.1,z.2-s)) =ᵐ[volume]
      (fun z => ∫ s : ℝ, κ s*h (z.1,z.2-s)) := by
  let V := fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, κ s*f (z.1,z.2-s)
  let D := fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, deriv κ s*f (z.1,z.2-s)
  let H := fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, κ s*h (z.1,z.2-s)
  have hkI : Integrable κ volume := hκ.continuous.integrable_of_hasCompactSupport hcκ
  have hdkI : Integrable (deriv κ) volume :=
    (hκ.continuous_deriv (by norm_num)).integrable_of_hasCompactSupport hcκ.deriv
  have hDI : Integrable D volume := (PParabolic.Regularity.Internal.LocalEnergy.Weak.integrable_signed_joint_time_convolution hf hdkI).1
  have hHI : Integrable H volume := (PParabolic.Regularity.Internal.LocalEnergy.Weak.integrable_signed_joint_time_convolution hh hkI).1
  have hpair (q : PParabolic.Space n × ℝ → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
      (hcq : HasCompactSupport q) : (∫ z, D z*q z) = ∫ z, H z*q z := by
    let qt := PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q
    have hqt : Continuous qt := (hq.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hcqt : HasCompactSupport qt := hcq.fderiv_apply ℝ (0,1)
    obtain ⟨C,hC⟩ := hq.continuous.norm.bddAbove_range_of_hasCompactSupport hcq.norm
    let qb : (PParabolic.Space n × ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      q hq.continuous C (fun z => hC (mem_range_self z))
    obtain ⟨Ct,hCt⟩ := hqt.norm.bddAbove_range_of_hasCompactSupport hcqt.norm
    let qtb : (PParabolic.Space n × ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      qt hqt Ct (fun z => hCt (mem_range_self z))
    have hby0 := PParabolic.Regularity.Internal.LocalEnergy.Weak.integral_global_convolution_time_test p hfp hfM hκ hcκ
      (h := 1) (by norm_num) q hq hcq
    have hby : (∫ z, D z*q z) = -(∫ z, V z*qt z) := by
      simpa only [PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolution,PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolutionDerivative,inv_one,
        one_pow,one_mul,div_one] using hby0.2.2
    have hIf := (PParabolic.Regularity.Internal.LocalEnergy.Weak.integral_joint_time_convolution_mul hf hkI qtb).2.2
    have hIh := (PParabolic.Regularity.Internal.LocalEnergy.Weak.integral_joint_time_convolution_mul hh hkI qb).2.2
    have hshift (s : ℝ) : (∫ z : PParabolic.Space n × ℝ, f z*qt (z.1,z.2+s)) =
        -(∫ z : PParabolic.Space n × ℝ, h z*q (z.1,z.2+s)) := by
      let σ := Homeomorph.addRight ((0,s) : PParabolic.Space n × ℝ)
      have hσ (z : PParabolic.Space n × ℝ) : σ z = (z.1,z.2+s) := Prod.ext (add_zero z.1) rfl
      have hd (z : PParabolic.Space n × ℝ) : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (q ∘ σ) z = qt (z.1,z.2+s) := by
        change fderiv ℝ (fun y => q (y+(0,s))) z (0,1) = _
        rw [fderiv_comp_add_right]
        have hadd : z+(0,s) = (z.1,z.2+s) := Prod.ext (add_zero z.1) rfl
        rw [hadd]
        rfl
      have he := htime (q ∘ σ) (hq.comp (contDiff_id.add contDiff_const))
        (hcq.comp_homeomorph σ)
      change (∫ z, f z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (q ∘ σ) z) = -(∫ z, h z*(q ∘ σ) z) at he
      simpa only [hd,Function.comp_apply,hσ] using he
    calc
      _ = -(∫ z, V z*qt z) := hby
      _ = -(∫ s : ℝ, κ s*(∫ z : PParabolic.Space n × ℝ, f z*qt (z.1,z.2+s))) := congrArg Neg.neg hIf
      _ = ∫ s : ℝ, κ s*(∫ z : PParabolic.Space n × ℝ, h z*q (z.1,z.2+s)) := by
        simp_rw [hshift,mul_neg,integral_neg,neg_neg]
      _ = _ := hIh.symm
  have hzero : ∀ᵐ z ∂volume, z ∈ (univ : Set (PParabolic.Space n × ℝ)) → D z-H z = 0 := by
    apply isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hDI.sub hHI).locallyIntegrable.locallyIntegrableOn univ)
    intro q hq hcq _hsq
    obtain ⟨C,hC⟩ := hq.continuous.norm.bddAbove_range_of_hasCompactSupport hcq.norm
    have hqM : MemLp q ∞ volume := memLp_top_of_bound hq.continuous.aestronglyMeasurable
      C (Eventually.of_forall fun z => hC (mem_range_self z))
    have hiD : Integrable (fun z => D z*q z) volume := by
      have hi := hDI.smul_of_top_right hqM
      change Integrable (fun z => q z*D z) volume at hi
      simpa only [mul_comm] using hi
    have hiH : Integrable (fun z => H z*q z) volume := by
      have hi := hHI.smul_of_top_right hqM
      change Integrable (fun z => q z*H z) volume at hi
      simpa only [mul_comm] using hi
    change (∫ z, q z*(D z-H z)) = 0
    have hefun : (fun z => q z*(D z-H z)) = (fun z => D z*q z-H z*q z) := by
      funext z
      ring
    rw [hefun,integral_sub hiD hiH,hpair q hq hcq,sub_self]
  filter_upwards [hzero] with z hz
  exact sub_eq_zero.mp (hz (mem_univ _))

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_time_convolution_derivative_sub_one {n : ℕ} (p : PParabolic.Exponent)
    {f h : PParabolic.Space n × ℝ → ℝ} (hfp : MemLp f p.q volume)
    (hf : Integrable f volume) (hh : Integrable h volume)
    {M : ℝ} (hfM : ∀ᵐ z ∂volume, ‖f z‖ ≤ M)
    (htime : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ z, f z*fderiv ℝ φ z (0,1)) = -(∫ z, h z*φ z))
    {κ : ℕ → ℝ → ℝ} {r : ℕ → ℝ}
    (hκ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (κ j)) (hcκ : ∀ j, HasCompactSupport (κ j))
    (hκn : ∀ j s, 0 ≤ κ j s) (hκi : ∀ j, ∫ s, κ j s = 1)
    (hr : Tendsto r atTop (𝓝 0)) (hκr : ∀ j s, κ j s ≠ 0 → |s| ≤ r j) :
    Tendsto (fun j => eLpNorm (fun z : PParabolic.Space n × ℝ =>
      (∫ s : ℝ, deriv (κ j) s*f (z.1,z.2-s))-h z) 1 volume) atTop (𝓝 0) := by
  have hhp : Integrable h ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hh
  have ht := PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_time_convolution_sub_one (volume : Measure (PParabolic.Space n))
    hhp (fun j => (hκ j).continuous) hcκ hκn hκi hr hκr
  rw [← Measure.volume_eq_prod] at ht
  apply ht.congr
  intro j
  have he := Wiener.LocalEnergy.Weak.time_convolution_derivative_eq_of_weak_identity p hfp hf hh hfM htime (hκ j) (hcκ j)
  apply (eLpNorm_congr_ae ?_).symm
  filter_upwards [he] with z hz
  exact congrArg (fun a : ℝ => a-h z) hz

end Wiener.LocalEnergy.Weak
end
