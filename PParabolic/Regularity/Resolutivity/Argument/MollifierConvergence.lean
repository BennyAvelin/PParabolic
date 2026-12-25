/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.LocalEnergy.Weak.BoundedDifferenceSource
public import PParabolic.Equation.Weak.WeakMinLimit
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity

public section
noncomputable section
open Set MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal Topology Convolution
namespace Wiener.Resolutivity
open Wiener.LocalEnergy.Weak

private theorem signed_time_convolution_memLp {n : ℕ} (p : PParabolic.Exponent)
    {f : PParabolic.Space n × ℝ → ℝ} (hf : MemLp f p.q volume)
    {d k : ℝ → ℝ} (hd : Continuous d) (hds : HasCompactSupport d)
    (hk : Continuous k) (hks : HasCompactSupport k)
    (hkn : ∀ s, 0 ≤ k s) (hki : ∫ s, k s = 1) :
    MemLp (fun z : PParabolic.Space n × ℝ => ∫ s, d s * f (z.1,z.2-s)) p.q volume := by
  let C := 1 + ∫ s, ‖d s‖
  let w : ℝ → ℝ := fun s => C⁻¹ * (‖d s‖ + k s)
  have hC : 0 < C := by
    dsimp [C]
    have hh : 0 ≤ ∫ s, ‖d s‖ := integral_nonneg fun _ => norm_nonneg _
    exact add_pos_of_pos_of_nonneg (by norm_num) hh
  have hwc : Continuous w := continuous_const.mul (hd.norm.add hk)
  have hws : HasCompactSupport w := (hds.norm.add hks).mul_left
  have hwn : ∀ s, 0 ≤ w s := fun s => mul_nonneg (inv_nonneg.mpr hC.le)
    (add_nonneg (norm_nonneg _) (hkn s))
  have hwi : ∫ s, w s = 1 := by
    dsimp only [w]
    rw [integral_const_mul, integral_add (hd.integrable_of_hasCompactSupport hds).norm
      (hk.integrable_of_hasCompactSupport hks), hki]
    change C⁻¹ * ((∫ s, ‖d s‖) + 1) = 1
    have he : (∫ s, ‖d s‖) + 1 = C := by dsimp [C]; ring
    rw [he, inv_mul_cancel₀ hC.ne']
  have hfp : MemLp f p.q ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hf
  have hdom := (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution (volume : Measure (PParabolic.Space n)) p hfp.norm
    hwc hws hwn hwi).1.const_mul C
  have hsm := PParabolic.Regularity.Internal.LocalEnergy.Weak.aestronglyMeasurable_joint_time_sub (volume : Measure (PParabolic.Space n))
    (volume : Measure ℝ) hfp.aestronglyMeasurable
  have hprod : AEStronglyMeasurable (fun z : (PParabolic.Space n × ℝ) × ℝ =>
      d z.2 * f (z.1.1,z.1.2-z.2))
      (((volume : Measure (PParabolic.Space n)).prod volume).prod volume) :=
    (hd.stronglyMeasurable.comp_measurable measurable_snd).aestronglyMeasurable.mul hsm
  have htarget := hprod.integral_prod_right'
  have hdominate : ∀ᵐ z ∂((volume : Measure (PParabolic.Space n)).prod volume),
      ‖∫ s, d s * f (z.1,z.2-s)‖ ≤
        C * ∫ s, w s * ‖f (z.1,z.2-s)‖ := by
    have hsections := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_memLp_time_fibers (volume : Measure (PParabolic.Space n)) p hfp
    have hxs := (Measure.quasiMeasurePreserving_fst
      (μ := (volume : Measure (PParabolic.Space n))) (ν := (volume : Measure ℝ))).ae hsections
    filter_upwards [hxs] with z hz
    have hiw : Integrable (fun s => w s * ‖f (z.1,z.2-s)‖) volume :=
      hws.convolutionExists_left (lsmul ℝ ℝ) hwc
        (hz.norm.locallyIntegrable Fact.out) z.2
    have hid : Integrable (fun s => d s * f (z.1,z.2-s)) volume :=
      hds.convolutionExists_left (lsmul ℝ ℝ) hd
        (hz.locallyIntegrable Fact.out) z.2
    have hpoint (s : ℝ) : ‖d s * f (z.1,z.2-s)‖ ≤
        C * (w s * ‖f (z.1,z.2-s)‖) := by
      rw [norm_mul]
      dsimp only [w]
      have he : C * (C⁻¹ * (‖d s‖ + k s) * ‖f (z.1,z.2-s)‖) =
          (‖d s‖ + k s) * ‖f (z.1,z.2-s)‖ := by
        field_simp
      rw [he]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hkn s)) (norm_nonneg _)
    have hle := integral_mono_ae hid.norm (hiw.const_mul C) (Eventually.of_forall hpoint)
    have hnrm := norm_integral_le_integral_norm (μ := (volume : Measure ℝ)) (fun s => d s * f (z.1,z.2-s))
    rw [integral_const_mul] at hle
    exact hnrm.trans hle
  have h := hdom.mono' htarget hdominate
  simpa only [← Measure.volume_eq_prod] using h

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.local_mollifier_convergence {n : ℕ} (p : PParabolic.Exponent)
    {U C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hCC' : C ⊆ C') (hC'U : C' ⊆ U) {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hn : ∀ t, 0 ≤ κ t) (hi : ∫ t, κ t = 1)
    {u : PParabolic.Space n × ℝ → ℝ} {g J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu2 : MemLp u 2 (volume.restrict C')) (hup : MemLp u p.q (volume.restrict C'))
    (hgp : MemLp g p.q (volume.restrict C'))
    (hJ : MemLp J p.dual.q (volume.restrict C')) :
    let wh := fun h (z : PParabolic.Space n × ℝ) => ∫ t : ℝ,
      (h⁻¹*κ (t/h)) * (U.indicator u) (z.1,z.2-t)
    let gh := fun h (z : PParabolic.Space n × ℝ) => ∫ t : ℝ,
      (h⁻¹*κ (t/h)) • (U.indicator g) (z.1,z.2-t)
    let Jh := fun h (z : PParabolic.Space n × ℝ) => ∫ t : ℝ,
      (h⁻¹*κ (t/h)) • (U.indicator J) (z.1,z.2-t)
    let dh := fun h (z : PParabolic.Space n × ℝ) => ∫ t : ℝ,
      (h⁻¹)^2 * deriv κ (t/h) * (U.indicator u) (z.1,z.2-t)
    (∀ h ∈ Ioo 0 h0, MemLp (wh h) 2 (volume.restrict C) ∧
      MemLp (wh h) p.q (volume.restrict C) ∧
      MemLp (gh h) p.q (volume.restrict C) ∧
      MemLp (Jh h) p.dual.q (volume.restrict C) ∧
      MemLp (dh h) 2 (volume.restrict C) ∧
      ∀ᵐ z ∂volume.restrict C, HasDerivAt (fun t => wh h (z.1,t)) (dh h z) z.2) ∧
    Tendsto (fun h => eLpNorm (fun z => wh h z-u z) 2 (volume.restrict C)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => eLpNorm (fun z => wh h z-u z) p.q (volume.restrict C)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => eLpNorm (fun z => gh h z-g z) p.q (volume.restrict C)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => eLpNorm (fun z => Jh h z-J z) p.dual.q (volume.restrict C)) (𝓝[>] 0) (𝓝 0) := by
  let two : PParabolic.Exponent := ⟨2, by norm_num⟩
  have ht2 : two.q = 2 := by simp [two, PParabolic.Exponent.q]
  have hu2' : MemLp u two.q (volume.restrict C') := by rw [ht2]; exact hu2
  have hc2 := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_memLp_tendsto two hC hC' hCC' hC'U hh0 hbuffer
    hc.continuous hs hks hn hi hu2'
  have hcp := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_memLp_tendsto p hC hC' hCC' hC'U hh0 hbuffer
    hc.continuous hs hks hn hi hup
  have hcg := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_memLp_tendsto p hC hC' hCC' hC'U hh0 hbuffer
    hc.continuous hs hks hn hi hgp
  have hcJ := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_memLp_tendsto p.dual hC hC' hCC' hC'U hh0 hbuffer
    hc.continuous hs hks hn hi hJ
  dsimp only at hc2 hcp hcg hcJ ⊢
  rw [ht2] at hc2
  refine ⟨?_, hc2.2, hcp.2, hcg.2, hcJ.2⟩
  intro h hh
  refine ⟨hc2.1 h hh, hcp.1 h hh, hcg.1 h hh, hcJ.1 h hh, ?_⟩
  let v := C'.indicator u
  let d : ℝ → ℝ := fun t => (h⁻¹)^2 * deriv κ (t/h)
  let k : ℝ → ℝ := fun t => h⁻¹ * κ (t/h)
  have hv : MemLp v two.q volume := (memLp_indicator_iff_restrict hC'.measurableSet.nullMeasurableSet).mpr hu2'
  have hk := PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_probability_data hc.continuous hs hn hi hh.1
  have hdc : Continuous d := continuous_const.mul ((hc.continuous_deriv (by simp)).comp (continuous_id.div_const h))
  have hds : HasCompactSupport d := by
    have hs' : HasCompactSupport (fun t : ℝ => deriv κ (t/h)) := by
      simpa only [div_eq_mul_inv,smul_eq_mul,mul_comm] using
        hs.deriv.comp_smul (c := h⁻¹) (inv_ne_zero hh.1.ne')
    exact hs'.mul_left
  have hD := Wiener.Resolutivity.signed_time_convolution_memLp two hv hdc hds hk.1 hk.2.1 hk.2.2.1 hk.2.2.2
  rw [ht2] at hD
  have hwin : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h → (z.1,z.2-t) ∈ C' :=
    fun z hz t ht => hbuffer z hz t (ht.trans hh.2.le)
  have hloc (z : PParabolic.Space n × ℝ) (hz : z ∈ C) :
      (∫ t : ℝ, d t * v (z.1,z.2-t)) =
        ∫ t : ℝ, d t * (U.indicator u) (z.1,z.2-t) := by
    have h1 := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_zero_extension_locality hC'U
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaled_deriv_kernel_support hks hh.1) hwin u z hz
    have h2 := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_zero_extension_locality (Subset.rfl : C' ⊆ C')
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaled_deriv_kernel_support hks hh.1) hwin u z hz
    exact h2.trans h1.symm
  constructor
  · apply (hD.restrict C).ae_eq
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    exact hloc z hz
  · have hvp : MemLp v two.q ((volume : Measure (PParabolic.Space n)).prod volume) := by
      simpa only [← Measure.volume_eq_prod] using hv
    have hxf := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_memLp_time_fibers (volume : Measure (PParabolic.Space n)) two hvp
    have hprod := (Measure.quasiMeasurePreserving_fst
      (μ := (volume : Measure (PParabolic.Space n))) (ν := (volume : Measure ℝ))).ae hxf
    rw [← Measure.volume_eq_prod] at hprod
    filter_upwards [ae_restrict_of_ae hprod, ae_restrict_mem hC.measurableSet] with z hz hzC
    have hd := PParabolic.Regularity.Internal.LocalEnergy.Weak.hasDerivAt_scaled_time_convolution hc hs (hz.locallyIntegrable two.q_one_lt.le) hh.1 z.2
    rw [hloc z hzC] at hd
    exact hd.congr_of_eventuallyEq
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_extension_eventuallyEq hC'U hh hbuffer hks u hzC)
end Wiener.Resolutivity
