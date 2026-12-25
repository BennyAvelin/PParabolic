/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.LocalEnergy.Weak.BoundedDifferenceSource
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandTimeSmoothing
public import PParabolic.FunctionSpaces.Sobolev.Poincare.BallMeanL1
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal Topology Convolution
namespace Wiener.LocalEnergy.Weak

private theorem tendsto_eLpNorm_time_translate_sub_one
    {f : ℝ → ℝ} (hf : Integrable f volume) :
    Tendsto (fun s : ℝ => eLpNorm (fun t => f (t-s)-f t) 1 volume)
      (𝓝 0) (𝓝 0) := by
  let hf1 := memLp_one_iff_integrable.mpr hf
  let : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have hc : Continuous (fun s : ℝ =>
      edist ((DomAddAct.mk (-s) : ℝᵈᵃᵃ) +ᵥ hf1.toLp f) (hf1.toLp f)) := by
    fun_prop
  have heq (s : ℝ) :
      edist ((DomAddAct.mk (-s) : ℝᵈᵃᵃ) +ᵥ hf1.toLp f) (hf1.toLp f) =
        eLpNorm (fun t => f (t-s)-f t) 1 volume := by
    rw [DomAddAct.mk_vadd_toLp,Lp.edist_toLp_toLp]
    congr 1
    funext t
    simp only [Pi.sub_apply,vadd_eq_add,sub_eq_add_neg,add_comm (-s)]
  have hz : edist ((DomAddAct.mk (-(0 : ℝ)) : ℝᵈᵃᵃ) +ᵥ hf1.toLp f)
      (hf1.toLp f) = 0 := by simp
  simpa only [hz,heq] using hc.tendsto (0 : ℝ)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.integrable_signed_joint_time_convolution {n : ℕ}
    {f : PParabolic.Space n × ℝ → ℝ} (hf : Integrable f volume)
    {κ : ℝ → ℝ} (hκ : Integrable κ volume) :
    Integrable (fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, κ s*f (z.1,z.2-s)) volume ∧
      (∫ z : PParabolic.Space n × ℝ, ‖∫ s : ℝ, κ s*f (z.1,z.2-s)‖) ≤
        (∫ s : ℝ, ‖κ s‖)*(∫ z : PParabolic.Space n × ℝ, ‖f z‖) := by
  have hfp := hf.mul_prod hκ
  rw [Measure.volume_eq_prod] at hfp
  have hs := (PParabolic.Regularity.Internal.LocalEnergy.Weak.measurePreserving_joint_time_sub (volume : Measure (PParabolic.Space n))
    (volume : Measure ℝ)).integrable_comp_of_integrable hfp
  rw [← Measure.volume_eq_prod] at hs
  have hI : Integrable (fun z : (PParabolic.Space n × ℝ) × ℝ =>
      κ z.2*f (z.1.1,z.1.2-z.2)) (volume.prod volume) := by
    simpa only [Function.comp_def,mul_comm] using hs
  have hV := hI.integral_prod_left
  refine ⟨hV,?_⟩
  calc
    _ ≤ ∫ z : PParabolic.Space n × ℝ, ∫ s : ℝ, ‖κ s*f (z.1,z.2-s)‖ :=
      integral_mono_ae hV.norm hI.norm.integral_prod_left
        (Eventually.of_forall fun _ => norm_integral_le_integral_norm _)
    _ = ∫ s : ℝ, ∫ z : PParabolic.Space n × ℝ, ‖κ s*f (z.1,z.2-s)‖ :=
      integral_integral_swap hI.norm
    _ = ∫ s : ℝ, ‖κ s‖*(∫ z : PParabolic.Space n × ℝ, ‖f z‖) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro s
      simp_rw [norm_mul]
      rw [integral_const_mul]
      congr 1
      have hm := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving
        (volume : Measure (PParabolic.Space n)) (-s)
      have hemb : MeasurableEmbedding (fun z : PParabolic.Space n × ℝ => (z.1,z.2+(-s))) :=
        ((MeasurableEquiv.refl (PParabolic.Space n)).prodCongr (MeasurableEquiv.addRight (-s))).measurableEmbedding
      have he := hm.integral_comp hemb (fun z : PParabolic.Space n × ℝ => ‖f z‖)
      simpa only [← Measure.volume_eq_prod,sub_eq_add_neg] using he
    _ = _ := by rw [integral_mul_const]

private theorem eLpNorm_signed_joint_time_convolution_one_le {n : ℕ}
    {f : PParabolic.Space n × ℝ → ℝ} (hf : Integrable f volume)
    {κ : ℝ → ℝ} (hκ : Integrable κ volume) :
    eLpNorm (fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, κ s*f (z.1,z.2-s)) 1 volume ≤
      eLpNorm κ 1 volume * eLpNorm f 1 volume := by
  obtain ⟨hV,hbound⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.integrable_signed_joint_time_convolution hf hκ
  rw [eLpNorm_one_eq_lintegral_eNorm hV.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hV,
    eLpNorm_one_eq_lintegral_eNorm hκ.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hκ,
    eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hf,
    ← ENNReal.ofReal_mul (integral_nonneg fun _ => norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hbound

private theorem eLpNorm_time_convolution_sub_one_le
    {f : ℝ → ℝ} (hf : Integrable f volume)
    {κ : ℝ → ℝ} (hc : Continuous κ) (hs : HasCompactSupport κ)
    (hn : ∀ s, 0 ≤ κ s) (hi : ∫ s, κ s = 1) {C : ℝ≥0∞}
    (hC : ∀ s, κ s ≠ 0 → eLpNorm (fun t => f (t-s)-f t) 1 volume ≤ C) :
    eLpNorm (fun t => (∫ s, κ s*f (t-s))-f t) 1 volume ≤ C := by
  let ν := volume.withDensity (fun s => ENNReal.ofReal (κ s))
  let : IsProbabilityMeasure ν := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_scalar_kernel_probability hc hs hn hi
  have hm := hf.1.comp_fst.comp_measurePreserving (measurePreserving_sub_prod volume ν)
  have hprod := hm.sub hf.1.comp_fst
  have hb := PParabolic.FunctionSpaces.Internal.SpatialLpMollification.eLpNorm_one_integral_le hprod (C := C) ?_
  · have he (t : ℝ) : (∫ s, (f (t-s)-f t) ∂ν) = (∫ s, κ s*f (t-s))-f t := by
      rw [PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_scalar_kernel_integral hc hn]
      simp_rw [smul_eq_mul,mul_sub]
      have hex : Integrable (fun s => κ s*f (t-s)) volume :=
        hs.convolutionExists_left (lsmul ℝ ℝ) hc hf.locallyIntegrable t
      rw [integral_sub hex ((hc.integrable_of_hasCompactSupport hs).mul_const (f t)),
        integral_mul_const,hi,one_mul]
    simpa only [Pi.sub_apply,Function.comp_def,he] using hb
  · apply (ae_withDensity_iff hc.measurable.ennreal_ofReal).2
    exact Eventually.of_forall fun s hs' =>
      hC s (fun hz => hs' (by simp only [hz,ENNReal.ofReal_zero]))

private theorem tendsto_eLpNorm_time_convolution_sub_one {ι : Type*} {l : Filter ι}
    {f : ℝ → ℝ} (hf : Integrable f volume)
    {κ : ι → ℝ → ℝ} {r : ι → ℝ}
    (hc : ∀ i, Continuous (κ i)) (hs : ∀ i, HasCompactSupport (κ i))
    (hn : ∀ i s, 0 ≤ κ i s) (hi : ∀ i, ∫ s, κ i s = 1)
    (hr : Tendsto r l (𝓝 0)) (hκr : ∀ i s, κ i s ≠ 0 → |s| ≤ r i) :
    Tendsto (fun i => eLpNorm (fun t => (∫ s, κ i s*f (t-s))-f t) 1 volume)
      l (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  have ht := (tendsto_eLpNorm_time_translate_sub_one hf).eventually (gt_mem_nhds hε)
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.1 ht
  have hw : ∀ᶠ i in l, r i < δ := hr.eventually (gt_mem_nhds hδ)
  filter_upwards [hw] with i hwi
  exact eLpNorm_time_convolution_sub_one_le hf (hc i) (hs i) (hn i) (hi i) fun s hsi =>
    (hd (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using
      (hκr i s hsi).trans_lt hwi)).le

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_time_convolution_sub_one
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    {f : α × ℝ → ℝ} (hf : Integrable f (μ.prod volume))
    {κ : ℕ → ℝ → ℝ} {r : ℕ → ℝ}
    (hc : ∀ j, Continuous (κ j)) (hs : ∀ j, HasCompactSupport (κ j))
    (hn : ∀ j s, 0 ≤ κ j s) (hi : ∀ j, ∫ s, κ j s = 1)
    (hr : Tendsto r atTop (𝓝 0)) (hκr : ∀ j s, κ j s ≠ 0 → |s| ≤ r j) :
    Tendsto (fun j => eLpNorm (fun z : α × ℝ =>
      (∫ s, κ j s*f (z.1,z.2-s))-f z) 1 (μ.prod volume)) atTop (𝓝 0) := by
  let A := fun j (z : α × ℝ) => ∫ s, κ j s*f (z.1,z.2-s)
  have hA (j : ℕ) : MemLp (A j) 1 (μ.prod volume) := by
    simpa only [smul_eq_mul] using
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution_one μ hf (hc j) (hs j) (hn j) (hi j)).1
  have hsection {g : ℝ → ℝ} (hg : Integrable g volume) (j : ℕ) :
      AEStronglyMeasurable (fun t => (∫ s, κ j s * g (t-s)) - g t) volume :=
    (((hc j).integrable_of_hasCompactSupport (hs j)).aestronglyMeasurable.convolution
      (lsmul ℝ ℝ) hg.aestronglyMeasurable).sub hg.aestronglyMeasurable
  let P := fun j x => ∫⁻ t : ℝ, ‖A j (x,t)-f (x,t)‖ₑ
  let B := fun x => (2 : ℝ≥0∞)*(∫⁻ t : ℝ, ‖f (x,t)‖ₑ)
  have hPm (j : ℕ) : AEMeasurable (P j) μ :=
    (((hA j).aestronglyMeasurable.sub hf.aestronglyMeasurable).enorm).lintegral_prod_right'
  have hBfin : ∫⁻ x, B x ∂μ ≠ (∞ : ℝ≥0∞) := by
    rw [lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞),
      ← lintegral_prod _ hf.1.enorm]
    exact ENNReal.mul_ne_top (by norm_num) hf.2.ne
  have hbound (j : ℕ) : P j ≤ᵐ[μ] B := by
    filter_upwards [hf.prod_right_ae] with x hx
    change (∫⁻ t : ℝ, ‖(∫ s, κ j s*f (x,t-s))-f (x,t)‖ₑ) ≤
      2*(∫⁻ t : ℝ, ‖f (x,t)‖ₑ)
    rw [← eLpNorm_one_eq_lintegral_eNorm (hsection hx j),
      ← eLpNorm_one_eq_lintegral_eNorm hx.aestronglyMeasurable]
    apply Wiener.LocalEnergy.Weak.eLpNorm_time_convolution_sub_one_le hx (hc j) (hs j) (hn j) (hi j)
    intro s _hs
    have hmem := memLp_one_iff_integrable.mpr hx
    calc
      _ ≤ eLpNorm (fun t => f (x,t-s)) 1 volume+eLpNorm (fun t => f (x,t)) 1 volume :=
        eLpNorm_sub_le le_rfl
      _ = 2*eLpNorm (fun t => f (x,t)) 1 volume := by
        have he : eLpNorm (fun t => f (x,t-s)) 1 volume =
            eLpNorm (fun t => f (x,t)) 1 volume :=
          eLpNorm_comp_measurePreserving hmem.aestronglyMeasurable (measurePreserving_sub_right volume s)
        rw [he,two_mul]
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun j => P j x) atTop (𝓝 0) := by
    filter_upwards [hf.prod_right_ae] with x hx
    apply (Wiener.LocalEnergy.Weak.tendsto_eLpNorm_time_convolution_sub_one hx hc hs hn hi hr hκr).congr
    intro j
    exact eLpNorm_one_eq_lintegral_eNorm (hsection hx j)
  have hlin : Tendsto (fun j => ∫⁻ x, P j x ∂μ) atTop (𝓝 0) := by
    simpa only [lintegral_zero] using
      tendsto_lintegral_of_dominated_convergence' B hPm hbound hBfin hlim
  have heq (j : ℕ) : eLpNorm (fun z => A j z-f z) 1 (μ.prod volume) =
      ∫⁻ x, P j x ∂μ := by
    have hm : AEStronglyMeasurable (fun z => A j z - f z) (μ.prod volume) :=
      (hA j).aestronglyMeasurable.sub hf.aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm hm]
    exact lintegral_prod _ (((hA j).aestronglyMeasurable.sub hf.aestronglyMeasurable).enorm)
  simpa only [← heq] using hlin

private theorem signed_joint_time_convolution_sub_ae {n : ℕ}
    {f g : PParabolic.Space n × ℝ → ℝ} (hf : Integrable f volume) (hg : Integrable g volume)
    {κ : ℝ → ℝ} (hc : Continuous κ) (hs : HasCompactSupport κ) :
    (fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, κ s*(f (z.1,z.2-s)-g (z.1,z.2-s))) =ᵐ[volume]
      (fun z => (∫ s : ℝ, κ s*f (z.1,z.2-s))-(∫ s : ℝ, κ s*g (z.1,z.2-s))) := by
  have hfp : Integrable f ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hf
  have hgp : Integrable g ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hg
  have hx : ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), ∀ t : ℝ,
      (∫ s : ℝ, κ s*(f (x,t-s)-g (x,t-s))) =
        (∫ s : ℝ, κ s*f (x,t-s))-(∫ s : ℝ, κ s*g (x,t-s)) := by
    filter_upwards [hfp.prod_right_ae,hgp.prod_right_ae] with x hfx hgx
    intro t
    have hIf : Integrable (fun s : ℝ => κ s*f (x,t-s)) volume :=
      hs.convolutionExists_left (lsmul ℝ ℝ) hc hfx.locallyIntegrable t
    have hIg : Integrable (fun s : ℝ => κ s*g (x,t-s)) volume :=
      hs.convolutionExists_left (lsmul ℝ ℝ) hc hgx.locallyIntegrable t
    simp_rw [mul_sub]
    exact integral_sub hIf hIg
  have hz := (Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure (PParabolic.Space n))) (ν := (volume : Measure ℝ))).ae hx
  rw [← Measure.volume_eq_prod] at hz
  filter_upwards [hz] with z hzx
  exact hzx z.2

private theorem eLpNorm_signed_joint_time_convolution_sub_one_le {n : ℕ}
    {f g : PParabolic.Space n × ℝ → ℝ} (hf : Integrable f volume) (hg : Integrable g volume)
    {κ : ℝ → ℝ} (hc : Continuous κ) (hs : HasCompactSupport κ) :
    eLpNorm (fun z : PParabolic.Space n × ℝ => (∫ s : ℝ, κ s*f (z.1,z.2-s))-
      (∫ s : ℝ, κ s*g (z.1,z.2-s))) 1 volume ≤
      eLpNorm κ 1 volume * eLpNorm (fun z => f z-g z) 1 volume := by
  have he := signed_joint_time_convolution_sub_ae hf hg hc hs
  have hb := eLpNorm_signed_joint_time_convolution_one_le (hf.sub hg)
    (hc.integrable_of_hasCompactSupport hs)
  exact (eLpNorm_congr_ae he).symm.trans_le hb

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_fixed_time_kernel_sub_one {n : ℕ}
    {ι : Type*} {l : Filter ι} {f : ι → PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → ℝ}
    (hf : ∀ i, Integrable (f i) volume) (hg : Integrable g volume)
    (hlim : Tendsto (fun i => eLpNorm (fun z => f i z-g z) 1 volume) l (𝓝 0))
    {κ : ℝ → ℝ} (hc : Continuous κ) (hs : HasCompactSupport κ) :
    Tendsto (fun i => eLpNorm (fun z : PParabolic.Space n × ℝ =>
      (∫ s : ℝ, κ s*f i (z.1,z.2-s))-(∫ s : ℝ, κ s*g (z.1,z.2-s))) 1 volume)
      l (𝓝 0) := by
  have hfin : eLpNorm κ 1 volume ≠ ∞ :=
    (memLp_one_iff_integrable.mpr (hc.integrable_of_hasCompactSupport hs)).eLpNorm_ne_top
  have ht := ENNReal.Tendsto.mul_const hlim (Or.inr hfin)
  simp only [zero_mul] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
  intro i
  simpa only [mul_comm] using Wiener.LocalEnergy.Weak.eLpNorm_signed_joint_time_convolution_sub_one_le (hf i) hg hc hs

end Wiener.LocalEnergy.Weak
end
