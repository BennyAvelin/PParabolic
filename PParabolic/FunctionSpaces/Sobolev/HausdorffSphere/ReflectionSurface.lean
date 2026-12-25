/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.HausdorffSphere.SurfaceMeasure
public import PParabolic.FunctionSpaces.Sobolev.Energy.Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.LIntegral
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular

/-! Literal Hausdorff sphere surface measure and the reflection Jacobian pushforward. -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal Pointwise
namespace Wiener.LocalEnergy.Singular
@[expose] def _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.reflectionSphereArea (n : ℕ) : Measure (PParabolic.Space n) :=
  (n : ℝ≥0∞) • Measure.map (fun x : PParabolic.Space n => (PParabolic.spatialLength x)⁻¹ • x)
    (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 1))
@[expose] def _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.reflectionPoint {n : ℕ} (x : PParabolic.Space n) (z : PParabolic.Space n × ℝ) : PParabolic.Space n :=
  x-(2*(PParabolic.Analysis.Internal.spatialPairing x z.1-z.2)) • z.1
@[expose] def _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.sourceSphereSurface (n : ℕ) : Measure (PParabolic.Space n) :=
  Measure.map (PParabolic.HilbertVec.toVec (n := n))
    ((PParabolic.Analysis.Internal.LocalEnergy.Singular.normalizedEuclideanHausdorff n (n-1)).restrict (Metric.sphere (0 : PParabolic.HilbertVec n) 1))

private theorem map_hilbert_radial_eq_toSphere (n : ℕ) (hn : 0 < n) :
    (n : ℝ≥0∞) • Measure.map (fun x : PParabolic.HilbertVec n => ‖x‖⁻¹ • x)
      (volume.restrict (Metric.ball 0 1)) =
      Measure.map (Subtype.val : Metric.sphere (0 : PParabolic.HilbertVec n) 1 → PParabolic.HilbertVec n)
        (volume : Measure (PParabolic.HilbertVec n)).toSphere := by
  let : Nontrivial (PParabolic.HilbertVec n) := by
    have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    infer_instance
  ext s hs
  rw [Measure.smul_apply, Measure.map_apply (by fun_prop) hs, Measure.restrict_apply (hs.preimage (by fun_prop)),
    Measure.map_apply measurable_subtype_coe hs, Measure.toSphere_apply' _ (hs.preimage measurable_subtype_coe)]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul]
  congr 1
  apply measure_congr
  filter_upwards [ae_iff.mpr (show volume {x : PParabolic.HilbertVec n | ¬ x ≠ 0} = 0 by simp)] with x hx
  have hn0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  change (‖x‖⁻¹ • x ∈ s ∧ x ∈ Metric.ball 0 1) ↔
    x ∈ Ioo (0:ℝ) 1 • (Subtype.val '' (Subtype.val ⁻¹' s : Set (Metric.sphere (0 : PParabolic.HilbertVec n) 1)))
  constructor
  · rintro ⟨hxs,hxb⟩
    have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : PParabolic.HilbertVec n) 1 := by
      simp only [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hn0, inv_mul_cancel₀ hn0.ne']
    exact ⟨‖x‖, ⟨hn0, by simpa using hxb⟩, ‖x‖⁻¹ • x,
      ⟨⟨‖x‖⁻¹ • x, hu⟩, hxs, rfl⟩, by simp [smul_smul, hn0.ne']⟩
  · rintro ⟨r, hr, _, ⟨e, he, rfl⟩, rfl⟩
    have he1 : ‖(e : PParabolic.HilbertVec n)‖ = 1 := norm_eq_of_mem_sphere e
    have hnorm : ‖r • (e : PParabolic.HilbertVec n)‖ = r := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, he1, mul_one]
    constructor
    · simpa only [hnorm, smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul] using (show (e : PParabolic.HilbertVec n) ∈ s from he)
    · simpa only [Metric.mem_ball, dist_zero_right, hnorm] using hr.2

private theorem volume_ofVec_eq_euclidean (n : ℕ) :
    Measure.map (PParabolic.HilbertVec.ofVec (n := n)) (volume : Measure (PParabolic.Space n)) =
      (volume : Measure (PParabolic.HilbertVec n)) :=
  (PiLp.volume_preserving_toLp (Fin n)).map_eq

private theorem map_reflectionSphereArea_ofVec (n : ℕ) (hn : 0 < n) :
    Measure.map (PParabolic.HilbertVec.ofVec (n := n)) (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.reflectionSphereArea n) =
      Measure.map (Subtype.val : Metric.sphere (0 : PParabolic.HilbertVec n) 1 → PParabolic.HilbertVec n)
        (volume : Measure (PParabolic.HilbertVec n)).toSphere := by
  have hm : Measurable (PParabolic.HilbertVec.ofVec (n := n)) := (PParabolic.HilbertVec.ofVecL n).continuous.measurable
  have hr : Measurable (fun x : PParabolic.Space n => (PParabolic.spatialLength x)⁻¹ • x) := by
    have hc : Continuous (PParabolic.spatialLength (n := n)) := by
      simpa only [← PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
    exact hc.measurable.inv.smul measurable_id
  have hb : PParabolic.HilbertVec.ofVec ⁻¹' Metric.ball (0 : PParabolic.HilbertVec n) 1 = PParabolic.euclideanBall 1 := by
    ext x
    simp only [mem_preimage, Metric.mem_ball, dist_zero_right, PParabolic.euclideanBall, mem_ofPred_eq,
      PParabolic.Analysis.spatialLength_eq_norm]
  have hv : Measure.map (PParabolic.HilbertVec.ofVec (n := n)) (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 1)) =
      volume.restrict (Metric.ball (0 : PParabolic.HilbertVec n) 1) := by
    rw [← volume_ofVec_eq_euclidean n, Measure.restrict_map hm Metric.isOpen_ball.measurableSet, hb]
  rw [PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.reflectionSphereArea, Measure.map_smul _ hm.aemeasurable, Measure.map_map hm hr]
  have he : (PParabolic.HilbertVec.ofVec (n := n)) ∘ (fun x : PParabolic.Space n => (PParabolic.spatialLength x)⁻¹ • x) =
      (fun x : PParabolic.HilbertVec n => ‖x‖⁻¹ • x) ∘ PParabolic.HilbertVec.ofVec := by
    funext x
    simp only [Function.comp_apply, PParabolic.Analysis.spatialLength_eq_norm]
    rfl
  rw [he, ← Measure.map_map (by fun_prop) hm, hv]
  exact map_hilbert_radial_eq_toSphere n hn

private theorem reflectionSphereArea_eq_sourceHausdorff (n : ℕ) (hn : 2 ≤ n) :
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.sourceSphereSurface n = PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.reflectionSphereArea n ∧
    Measure.map (PParabolic.HilbertVec.ofVec (n := n)) (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.reflectionSphereArea n) =
      (PParabolic.Analysis.Internal.LocalEnergy.Singular.normalizedEuclideanHausdorff n (n-1)).restrict (Metric.sphere (0 : PParabolic.HilbertVec n) 1) := by
  have he := (map_reflectionSphereArea_ofVec n (by omega)).trans
    (PParabolic.Analysis.Internal.LocalEnergy.Singular.map_toSphere_eq_normalizedEuclideanHausdorff n hn)
  refine ⟨?_, he⟩
  rw [PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.sourceSphereSurface, ← he, Measure.map_map
    (show Measurable (PParabolic.HilbertVec.toVec (n := n)) from
      (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).measurable)
    (show Measurable (PParabolic.HilbertVec.ofVec (n := n)) from
      (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).measurable)]
  simpa only [Function.comp_def, PParabolic.HilbertVec.toVec_ofVec] using (Measure.map_id' (μ := PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.reflectionSphereArea n))
end Wiener.LocalEnergy.Singular

namespace Wiener.LocalEnergy.Singular
 theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.lintegral_reflection_radius (b : ℝ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ a : ℝ, (2 : ℝ≥0∞) * F (2*(b-a))) = ∫⁻ r : ℝ, F r := by
  have hm : Measure.map (fun a : ℝ => 2*(b-a)) volume =
      (ENNReal.ofReal |(2:ℝ)⁻¹|) • volume := by
    rw [show (fun a : ℝ => 2*(b-a)) = (fun r : ℝ => 2*r) ∘ (fun a => b-a) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop),
      (volume.measurePreserving_sub_left b).map_eq, Real.map_volume_mul_left (by norm_num : (2:ℝ) ≠ 0)]
  have hFm : Measurable (fun a : ℝ => F (2*(b-a))) := hF.comp (by fun_prop)
  rw [lintegral_const_mul _ hFm]
  rw [← lintegral_map hF (by fun_prop), hm, lintegral_smul_measure, smul_eq_mul, ← mul_assoc]
  norm_num [ENNReal.ofReal_div_of_pos]
  rw [ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num), one_mul]

 theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.map_sphere_polar_eq_volume (n : ℕ) (hn : 0 < n) :
    Measure.map (fun z : Metric.sphere (0 : PParabolic.HilbertVec n) 1 × Ioi (0:ℝ) =>
      (z.2 : ℝ) • (z.1 : PParabolic.HilbertVec n))
      ((volume : Measure (PParabolic.HilbertVec n)).toSphere.prod (Measure.volumeIoiPow (n-1))) = volume := by
  let : Nontrivial (PParabolic.HilbertVec n) := by
    have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    infer_instance
  let h := homeomorphUnitSphereProd (PParabolic.HilbertVec n)
  have hp := (volume : Measure (PParabolic.HilbertVec n)).measurePreserving_homeomorphUnitSphereProd
  have he := congrArg (Measure.map (fun z => (h.symm z : PParabolic.HilbertVec n))) hp.map_eq
  rw [Measure.map_map (by fun_prop) h.measurable] at he
  have hid : (fun z => (h.symm z : PParabolic.HilbertVec n)) ∘ h =
      (Subtype.val : ({0}ᶜ : Set (PParabolic.HilbertVec n)) → PParabolic.HilbertVec n) := by
    funext x
    simp only [Function.comp_apply, h.symm_apply_apply]
  rw [hid, map_comap_subtype_coe (measurableSet_singleton 0).compl,
    restrict_compl_singleton] at he
  simpa only [h, homeomorphUnitSphereProd_symm_apply_coe, finrank_euclideanSpace_fin] using he.symm
end Wiener.LocalEnergy.Singular

namespace Wiener.LocalEnergy.Singular
 theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.sourceSphereSurface_eq_map_toSphere (n : ℕ) (hn : 2 ≤ n) :
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.sourceSphereSurface n =
      Measure.map (fun e : Metric.sphere (0 : PParabolic.HilbertVec n) 1 => PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n))
        (volume : Measure (PParabolic.HilbertVec n)).toSphere := by
  rw [PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.sourceSphereSurface, ← PParabolic.Analysis.Internal.LocalEnergy.Singular.map_toSphere_eq_normalizedEuclideanHausdorff n hn,
    Measure.map_map (show Measurable (PParabolic.HilbertVec.toVec (n := n)) from
      (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).measurable) measurable_subtype_coe]
  rfl

 theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.lintegral_reflection_line {n : ℕ} (k : ℕ) (x e : PParabolic.Space n)
    (g : PParabolic.Space n → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ a : ℝ, (if PParabolic.Analysis.Internal.spatialPairing x e > a then
      ENNReal.ofReal (2*(2*(PParabolic.Analysis.Internal.spatialPairing x e-a))^k) else 0) *
      g (x-(2*(PParabolic.Analysis.Internal.spatialPairing x e-a)) • e)) =
      ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^k) * g (x-r • e) := by
  let F : ℝ → ℝ≥0∞ := (Ioi (0:ℝ)).indicator
    (fun r => ENNReal.ofReal (r^k) * g (x-r • e))
  have hF : Measurable F := by
    apply Measurable.indicator _ measurableSet_Ioi
    exact (by fun_prop : Measurable (fun r : ℝ => ENNReal.ofReal (r^k))).mul
      (hg.comp (by fun_prop))
  have heq : (fun a : ℝ => (if PParabolic.Analysis.Internal.spatialPairing x e > a then
      ENNReal.ofReal (2*(2*(PParabolic.Analysis.Internal.spatialPairing x e-a))^k) else 0) *
      g (x-(2*(PParabolic.Analysis.Internal.spatialPairing x e-a)) • e)) =
      (fun a : ℝ => (2 : ℝ≥0∞) * F (2*(PParabolic.Analysis.Internal.spatialPairing x e-a))) := by
    funext a
    by_cases ha : a < PParabolic.Analysis.Internal.spatialPairing x e
    · have hr : 0 < 2*(PParabolic.Analysis.Internal.spatialPairing x e-a) := by linarith
      dsimp only [F]
      rw [indicator_of_mem (show 2*(PParabolic.Analysis.Internal.spatialPairing x e-a) ∈ Ioi (0:ℝ) from hr), if_pos ha]
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat, mul_assoc]
    · have hr : ¬ 0 < 2*(PParabolic.Analysis.Internal.spatialPairing x e-a) := by linarith
      dsimp only [F]
      rw [indicator_of_notMem (show 2*(PParabolic.Analysis.Internal.spatialPairing x e-a) ∉ Ioi (0:ℝ) from hr), if_neg ha]
      simp only [zero_mul, mul_zero]
  rw [heq, PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.lintegral_reflection_radius _ F hF]
  exact lintegral_indicator measurableSet_Ioi _

 theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.lintegral_coordinate_polar {n : ℕ} (hn : 0 < n)
    (g : PParabolic.Space n → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ e : Metric.sphere (0 : PParabolic.HilbertVec n) 1,
      (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^(n-1)) *
        g (r • PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n)))
      ∂(volume : Measure (PParabolic.HilbertVec n)).toSphere) = ∫⁻ y, g y := by
  have hm : Measurable (PParabolic.HilbertVec.toVec (n := n)) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).measurable
  have hv : Measure.map (PParabolic.HilbertVec.toVec (n := n)) (volume : Measure (PParabolic.HilbertVec n)) = volume := by
    rw [← Wiener.LocalEnergy.Singular.volume_ofVec_eq_euclidean n, Measure.map_map hm (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).measurable]
    simpa only [Function.comp_def, PParabolic.HilbertVec.toVec_ofVec] using (Measure.map_id' (μ := (volume : Measure (PParabolic.Space n))))
  have he := congrArg (Measure.map (PParabolic.HilbertVec.toVec (n := n))) (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.map_sphere_polar_eq_volume n hn)
  rw [Measure.map_map hm (by fun_prop), hv] at he
  have hi := congrArg (fun μ : Measure (PParabolic.Space n) => ∫⁻ y, g y ∂μ) he
  rw [lintegral_map hg (by fun_prop), lintegral_prod _ (by fun_prop)] at hi
  have hsub (e : Metric.sphere (0 : PParabolic.HilbertVec n) 1) :
      (∫⁻ r : Ioi (0:ℝ), g ((r : ℝ) • PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n))
        ∂Measure.volumeIoiPow (n-1)) =
      ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^(n-1)) *
        g (r • PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n)) := by
    rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    simp only [Pi.mul_apply]
    exact lintegral_subtype_comap measurableSet_Ioi
      (fun r : ℝ => ENNReal.ofReal (r^(n-1)) * g (r • PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n)))
  have hsmul (r : ℝ) (e : PParabolic.HilbertVec n) : PParabolic.HilbertVec.toVec (r • e) = r • PParabolic.HilbertVec.toVec e := rfl
  simpa only [Function.comp_apply, hsmul, hsub] using hi
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular
/-- Reflection pushes the Jacobian-weighted product of Hausdorff surface measure and radial measure to volume. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.reflection_jacobian_source_surface {n : ℕ} (hn : 2 ≤ n) (x : PParabolic.Space n) :
    Measure.map (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.reflectionPoint x)
      (((PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.sourceSphereSurface n).prod volume).withDensity
        (fun z => if PParabolic.Analysis.Internal.spatialPairing x z.1 > z.2 then
          ENNReal.ofReal (2*(2*(PParabolic.Analysis.Internal.spatialPairing x z.1-z.2))^(n-1)) else 0)) = volume := by
  let c := fun e : Metric.sphere (0 : PParabolic.HilbertVec n) 1 => PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n)
  have hm : Measurable c :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).measurable.comp measurable_subtype_coe
  have hp : Measurable (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.reflectionPoint x) := by
    unfold PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.reflectionPoint PParabolic.Analysis.Internal.spatialPairing
    fun_prop
  have hd : Measurable (fun z : PParabolic.Space n × ℝ => if PParabolic.Analysis.Internal.spatialPairing x z.1 > z.2 then
      ENNReal.ofReal (2*(2*(PParabolic.Analysis.Internal.spatialPairing x z.1-z.2))^(n-1)) else 0) := by
    apply Measurable.ite (measurableSet_lt measurable_snd (by unfold PParabolic.Analysis.Internal.spatialPairing; fun_prop))
    · unfold PParabolic.Analysis.Internal.spatialPairing
      fun_prop
    · exact measurable_const
  have hprod : (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.sourceSphereSurface n).prod volume =
      Measure.map (Prod.map c (fun r : ℝ => r))
        ((volume : Measure (PParabolic.HilbertVec n)).toSphere.prod volume) := by
    rw [PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.sourceSphereSurface_eq_map_toSphere n hn]
    have hh := Measure.map_prod_map (volume : Measure (PParabolic.HilbertVec n)).toSphere (volume : Measure ℝ)
      hm (measurable_id : Measurable (fun r : ℝ => r))
    rw [Measure.map_id] at hh
    exact hh
  apply Measure.ext_of_lintegral volume
  intro g hg
  have hG : Measurable (fun z : PParabolic.Space n × ℝ =>
      (if PParabolic.Analysis.Internal.spatialPairing x z.1 > z.2 then
        ENNReal.ofReal (2*(2*(PParabolic.Analysis.Internal.spatialPairing x z.1-z.2))^(n-1)) else 0) * g (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.reflectionPoint x z)) :=
    hd.mul (hg.comp hp)
  rw [lintegral_map hg hp]
  have hgp : Measurable (fun z => g (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.reflectionPoint x z)) := hg.comp hp
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hgp]
  change (∫⁻ z : PParabolic.Space n × ℝ,
      (if PParabolic.Analysis.Internal.spatialPairing x z.1 > z.2 then
        ENNReal.ofReal (2*(2*(PParabolic.Analysis.Internal.spatialPairing x z.1-z.2))^(n-1)) else 0) * g (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.reflectionPoint x z)
      ∂(PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.sourceSphereSurface n).prod volume) = _
  have hmp : Measurable (Prod.map c (fun r : ℝ => r)) := hm.prodMap measurable_id
  rw [hprod, lintegral_map hG hmp]
  have hGM : Measurable (fun z : Metric.sphere (0 : PParabolic.HilbertVec n) 1 × ℝ =>
      (if PParabolic.Analysis.Internal.spatialPairing x (c z.1) > z.2 then
        ENNReal.ofReal (2*(2*(PParabolic.Analysis.Internal.spatialPairing x (c z.1)-z.2))^(n-1)) else 0) *
      g (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.reflectionPoint x (c z.1, z.2))) := hG.comp hmp
  change (∫⁻ z : Metric.sphere (0 : PParabolic.HilbertVec n) 1 × ℝ,
      (if PParabolic.Analysis.Internal.spatialPairing x (c z.1) > z.2 then
        ENNReal.ofReal (2*(2*(PParabolic.Analysis.Internal.spatialPairing x (c z.1)-z.2))^(n-1)) else 0) *
      g (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.reflectionPoint x (c z.1, z.2)) ∂(volume : Measure (PParabolic.HilbertVec n)).toSphere.prod volume) = _
  rw [lintegral_prod _ hGM.aemeasurable]
  simp only [PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.reflectionPoint]
  simp_rw [PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.lintegral_reflection_line (n-1) x _ g hg]
  have hi := PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.lintegral_coordinate_polar (by omega : 0 < n) (fun y => g (x-y))
    (hg.comp (by fun_prop))
  exact hi.trans (((volume : Measure (PParabolic.Space n)).measurePreserving_sub_left x).lintegral_comp hg)
end Wiener.LocalEnergy.Singular
