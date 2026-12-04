/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import PParabolic.Analysis.HausdorffSphere.PolarJacobian
namespace SpherePolar
end SpherePolar

public section
noncomputable section
open Set Metric Module MeasureTheory
open scoped InnerProductSpace ContDiff ENNReal
namespace SpherePolar
 theorem _root_.PParabolic.Analysis.Internal.SpherePolar.injOn_squarePolar {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d+1)))
    (A : Set (EuclideanSpace ℝ (Fin d))) (hs : ∀ u ∈ A, ‖f u‖ = 1)
    (hi : InjOn f A) :
    InjOn (PParabolic.Analysis.Internal.SpherePolar.squarePolar f) ((PParabolic.Analysis.Internal.SpherePolar.radialSplit d) ⁻¹' (Ioo (0:ℝ) 1 ×ˢ A)) := by
  intro x hx y hy hxy
  have hx0 : 0 < PParabolic.Analysis.Internal.SpherePolar.radialProjection d x := hx.1.1
  have hy0 : 0 < PParabolic.Analysis.Internal.SpherePolar.radialProjection d y := hy.1.1
  have hnx : ‖f (PParabolic.Analysis.Internal.SpherePolar.tangentProjection d x)‖ = 1 := hs _ hx.2
  have hny : ‖f (PParabolic.Analysis.Internal.SpherePolar.tangentProjection d y)‖ = 1 := hs _ hy.2
  have hn := congrArg norm hxy
  have hr : PParabolic.Analysis.Internal.SpherePolar.radialProjection d x = PParabolic.Analysis.Internal.SpherePolar.radialProjection d y := by
    simpa only [PParabolic.Analysis.Internal.SpherePolar.squarePolar, norm_smul, Real.norm_eq_abs, abs_of_pos hx0,
      abs_of_pos hy0, hnx, hny, mul_one] using hn
  have hu : PParabolic.Analysis.Internal.SpherePolar.tangentProjection d x = PParabolic.Analysis.Internal.SpherePolar.tangentProjection d y := by
    apply hi hx.2 hy.2
    change f (PParabolic.Analysis.Internal.SpherePolar.tangentProjection d x) = f (PParabolic.Analysis.Internal.SpherePolar.tangentProjection d y)
    apply (smul_right_injective _ (ne_of_gt hx0))
    simpa only [PParabolic.Analysis.Internal.SpherePolar.squarePolar, ← hr] using hxy
  apply (PParabolic.Analysis.Internal.SpherePolar.radialSplit d).injective
  exact Prod.ext hr hu
 theorem _root_.PParabolic.Analysis.Internal.SpherePolar.volume_image_squarePolar {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d+1)))
    (U A : Set (EuclideanSpace ℝ (Fin d))) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hs : ∀ u ∈ U, ‖f u‖ = 1)
    (hi : InjOn f A) (hA : MeasurableSet A) (hAU : A ⊆ U) :
    volume (PParabolic.Analysis.Internal.SpherePolar.squarePolar f '' ((PParabolic.Analysis.Internal.SpherePolar.radialSplit d) ⁻¹' (Ioo (0:ℝ) 1 ×ˢ A))) =
      ∫⁻ x in (PParabolic.Analysis.Internal.SpherePolar.radialSplit d) ⁻¹' (Ioo (0:ℝ) 1 ×ˢ A),
        ENNReal.ofReal ((PParabolic.Analysis.Internal.SpherePolar.radialProjection d x)^d *
          (fderiv ℝ f (PParabolic.Analysis.Internal.SpherePolar.tangentProjection d x)).toLinearMap.normDet) := by
  let S := (PParabolic.Analysis.Internal.SpherePolar.radialSplit d) ⁻¹' (Ioo (0:ℝ) 1 ×ˢ A)
  have hS : MeasurableSet S := (measurableSet_Ioo.prod hA).preimage
    (PParabolic.Analysis.Internal.SpherePolar.radialSplit d).continuous.measurable
  have hD : ∀ x ∈ S, DifferentiableAt ℝ (PParabolic.Analysis.Internal.SpherePolar.squarePolar f) x := by
    intro x hx
    apply PParabolic.Analysis.Internal.SpherePolar.differentiableAt_squarePolar
    exact (hf.differentiableOn (by norm_num) _ (hAU hx.2)).differentiableAt
      (hU.mem_nhds (hAU hx.2))
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (fun x hx => (hD x hx).hasFDerivAt.hasFDerivWithinAt)
    (PParabolic.Analysis.Internal.SpherePolar.injOn_squarePolar f A (fun u hu => hs u (hAU hu)) hi) (fun _ => (1:ℝ≥0∞))
  simp only [lintegral_one, Measure.restrict_apply_univ, mul_one] at h
  rw [h]
  apply setLIntegral_congr_fun hS
  intro x hx
  dsimp only
  rw [PParabolic.Analysis.Internal.SpherePolar.abs_det_squarePolar f U hU hf hs x (hAU hx.2) hx.1.1]
end SpherePolar
namespace SpherePolar
open MeasureTheory
open scoped ENNReal
 theorem _root_.PParabolic.Analysis.Internal.SpherePolar.measurable_normDet_fderiv {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d+1))) :
    Measurable (fun u => (fderiv ℝ f u).toLinearMap.normDet) := by
  have heq : (fun u => (fderiv ℝ f u).toLinearMap.normDet) =
      (fun u => Real.sqrt ((fderiv ℝ f u).adjoint.comp (fderiv ℝ f u)).det) := by
    funext u
    have h := (fderiv ℝ f u).normDet_sq
    have hh : ((fderiv ℝ f u).toLinearMap.normDet)^2 =
        ((fderiv ℝ f u).adjoint.comp (fderiv ℝ f u)).det := by exact_mod_cast h
    rw [← hh, Real.sqrt_sq (LinearMap.normDet_nonneg _)]
  rw [heq]
  apply Real.continuous_sqrt.measurable.comp
  apply ContinuousLinearMap.continuous_det.measurable.comp
  have hc : Continuous (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin (d+1)) => L.adjoint.comp L) := by
    fun_prop
  exact hc.measurable.comp (measurable_fderiv ℝ f)

 theorem _root_.PParabolic.Analysis.Internal.SpherePolar.lintegral_radial_pow (d : ℕ) :
    ∫⁻ r in Ioo (0:ℝ) 1, ENNReal.ofReal (r^d) = ENNReal.ofReal (1/(d+1:ℝ)) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (intervalIntegral.intervalIntegrable_pow d).1,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), integral_pow]
  · simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact pow_nonneg hr.1.le d
end SpherePolar

namespace SpherePolar
open MeasureTheory
open scoped ENNReal
 theorem _root_.PParabolic.Analysis.Internal.SpherePolar.volume_image_squarePolar_eq {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d+1)))
    (U A : Set (EuclideanSpace ℝ (Fin d))) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hs : ∀ u ∈ U, ‖f u‖ = 1)
    (hi : InjOn f A) (hA : MeasurableSet A) (hAU : A ⊆ U) :
    volume (PParabolic.Analysis.Internal.SpherePolar.squarePolar f '' ((PParabolic.Analysis.Internal.SpherePolar.radialSplit d) ⁻¹' (Ioo (0:ℝ) 1 ×ˢ A))) =
      ENNReal.ofReal (1/(d+1:ℝ)) *
        ∫⁻ u in A, ENNReal.ofReal ((fderiv ℝ f u).toLinearMap.normDet) := by
  rw [PParabolic.Analysis.Internal.SpherePolar.volume_image_squarePolar f U A hU hf hs hi hA hAU]
  have he : (fun x : EuclideanSpace ℝ (Fin (d+1)) =>
      ENNReal.ofReal ((PParabolic.Analysis.Internal.SpherePolar.radialProjection d x)^d *
        (fderiv ℝ f (PParabolic.Analysis.Internal.SpherePolar.tangentProjection d x)).toLinearMap.normDet)) =
      (fun x => ENNReal.ofReal ((PParabolic.Analysis.Internal.SpherePolar.radialSplit d x).1^d) *
        ENNReal.ofReal ((fderiv ℝ f (PParabolic.Analysis.Internal.SpherePolar.radialSplit d x).2).toLinearMap.normDet)) := by
    funext x
    exact ENNReal.ofReal_mul' (LinearMap.normDet_nonneg _)
  rw [he, (PParabolic.Analysis.Internal.SpherePolar.measurePreserving_radialSplit d).setLIntegral_comp_preimage_emb
    (PParabolic.Analysis.Internal.SpherePolar.radialSplit d).toHomeomorph.measurableEmbedding
    (fun z : ℝ × EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (z.1^d) *
      ENNReal.ofReal ((fderiv ℝ f z.2).toLinearMap.normDet)) (Ioo (0:ℝ) 1 ×ˢ A)]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul (μ := volume.restrict (Ioo (0:ℝ) 1)) (ν := volume.restrict A)
      (f := fun r : ℝ => ENNReal.ofReal (r^d))
      (g := fun u => ENNReal.ofReal ((fderiv ℝ f u).toLinearMap.normDet))
      (by fun_prop) ((PParabolic.Analysis.Internal.SpherePolar.measurable_normDet_fderiv f).ennreal_ofReal.aemeasurable)]
  rw [PParabolic.Analysis.Internal.SpherePolar.lintegral_radial_pow]
end SpherePolar
namespace SpherePolar
private theorem polar_image_eq_squarePolar_image {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d+1)))
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    PParabolic.Analysis.Internal.SpherePolar.polar f '' (A ×ˢ Ioo (0:ℝ) 1) =
      PParabolic.Analysis.Internal.SpherePolar.squarePolar f '' ((PParabolic.Analysis.Internal.SpherePolar.radialSplit d) ⁻¹' (Ioo (0:ℝ) 1 ×ˢ A)) := by
  ext y
  constructor
  · rintro ⟨⟨u,r⟩, hz, rfl⟩
    refine ⟨(PParabolic.Analysis.Internal.SpherePolar.radialSplit d).symm (r,u), ?_, ?_⟩
    · change PParabolic.Analysis.Internal.SpherePolar.radialSplit d ((PParabolic.Analysis.Internal.SpherePolar.radialSplit d).symm (r,u)) ∈ Ioo (0:ℝ) 1 ×ˢ A
      simpa only [ContinuousLinearEquiv.apply_symm_apply, mem_prod] using And.intro hz.2 hz.1
    · change (PParabolic.Analysis.Internal.SpherePolar.radialSplit d ((PParabolic.Analysis.Internal.SpherePolar.radialSplit d).symm (r,u))).1 •
        f (PParabolic.Analysis.Internal.SpherePolar.radialSplit d ((PParabolic.Analysis.Internal.SpherePolar.radialSplit d).symm (r,u))).2 = r • f u
      rw [ContinuousLinearEquiv.apply_symm_apply]
  · rintro ⟨x,hx,rfl⟩
    exact ⟨((PParabolic.Analysis.Internal.SpherePolar.radialSplit d x).2, (PParabolic.Analysis.Internal.SpherePolar.radialSplit d x).1), ⟨hx.2,hx.1⟩, rfl⟩

 theorem _root_.PParabolic.Analysis.Internal.SpherePolar.volume_polar_image {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d+1)))
    (U A : Set (EuclideanSpace ℝ (Fin d))) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hs : ∀ u ∈ U, ‖f u‖ = 1)
    (hi : InjOn f A) (hA : MeasurableSet A) (hAU : A ⊆ U) :
    volume (PParabolic.Analysis.Internal.SpherePolar.polar f '' (A ×ˢ Ioo (0:ℝ) 1)) =
      ENNReal.ofReal (1/(d+1:ℝ)) *
        ∫⁻ u in A, ENNReal.ofReal ((fderiv ℝ f u).toLinearMap.normDet) := by
  rw [SpherePolar.polar_image_eq_squarePolar_image]
  exact PParabolic.Analysis.Internal.SpherePolar.volume_image_squarePolar_eq f U A hU hf hs hi hA hAU
end SpherePolar
