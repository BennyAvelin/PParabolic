/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Reflection.SmoothGradient
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceDensity
public import PParabolic.FunctionSpaces.Sobolev.Restriction.SobolevRestriction
public import PParabolic.FunctionSpaces.Sobolev.Restriction.ZeroExtension
import Mathlib.MeasureTheory.Integral.Bochner.Set
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Affine orthogonal transport of the actual approximation-defined classes. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular

variable {n : ℕ}

/-- The actual affine involution as a homeomorphism of coordinate space. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflectionHomeomorph (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) (a : ℝ) :
    PParabolic.Space n ≃ₜ PParabolic.Space n where
  toFun := PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a
  invFun := PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a
  left_inv := PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection_involutive e he a
  right_inv := PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection_involutive e he a
  continuous_toFun := (PParabolic.Regularity.Internal.LocalEnergy.Singular.contDiff_planeReflection e he a).continuous
  continuous_invFun := (PParabolic.Regularity.Internal.LocalEnergy.Singular.contDiff_planeReflection e he a).continuous

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionPreimage (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) (a : ℝ)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) : IsOpen (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a ⁻¹' D) :=
  ho.preimage (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflectionHomeomorph e he a).continuous

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.isBounded_reflectionPreimage (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) (a : ℝ)
    {D : Set (PParabolic.Space n)} (hb : Bornology.IsBounded D) :
    Bornology.IsBounded (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a ⁻¹' D) := by
  have heq : PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a ⁻¹' D = PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a '' D :=
    by
    ext x
    constructor
    · intro hx
      exact ⟨PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x, hx, PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection_involutive e he a x⟩
    · rintro ⟨y, hy, rfl⟩
      change PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a y) ∈ D
      rw [PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection_involutive e he a y]
      exact hy
  rw [heq]
  have hfun : PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a =
      fun x => PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflectionLinear e he x + ((2*a) • e).toVec := by
    funext x
    rw [PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection_eq_affine e he a]
    rfl
  rw [hfun]
  exact (((isometry_add_right (((2*a) • e).toVec)).lipschitz).comp
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflectionLinear e he).lipschitz).isBounded_image hb

/-- Exact restricted-volume transport, on the literal reflected domain. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.measurePreserving_reflectionPreimage (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1)
    (a : ℝ) (D : Set (PParabolic.Space n)) :
    MeasurePreserving (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a)
      (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a ⁻¹' D)) (PParabolic.FunctionSpaces.spatialMeasure D) :=
  (PParabolic.Regularity.Internal.LocalEnergy.Singular.measurePreserving_planeReflection e he a).restrict_preimage_emb
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflectionHomeomorph e he a).measurableEmbedding D

/-- Literal composition of Lp classes by affine reflection. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionLp (p : PParabolic.Exponent) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) (a : ℝ) (D : Set (PParabolic.Space n)) :
    Lp E p.q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ]
      Lp E p.q (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a ⁻¹' D)) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a)
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.measurePreserving_reflectionPreimage e he a D)).toContinuousLinearMap

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionLp_ae (p : PParabolic.Exponent) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) (a : ℝ)
    (D : Set (PParabolic.Space n)) (v : Lp E p.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionLp p E e he a D v : PParabolic.Space n → E)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a ⁻¹' D)] fun x => v (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x) :=
  Lp.coeFn_compMeasurePreserving v (PParabolic.Regularity.Internal.LocalEnergy.Singular.measurePreserving_reflectionPreimage e he a D)

/-- Gradient transport includes the physical orthogonal linear part. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionGradientLp (p : PParabolic.Exponent) (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1)
    (a : ℝ) (D : Set (PParabolic.Space n)) :
    Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a ⁻¹' D)) :=
  ((PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he).toContinuousLinearEquiv.toContinuousLinearMap.compLpL p.q _).comp
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionLp p (PParabolic.HilbertVec n) e he a D)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionGradientLp_ae (p : PParabolic.Exponent) (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1)
    (a : ℝ) (D : Set (PParabolic.Space n)) (g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionGradientLp p e he a D g : PParabolic.Space n → PParabolic.HilbertVec n)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a ⁻¹' D)]
      fun x => PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he (g (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x)) := by
  filter_upwards [(PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionLp p (PParabolic.HilbertVec n) e he a D g),
    PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionLp_ae p (PParabolic.HilbertVec n) e he a D g] with x hx hg
  exact hx.trans (congrArg (PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he) hg)

/-- The reflected pair is a literal continuous linear map of AE classes. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionPair (p : PParabolic.Exponent) (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1)
    (a : ℝ) (D : Set (PParabolic.Space n)) :
    PParabolic.FunctionSpaces.SobolevLpPair p D →L[ℝ] PParabolic.FunctionSpaces.SobolevLpPair p (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a ⁻¹' D) :=
  (WithLp.prodContinuousLinearEquiv p.q ℝ _ _).symm.toContinuousLinearMap.comp
    (((PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionLp p ℝ e he a D).prodMap (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionGradientLp p e he a D)).comp
      (WithLp.prodContinuousLinearEquiv p.q ℝ _ _).toContinuousLinearMap)

/-- Smooth pairs transport with the exact classical physical gradient. -/
private theorem reflectionPair_supportedSmooth (p : PParabolic.Exponent) (e : PParabolic.HilbertVec n)
    (he : ‖e‖ = 1) (a : ℝ) (D : Set (PParabolic.Space n))
    (f : PParabolic.Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionPair p e he a D (PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D f hf hc) =
      PParabolic.FunctionSpaces.Internal.supportedSmoothPair p (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a ⁻¹' D) (f ∘ PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a)
        (hf.comp (PParabolic.Regularity.Internal.LocalEnergy.Singular.contDiff_planeReflection e he a))
        (hc.comp_homeomorph (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflectionHomeomorph e he a)) := by
  apply (WithLp.prodContinuousLinearEquiv p.q ℝ _ _).injective
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionLp_ae p ℝ e he a D
        (PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D f hf hc).fst,
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.measurePreserving_reflectionPreimage e he a D).quasiMeasurePreserving.ae
        (((hf.continuous.memLp_of_hasCompactSupport hc).restrict D).coeFn_toLp),
      (((hf.comp (PParabolic.Regularity.Internal.LocalEnergy.Singular.contDiff_planeReflection e he a)).continuous.memLp_of_hasCompactSupport
        (hc.comp_homeomorph (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflectionHomeomorph e he a))).restrict
          (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a ⁻¹' D)).coeFn_toLp] with x hx hf1 hf2
    exact hx.trans (hf1.trans hf2.symm)
  · apply Lp.ext
    filter_upwards [PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionGradientLp_ae p e he a D
        (PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D f hf hc).snd,
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.measurePreserving_reflectionPreimage e he a D).quasiMeasurePreserving.ae
        ((PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (D := D) hf hc).coeFn_toLp),
      (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (D := PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a ⁻¹' D)
        (hf.comp (PParabolic.Regularity.Internal.LocalEnergy.Singular.contDiff_planeReflection e he a))
        (hc.comp_homeomorph (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflectionHomeomorph e he a))).coeFn_toLp] with x hx hg1 hg2
    exact hx.trans ((congrArg (PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he) hg1).trans
      ((PParabolic.Regularity.Internal.LocalEnergy.Singular.smoothSpatialGradient_comp_planeReflection e he a hf x).symm.trans hg2.symm))

/-- Genuine zero trace follows from the original smooth approximation and
closedness, with no extra trace hypothesis on the transported class. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionPair_zeroTrace (p : PParabolic.Exponent) (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1)
    (a : ℝ) {D : Set (PParabolic.Space n)} (ho : IsOpen D) (z : PParabolic.FunctionSpaces.ZeroTraceClass p ho) :
    PParabolic.FunctionSpaces.Internal.IsZeroTracePair p (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a ⁻¹' D) (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionPair p e he a D z.val) := by
  have hclosed := (PParabolic.FunctionSpaces.Internal.isClosed_zeroTraceGraph p (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionPreimage e he a ho)).preimage
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionPair p e he a D).continuous
  apply closure_minimal (s := PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p D) ?_ hclosed
    (PParabolic.FunctionSpaces.Internal.isZeroTracePair_mem_closure_supportedSmoothPairs p z.property)
  rintro w ⟨f, hf, hc, hs, rfl⟩
  rw [mem_preimage, Wiener.LocalEnergy.Singular.reflectionPair_supportedSmooth]
  apply PParabolic.FunctionSpaces.Internal.supportedSmoothPair_mem_zeroTraceGraph
  change tsupport (f ∘ (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflectionHomeomorph e he a)) ⊆ _
  rw [tsupport_comp_eq_preimage f (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflectionHomeomorph e he a)]
  exact preimage_mono hs

end Wiener.LocalEnergy.Singular
