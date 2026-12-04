/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Reflection.Sobolev.Transport
public import PParabolic.Regularity.Singular.Reflection.CapTransport
public import PParabolic.Regularity.Singular.Comparison.RestrictedEnergy
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Literal Sobolev profiles and actual reflected cap tests. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}

/-- Reflection of genuine Dirichlet classes, using the literal Lp pair map. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionDirichlet (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) (a : ℝ)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D) :
    PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ]
      PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionPreimage e he a ho)
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.isBounded_reflectionPreimage e he a hb) :=
  PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv.symm.toContinuousLinearMap.comp
    ((((PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionPair p e he a D).comp (PParabolic.FunctionSpaces.zeroTraceGraph p ho).subtypeL).codRestrict
      (PParabolic.FunctionSpaces.zeroTraceGraph p (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionPreimage e he a ho))
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionPair_zeroTrace p e he a ho)).comp
        PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv.toContinuousLinearMap)

private theorem reflectionDirichlet_scalarLp_ae (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) (a : ℝ)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    ((PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionDirichlet e he a ho hb v).scalarLp : PParabolic.Space n → ℝ)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a ⁻¹' D)]
      fun x => v.scalarLp (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x) :=
  PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionLp_ae p ℝ e he a D v.scalarLp

private theorem reflectionDirichlet_gradientLp_ae (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) (a : ℝ)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    ((PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionDirichlet e he a ho hb v).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a ⁻¹' D)]
      fun x => PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he (v.gradientLp (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x)) :=
  PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionGradientLp_ae p e he a D v.gradientLp

private theorem reflectionDirichlet_toValueLp_ae
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) (a : ℝ)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionDirichlet e he a ho hb v)) hp) : PParabolic.Space n → ℝ)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a ⁻¹' D)]
      fun x => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x)) :=
  ((PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionDirichlet e he a ho hb v).toValueLp_ae hp).trans
    ((reflectionDirichlet_scalarLp_ae e he a ho hb v).trans
      ((PParabolic.Regularity.Internal.LocalEnergy.Singular.measurePreserving_reflectionPreimage e he a D).quasiMeasurePreserving.ae
        (v.toValueLp_ae hp).symm))

/-- Boundedness uses the original ball, and holds also for an empty cap. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.isBounded_reflectionCap (R : ℝ) (e : PParabolic.HilbertVec n) (a : ℝ) :
    Bornology.IsBounded (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a) :=
  (PParabolic.Analysis.isBounded_euclideanBall (6*R)).subset (fun _ hx => hx.1)

/-- Original Dirichlet profiles restricted to the cap as full Sobolev profiles. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedSobolev (R : ℝ) (e : PParabolic.HilbertVec n) (a : ℝ) :
    PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R)) →L[ℝ]
      PParabolic.Sobolev p (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a) :=
  (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a)
    (fun _ hx => hx.1)).comp PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap

/-- Original Dirichlet profiles reflected onto the cap as full Sobolev profiles. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedSobolev {R a : ℝ} (hR : 0 < R) (e : PParabolic.HilbertVec n)
    (he : ‖e‖ = 1) (ha : R ≤ a) :
    PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R)) →L[ℝ]
      PParabolic.Sobolev p (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a) :=
  (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionPreimage e he a (PParabolic.Analysis.isOpen_euclideanBall (6*R)))
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a) (fun _ hx => PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap_maps_ball hR e he ha hx)).comp
      (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap.comp
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionDirichlet e he a (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))))

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedSobolev_value_ae (R : ℝ) (e : PParabolic.HilbertVec n) (a : ℝ)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))) :
    ((PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedSobolev R e a v).val.fst : PParabolic.Space n → ℝ)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a)] (v.scalarLp : PParabolic.Space n → ℝ) :=
  PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_value_ae p _ _ _ _

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedSobolev_gradient_ae (R : ℝ) (e : PParabolic.HilbertVec n) (a : ℝ)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))) :
    ((PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedSobolev R e a v).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a)] (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) :=
  PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_gradient_ae p _ _ _ _

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedSobolev_value_ae {R a : ℝ} (hR : 0 < R) (e : PParabolic.HilbertVec n)
    (he : ‖e‖ = 1) (ha : R ≤ a)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))) :
    ((PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedSobolev hR e he ha v).val.fst : PParabolic.Space n → ℝ)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a)] fun x => v.scalarLp (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x) :=
  (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_value_ae p _ _ _ _).trans
    (ae_mono (Measure.restrict_mono
      (fun _ hx => PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap_maps_ball hR e he ha hx) le_rfl)
      (Wiener.LocalEnergy.Singular.reflectionDirichlet_scalarLp_ae e he a _ _ v))

/-- The physical gradient of the reflected Sobolev profile has the stated
formula. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedSobolev_gradient_ae {R a : ℝ} (hR : 0 < R) (e : PParabolic.HilbertVec n)
    (he : ‖e‖ = 1) (ha : R ≤ a)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))) :
    ((PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedSobolev hR e he ha v).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a)]
        fun x => PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he (v.gradientLp (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x)) :=
  (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_gradient_ae p _ _ _ _).trans
    (ae_mono (Measure.restrict_mono
      (fun _ hx => PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap_maps_ball hR e he ha hx) le_rfl)
      (Wiener.LocalEnergy.Singular.reflectionDirichlet_gradientLp_ae e he a _ _ v))

/-- The reflected cap is contained in the original ball. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionPreimage_cap_subset_ball {R a : ℝ} (hR : 0 < R) (e : PParabolic.HilbertVec n)
    (he : ‖e‖ = 1) (ha : R ≤ a) :
    PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a ⁻¹' PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a ⊆ PParabolic.euclideanBall (6*R) := by
  intro x hx
  have h := PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap_maps_ball hR e he ha hx
  rwa [PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection_involutive e he a x] at h

/-- Reflect a cap Dirichlet test and zero extend it into the original ball. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedTest {R a : ℝ} (hR : 0 < R) (e : PParabolic.HilbertVec n)
    (he : ‖e‖ = 1) (ha : R ≤ a) :
    PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a) (PParabolic.Regularity.Internal.LocalEnergy.Singular.isBounded_reflectionCap R e a) →L[ℝ]
      PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R)) :=
  (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionPreimage_cap_subset_ball hR e he ha)).comp
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionDirichlet e he a (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a) (PParabolic.Regularity.Internal.LocalEnergy.Singular.isBounded_reflectionCap R e a))

private theorem capReflectedTest_scalarLp_ae {R a : ℝ} (hR : 0 < R) (e : PParabolic.HilbertVec n)
    (he : ‖e‖ = 1) (ha : R ≤ a)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a) (PParabolic.Regularity.Internal.LocalEnergy.Singular.isBounded_reflectionCap R e a)) :
    ((PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedTest hR e he ha v).scalarLp : PParabolic.Space n → ℝ)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))]
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a ⁻¹' PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a).indicator
          (fun x => v.scalarLp (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x)) :=
  (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_scalarLp_ae (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionPreimage_cap_subset_ball hR e he ha) _).trans
    (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_indicator_ae
      (hoU := PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionPreimage e he a (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a))
      (reflectionDirichlet_scalarLp_ae e he a _ _ v))

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedTest_gradientLp_ae {R a : ℝ} (hR : 0 < R) (e : PParabolic.HilbertVec n)
    (he : ‖e‖ = 1) (ha : R ≤ a)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a) (PParabolic.Regularity.Internal.LocalEnergy.Singular.isBounded_reflectionCap R e a)) :
    ((PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedTest hR e he ha v).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))]
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a ⁻¹' PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a).indicator
          (fun x => PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he (v.gradientLp (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x))) :=
  (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_gradientLp_ae (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionPreimage_cap_subset_ball hR e he ha) _).trans
    (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_indicator_ae
      (hoU := PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionPreimage e he a (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a))
      (Wiener.LocalEnergy.Singular.reflectionDirichlet_gradientLp_ae e he a _ _ v))

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedTest_toValueLp_ae
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {R a : ℝ} (hR : 0 < R) (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) (ha : R ≤ a)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a) (PParabolic.Regularity.Internal.LocalEnergy.Singular.isBounded_reflectionCap R e a)) :
    ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedTest hR e he ha v)) hp) : PParabolic.Space n → ℝ)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))]
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a ⁻¹' PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a).indicator
          (fun x => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x))) :=
  (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_toValueLp_ae (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionPreimage_cap_subset_ball hR e he ha) hp _).trans
    (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_indicator_ae
      (hoU := PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionPreimage e he a (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a))
      (Wiener.LocalEnergy.Singular.reflectionDirichlet_toValueLp_ae hp e he a _ _ v))

end Wiener.LocalEnergy.Singular
