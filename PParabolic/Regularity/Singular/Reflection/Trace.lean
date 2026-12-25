/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Reflection.Sobolev
public import PParabolic.Regularity.Singular.Reflection.TraceSmooth
public import PParabolic.Equation.Weak.Testing.NonnegativeDensity
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.ZeroTraceIdeal
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Genuine cap positive-part zero trace for the original nonnegative Dirichlet data. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Wiener.Replacement.Order

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {R a : ℝ}

/-- The literal full Sobolev difference of restriction and reflected pullback. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.capDifferenceSobolev (hR : 0 < R) (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) (ha : R ≤ a) :
    PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R)) →L[ℝ]
      PParabolic.Sobolev p (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a) :=
  PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedSobolev R e a-PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedSobolev hR e he ha

private theorem capDifferenceSobolev_value_ae (hR : 0 < R) (e : PParabolic.HilbertVec n)
    (he : ‖e‖ = 1) (ha : R ≤ a)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))) :
    ((PParabolic.Regularity.Internal.LocalEnergy.Singular.capDifferenceSobolev hR e he ha v).val.fst : PParabolic.Space n → ℝ)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a)]
        (fun x => v.scalarLp x-v.scalarLp (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x)) := by
  change (((PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedSobolev R e a v).val.fst-(PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedSobolev hR e he ha v).val.fst :
    Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a))) : PParabolic.Space n → ℝ)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a)] _
  filter_upwards [Lp.coeFn_sub (PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedSobolev R e a v).val.fst
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedSobolev hR e he ha v).val.fst,
    PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedSobolev_value_ae R e a v,PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedSobolev_value_ae hR e he ha v]
    with x hx hval href
  rw [hx,Pi.sub_apply,hval,href]

private theorem capDifferenceSobolev_gradient_ae (hR : 0 < R) (e : PParabolic.HilbertVec n)
    (he : ‖e‖ = 1) (ha : R ≤ a)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))) :
    ((PParabolic.Regularity.Internal.LocalEnergy.Singular.capDifferenceSobolev hR e he ha v).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a)]
        (fun x => v.gradientLp x-PParabolic.Regularity.Internal.LocalEnergy.Singular.normalReflection e he (v.gradientLp (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x))) := by
  change (((PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedSobolev R e a v).val.snd-(PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedSobolev hR e he ha v).val.snd :
    Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a))) : PParabolic.Space n → PParabolic.HilbertVec n)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a)] _
  filter_upwards [Lp.coeFn_sub (PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedSobolev R e a v).val.snd
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedSobolev hR e he ha v).val.snd,
    PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedSobolev_gradient_ae R e a v,PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedSobolev_gradient_ae hR e he ha v]
    with x hx hval href
  rw [hx,Pi.sub_apply,hval,href]

/-- The original nonnegative Dirichlet data produce a genuine positive-part
zero trace on both cap faces. The proof passes through nonnegative supported
smooth source data and the closed approximation-defined cap zero-trace subspace. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.capDifference_positivePart_mem_zeroTrace (hR : 0 < R) (e : PParabolic.HilbertVec n)
    (he : ‖e‖ = 1) (ha : R ≤ a)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R)))
    (hv : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)), 0 ≤ v.scalarLp x) :
    PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (PParabolic.Regularity.Internal.LocalEnergy.Singular.capDifferenceSobolev hR e he ha v) ∈
      PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a) := by
  have hclosed : IsClosed {v : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R))
      (PParabolic.Analysis.isBounded_euclideanBall (6*R)) | PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (PParabolic.Regularity.Internal.LocalEnergy.Singular.capDifferenceSobolev hR e he ha v) ∈
      PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a)} :=
    (PParabolic.FunctionSpaces.Internal.isClosed_zeroTraceSubspace p (PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a)).preimage
      ((PParabolic.FunctionSpaces.Internal.Replacement.Order.continuous_positivePartClass (p := p) (ho := PParabolic.Regularity.Internal.LocalEnergy.Singular.isOpen_reflectionCap R e a)).comp
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.capDifferenceSobolev (hn := hn) (p := p) hR e he ha).continuous)
  obtain ⟨φ,hφ,hc,hs,hφ0,hlim⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.exists_nonneg_supportedSmooth_tendsto v hv
  apply hclosed.mem_of_tendsto hlim
  apply Eventually.of_forall
  intro k
  let z := PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth (hn := hn) (p := p)
    (ho := PParabolic.Analysis.isOpen_euclideanBall (6*R)) (hb := PParabolic.Analysis.isBounded_euclideanBall (6*R))
    (φ k) (hφ k) (hc k) (hs k)
  obtain ⟨w,hw,_⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_w10p_smooth_reflected_positivePart p e he R a
    (hφ k) (hφ0 k) (hc k) (hs k)
  change PParabolic.FunctionSpaces.Internal.IsZeroTracePair p (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a)
    (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (PParabolic.Regularity.Internal.LocalEnergy.Singular.capDifferenceSobolev hR e he ha z)).val
  apply PParabolic.Existence.Internal.Replacement.Order.isZeroTracePair_of_w10p_value _ w
  rw [hw]
  have hsub : PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a) ≤ PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)) :=
    Measure.restrict_mono (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap_subset_ball R e a) le_rfl
  have hQ : MeasureTheory.QuasiMeasurePreserving (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a)
      (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a)) (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))) :=
    ⟨(PParabolic.Regularity.Internal.LocalEnergy.Singular.measurePreserving_planeReflection e he a).measurable.aemeasurable,
      Measure.absolutelyContinuous_of_le (PParabolic.Regularity.Internal.LocalEnergy.Singular.map_reflectionCap_le hR e he ha)⟩
  have hz : (z.scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))] φ k :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.ofSupportedSmooth_value_ae (φ k) (hφ k) (hc k) (hs k)
  filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (PParabolic.Regularity.Internal.LocalEnergy.Singular.capDifferenceSobolev hR e he ha z),
    Wiener.LocalEnergy.Singular.capDifferenceSobolev_value_ae hR e he ha z,ae_mono hsub hz,hQ.ae hz]
    with x hpos hdiff hzv hzr
  rw [hpos,hdiff,hzv,hzr]

end Wiener.LocalEnergy.Singular
