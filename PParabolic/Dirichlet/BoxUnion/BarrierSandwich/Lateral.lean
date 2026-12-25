/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import Mathlib.Analysis.Calculus.Deriv.Prod

public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.BarrierLiftComparison
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates.Lift
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergySolution
public import PParabolic.Existence.Resolutivity.Dirichlet.OrderedLiftComparison.EnergyObjects
public import PParabolic.Dirichlet.BoxUnion.LateralFaceBarrier
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
public import PParabolic.Elliptic.EllipticBoundaryCaps
import PParabolic.Elliptic.Resolutivity.Dirichlet.GraphEnergyComparison.LateralShiftSigned
import PParabolic.Elliptic.Resolutivity.Dirichlet.GraphEnergyComparison.BarrierSobolev
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.FluxBalance
import PParabolic.Dirichlet.BoxUnion.BarrierSandwich.LiftBound
public import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


@[expose] public section
noncomputable section
open Wiener MeasureTheory Set Filter
open scoped ENNReal Topology
open Wiener.Evolution Wiener.Replacement
namespace Wiener.Resolutivity.Dirichlet

section
variable {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.rn136bGraphAdd : NormedAddCommGroup (PParabolic.MixedGraph p hD) := inferInstance
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.rn136bGraphSpace : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.rn136bDualAdd : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.rn136bDualSpace : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ)
    inferInstance ℝ inferInstance inferInstance inferInstance

private theorem rn136b_smooth_lift_time_identity
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (L Ld : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (G : PParabolic.Space n × ℝ → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞)
      G) (hGc : HasCompactSupport G)
    (hGnear : ∀ z ∈ closure D ×ˢ Icc a b, G =ᶠ[𝓝 z] F.toFun)
    (hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => F.toFun (x,t.val))
    (hLd : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (Ld t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => (fderiv ℝ F.toFun (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ))) :
    ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        inner ℝ (Ld.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          inner ℝ (L.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) *
            deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  intro v φ hφ hcφ hsφ
  let vH := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v
  let J : ℝ → ℝ := fun t => ∫ x, G (x,t) * vH x ∂PParabolic.FunctionSpaces.spatialMeasure D
  let K : ℝ → ℝ := fun t => ∫ x,
    (fderiv ℝ G (x,t)) ((0 : PParabolic.Space n),(1 : ℝ)) * vH x ∂PParabolic.FunctionSpaces.spatialMeasure D
  obtain ⟨hKc,hJd⟩ := PParabolic.Existence.Internal.Replacement.hasDerivAt_compact_smooth_pairing hDb G hG hGc vH
  change Continuous K at hKc
  change ∀ t, HasDerivAt J (K t) t at hJd
  have hJc : Continuous J := continuous_iff_continuousAt.mpr
    (fun t => (hJd t).continuousAt)
  have hφdc : Continuous (deriv φ) := hφ.continuous_deriv (by norm_num)
  have hIBP := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := J) (u' := K) (v := φ) (v' := deriv φ)
    (fun t _ => hJd t) (fun t _ => (hφ.differentiable (by norm_num) t).hasDerivAt)
    ((hJc.mul hφdc).integrable_of_hasCompactSupport hcφ.deriv.mul_left)
    ((hKc.mul hφ.continuous).integrable_of_hasCompactSupport hcφ.mul_left)
    ((hJc.mul hφ.continuous).integrable_of_hasCompactSupport hcφ.mul_left)
  have hJpair (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      inner ℝ (L.interior t) vH = J t.val := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hL (PParabolic.FunctionSpaces.Evolution.Time.toClosed t), ae_restrict_mem hD.measurableSet]
      with x hx hxD
    have hval := (hGnear (x,t.val)
      ⟨subset_closure hxD, ⟨t.property.1.le,t.property.2.le⟩⟩).eq_of_nhds
    change L.interior t x = F.toFun (x,t.val) at hx
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hx, ← hval]
    ring
  have hKpair (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      inner ℝ (Ld.interior t) vH = K t.val := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hLd (PParabolic.FunctionSpaces.Evolution.Time.toClosed t), ae_restrict_mem hD.measurableSet]
      with x hx hxD
    have hx' : (Ld.interior t : PParabolic.Space n → ℝ) x =
        (fderiv ℝ F.toFun (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ)) := by
      simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior, PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val] using hx
    have hderivG :=
      PParabolic.Existence.Internal.Replacement.lifting_derivatives_of_local_extension F G hG hGnear ⟨x,hxD⟩ (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    have hpt : (x,t.val) ∈ F.neighborhood :=
      F.contains ⟨subset_closure hxD, ⟨t.property.1.le,t.property.2.le⟩⟩
    have hwhole : DifferentiableAt ℝ F.toFun (x,t.val) :=
      (F.smooth.differentiableOn (by norm_num)).differentiableAt
        (F.isOpen.mem_nhds hpt)
    have hcurve : HasDerivAt (fun s : ℝ => (x,s))
        ((0 : PParabolic.Space n),(1 : ℝ)) t.val := by
      exact (hasDerivAt_const t.val x).prodMk (hasDerivAt_id' t.val)
    have hcomp := hwhole.hasFDerivAt.comp_hasDerivAt_of_eq t.val hcurve rfl
    have hderivF : PParabolic.Existence.Internal.Replacement.liftingTimeDerivative F
        ⟨x,hxD⟩ (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) =
        (fderiv ℝ F.toFun (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ)) := by
      change HasDerivAt (fun s : ℝ => F.toFun (x,s))
        ((fderiv ℝ F.toFun (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ))) t.val at hcomp
      simpa only [PParabolic.Existence.Internal.Replacement.liftingTimeDerivative, PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val]
        using hcomp.deriv
    have hFG := hderivF.symm.trans hderivG.2
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hx', hFG]
    simp only [PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val]
    ring
  have hleft :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (L.interior t) vH * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) = ∫ t : ℝ, J t * deriv φ t := by
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, J t.val * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun t =>
          congrArg (fun z => z * deriv φ t.val) (hJpair t))
      _ = ∫ t : ℝ, J t * deriv φ t := by
        calc
          _ = ∫ t in Ioo a b, J t * deriv φ t :=
            PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (fun t => J t * deriv φ t)
          _ = _ := by
            apply setIntegral_eq_integral_of_forall_compl_eq_zero
            intro t ht
            rw [deriv_of_notMem_tsupport (fun h => ht (hsφ h)),mul_zero]
  have hright :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        inner ℝ (Ld.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) = ∫ t : ℝ, K t * φ t := by
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, K t.val * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun t =>
          congrArg (fun z => z * φ t.val) (hKpair t))
      _ = ∫ t : ℝ, K t * φ t := by
        calc
          _ = ∫ t in Ioo a b, K t * φ t :=
            PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (fun t => K t * φ t)
          _ = _ := by
            apply setIntegral_eq_integral_of_forall_compl_eq_zero
            intro t ht
            rw [image_eq_zero_of_notMem_tsupport (fun h => ht (hsφ h)),mul_zero]
  calc
    _ = ∫ t : ℝ, K t * φ t := hright
    _ = -(∫ t : ℝ, J t * deriv φ t) := by
      simpa using (congrArg Neg.neg hIBP).symm
    _ = _ := congrArg Neg.neg hleft.symm

private theorem rn136b_time_integral_add {a b : ℝ}
    (f g : PParabolic.FunctionSpaces.Evolution.Time a b → ℝ)
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hg : Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, f t + g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b :=
  integral_add hf hg

private theorem rn136b_smooth_lift_sobolev
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ ℓ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD,
      MemLp ℓ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        ((ℓ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => F.toFun (x,t.val)) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        ((ℓ t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
  obtain ⟨G,hG,hGc,hGnear⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hDb F
  obtain ⟨ell,hellc,hellv,_hellgrad⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_continuous_sobolev_profile_of_compact_smooth
      p hD hDb G hG hGc
  let ℓ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD := fun t => ell t.val
  have hℓ : MemLp ℓ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction hellc p.q
  refine ⟨ℓ,hℓ,?_,?_⟩
  · intro t
    filter_upwards [hellv t.val,ae_restrict_mem hD.measurableSet] with x hx hxD
    have hEq := (hGnear (x,t.val)
      ⟨subset_closure hxD,⟨t.property.1.le,t.property.2.le⟩⟩).eq_of_nhds
    exact hx.trans hEq
  · intro t
    filter_upwards [_hellgrad t.val,ae_restrict_mem hD.measurableSet] with x hx hxD
    have hderiv := PParabolic.Existence.Internal.Replacement.lifting_derivatives_of_local_extension
      F G hG hGnear ⟨x,hxD⟩ (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    simpa only [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient, PParabolic.Existence.Internal.Replacement.liftingGradient] using
      hx.trans hderiv.1.symm

private theorem rn136b_adjoint_contraction (h : PParabolic.FunctionSpaces.ValueLp D) :
    ‖PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD h‖ ≤ ‖h‖ := by
  have hpoint : ∀ v : PParabolic.MixedGraph p hD,
      ‖inner ℝ h (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)‖ ≤ ‖h‖ * ‖v‖ := by
    intro v
    calc
      ‖inner ℝ h (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)‖ ≤
          ‖h‖ * ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v‖ := norm_inner_le_norm _ _
      _ ≤ ‖h‖ * ‖v‖ := by
        rw [PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm]
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _)
  exact @ContinuousLinearMap.opNorm_le_bound ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    (inferInstance : SeminormedAddCommGroup ℝ)
    (inferInstance : NontriviallyNormedField ℝ)
    (inferInstance : NontriviallyNormedField ℝ)
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    (inferInstance : NormedSpace ℝ ℝ)
    (RingHom.id ℝ) (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD h) ‖h‖ (norm_nonneg h) hpoint

private theorem rn136b_lift_dual_memLp
    {a b : ℝ} (Ld : PParabolic.FunctionSpaces.Evolution.HPath D a b) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior t))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  let A : PParabolic.FunctionSpaces.ValueLp D →L[ℝ] StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
  have hLdsm : AEStronglyMeasurable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => Ld.interior t)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := Ld.continuous_interior.aestronglyMeasurable
  have hbound : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a b ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ‖Ld.interior t‖ ≤ ‖Ld‖ := by
    filter_upwards with t
    exact ContinuousMap.norm_coe_le_norm Ld (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hLmem : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => Ld.interior t) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := MemLp.of_bound hLdsm ‖Ld‖ hbound
  have hsm : AEStronglyMeasurable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => A (Ld.interior t))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := A.continuous.comp_aestronglyMeasurable hLdsm
  have hnorm : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a b ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ‖A (Ld.interior t)‖ ≤ ‖Ld‖ := by
    filter_upwards with t
    calc
      ‖A (Ld.interior t)‖ ≤ ‖Ld.interior t‖ := by
        simpa only [A] using rn136b_adjoint_contraction p hD (Ld.interior t)
      _ ≤ ‖Ld‖ := ContinuousMap.norm_coe_le_norm Ld (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  exact MemLp.of_bound hsm ‖Ld‖ hnorm

private theorem rn136b_boundary_order
    {n : ℕ} {D : Set (PParabolic.Space n)} {K : Set (PParabolic.Space n × ℝ)}
    {J : ℕ} {r M m L A ε : ℝ} {ζ : PParabolic.Space n × ℝ}
    (F : ℕ → PParabolic.Space n × ℝ → ℝ) (f : PParabolic.Space n × ℝ → ℝ)
    (b : PParabolic.Space n → ℝ)
    (hbound : ∀ j, ∀ z ∈ K, |F j z| ≤ M)
    (hnear : ∀ j, J ≤ j → ∀ z ∈ K,
      PParabolic.spatialLength (z.1-ζ.1)^2 + (z.2-ζ.2)^2 < r^2 →
        |F j z-f ζ| < ε)
    (hmin : ∀ z ∈ K,
      ¬(PParabolic.spatialLength (z.1-ζ.1)^2 + (z.2-ζ.2)^2 < r^2) →
        m ≤ b z.1+|z.2-ζ.2|)
    (hKspace : ∀ z ∈ K, z.1 ∈ closure D)
    (hbzero : b ζ.1 = 0)
    (hbpos : ∀ x ∈ closure D, x ≠ ζ.1 → 0 < b x)
    (hthreshold : 2*M+|f ζ|+1 ≤ L*m)
    (hLM : 0 ≤ L) (hAL : L ≤ A) (hε : 0 ≤ ε) :
    ∀ j, J ≤ j → ∀ z ∈ K,
      f ζ-ε-(A*b z.1+L*|z.2-ζ.2|) ≤ F j z ∧
      F j z ≤ f ζ+ε+(A*b z.1+L*|z.2-ζ.2|) := by
  have hbnonneg : ∀ x ∈ closure D, 0 ≤ b x := by
    intro x hx
    by_cases hxe : x=ζ.1
    · simp [hxe, hbzero]
    · exact le_of_lt (hbpos x hx hxe)
  intro j hj z hz
  by_cases hlocal : PParabolic.spatialLength (z.1-ζ.1)^2 + (z.2-ζ.2)^2 < r^2
  · have hclose := hnear j hj z hz hlocal
    have hBnonneg : 0 ≤ A*b z.1+L*|z.2-ζ.2| :=
      add_nonneg
        (mul_nonneg (le_trans hLM hAL) (hbnonneg z.1 (hKspace z hz)))
        (mul_nonneg hLM (abs_nonneg _))
    rcases abs_lt.mp hclose with ⟨hlo,hhi⟩
    constructor <;> linarith
  · have hgap := hmin z hz hlocal
    have hBgap : L*(b z.1+|z.2-ζ.2|) ≤
        A*b z.1+L*|z.2-ζ.2| := by
      have hbz := hbnonneg z.1 (hKspace z hz)
      have hcoef : 0 ≤ A-L := sub_nonneg.mpr hAL
      nlinarith [mul_nonneg hcoef hbz]
    have hlarge : 2*M+|f ζ|+1 ≤ A*b z.1+L*|z.2-ζ.2| :=
      le_trans hthreshold (le_trans (mul_le_mul_of_nonneg_left hgap hLM) hBgap)
    have hF : -M ≤ F j z ∧ F j z ≤ M := by
      have h := hbound j z hz
      exact ⟨(abs_le.mp h).1,(abs_le.mp h).2⟩
    constructor <;>
      nlinarith [abs_nonneg (f ζ), le_abs_self (f ζ), neg_abs_le (f ζ), hε]

private theorem rn136b_graph_supersolution_of_flux_pairing
    {a b : ℝ} (e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (q : StrongDual ℝ (PParabolic.MixedGraph p hD))
    (g : PParabolic.Space n → PParabolic.HilbertVec n)
    (he : MemLp e p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hq : ∀ v : PParabolic.MixedGraph p hD, q v =
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p (g x))
        ((v.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (henergy : ∀ v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
      MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v t) x) →
      0 ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, e t (v t)+q (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :
    PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySupersolution p hD a b (fun _ => 0) e (fun _ x => g x) := by
  intro v hv hpos
  have hEi : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => e t (v t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p he hv
  have hqmem : MemLp (fun _ : PParabolic.FunctionSpaces.Evolution.Time a b => q) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    memLp_const q
  have hQi : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => q (v t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hqmem hv
  have hqInt :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, q (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∫ x, inner ℝ (PParabolic.Equation.pFlux p (g x))
          ((v t).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    apply integral_congr_ae
    filter_upwards with t
    exact hq (v t)
  have h := henergy v hv hpos
  rw [integral_add hEi hQi] at h
  rw [hqInt] at h
  simpa only [PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySupersolution, zero_apply, zero_add] using h

private theorem rn136b_graph_subsolution_of_flux_pairing
    {a b : ℝ} (e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (q : StrongDual ℝ (PParabolic.MixedGraph p hD))
    (g : PParabolic.Space n → PParabolic.HilbertVec n)
    (he : MemLp e p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hq : ∀ v : PParabolic.MixedGraph p hD, q v =
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p (g x))
        ((v.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (henergy : ∀ v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
      MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v t) x) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, e t (v t)+q (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ 0) :
    PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySubsolution p hD a b (fun _ => 0) e (fun _ x => g x) := by
  intro v hv hpos
  have hEi : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => e t (v t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p he hv
  have hqmem : MemLp (fun _ : PParabolic.FunctionSpaces.Evolution.Time a b => q) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    memLp_const q
  have hQi : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => q (v t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hqmem hv
  have hqInt :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, q (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∫ x, inner ℝ (PParabolic.Equation.pFlux p (g x))
          ((v t).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    apply integral_congr_ae
    filter_upwards with t
    exact hq (v t)
  have h := henergy v hv hpos
  rw [integral_add hEi hQi] at h
  rw [hqInt] at h
  simpa only [PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySubsolution, zero_apply, zero_add] using h

private theorem rn136b_positive_cap_minimum
    {n : ℕ} {D : Set (PParabolic.Space n)} {x₀ : PParabolic.Space n} {t₀ r : ℝ}
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKspace : ∀ z ∈ K, z.1 ∈ closure D)
    (hQ : (K \ {z | PParabolic.spatialLength (z.1-x₀)^2 + (z.2-t₀)^2 < r^2}).Nonempty)
    (hr : 0 < r) (b : PParabolic.Space n → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (hbzero : b x₀ = 0)
    (hbpos : ∀ x ∈ closure D, x ≠ x₀ → 0 < b x) :
    IsCompact (K \ {z | PParabolic.spatialLength (z.1-x₀)^2 + (z.2-t₀)^2 < r^2}) ∧
    ∃ m z₀,
      0 < m ∧
      z₀ ∈ K \ {z | PParabolic.spatialLength (z.1-x₀)^2 + (z.2-t₀)^2 < r^2} ∧
      m = b z₀.1 + |z₀.2-t₀| ∧
      ∀ z ∈ K \ {z | PParabolic.spatialLength (z.1-x₀)^2 + (z.2-t₀)^2 < r^2},
        m ≤ b z.1 + |z.2-t₀| := by
  let d2 : PParabolic.Space n × ℝ → ℝ := fun z =>
    PParabolic.spatialLength (z.1-x₀)^2 + (z.2-t₀)^2
  let Q : Set (PParabolic.Space n × ℝ) := K \ {z | d2 z < r^2}
  have hd2 : Continuous d2 := by
    change Continuous (fun z : PParabolic.Space n × ℝ =>
      PParabolic.spatialLength (z.1-x₀)^2 + (z.2-t₀)^2)
    have hspatial : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
        (PParabolic.HilbertVec.ofVecL n).continuous.norm
    exact ((hspatial.comp (continuous_fst.sub continuous_const)).pow 2).add
      ((continuous_snd.sub continuous_const).pow 2)
  have hQeq : Q = K ∩ {z | r^2 ≤ d2 z} := by
    ext z
    simp [Q, not_lt]
  have hQcompact : IsCompact Q := by
    rw [hQeq]
    exact hK.inter_right (isClosed_le continuous_const hd2)
  have hKQcompact :
      IsCompact (K \ {z | PParabolic.spatialLength (z.1-x₀)^2 + (z.2-t₀)^2 < r^2}) := by
    simpa [Q, d2] using hQcompact
  have hg : Continuous (fun z : PParabolic.Space n × ℝ => b z.1 + |z.2-t₀|) := by
    exact (hb.continuous.comp continuous_fst).add
      (continuous_abs.comp (continuous_snd.sub continuous_const))
  have hpositive : ∀ z ∈ Q, 0 < b z.1 + |z.2-t₀| := by
    intro z hz
    have hxcl := hKspace z hz.1
    have hbnonneg : 0 ≤ b z.1 := by
      by_cases heq : z.1 = x₀
      · simp [heq, hbzero]
      · exact le_of_lt (hbpos z.1 hxcl heq)
    have htNonneg : 0 ≤ |z.2-t₀| := abs_nonneg _
    by_contra hnot
    have hsum : b z.1 + |z.2-t₀| ≤ 0 := le_of_not_gt hnot
    have hbval : b z.1 = 0 := by nlinarith
    have htval : z.2 = t₀ := by
      have habs : |z.2-t₀| = 0 := by nlinarith
      have heq := abs_eq_zero.mp habs
      linarith
    have hxval : z.1 = x₀ := by
      by_contra hne
      exact (ne_of_gt (hbpos z.1 hxcl hne)) hbval
    have hzval : z = (x₀,t₀) := Prod.ext hxval htval
    subst z
    have hdzero : d2 (x₀,t₀) = 0 := by simp [d2, PParabolic.Analysis.spatialLength_eq_norm]
    have hr2 : 0 < r^2 := sq_pos_of_pos hr
    have hball : d2 (x₀,t₀) < r^2 := by rw [hdzero]; exact hr2
    have hnotball : ¬ d2 (x₀,t₀) < r^2 := hz.2
    exact hnotball hball
  obtain ⟨z₀,hz₀,hmin⟩ := hQcompact.exists_isMinOn hQ hg.continuousOn
  refine ⟨hKQcompact,b z₀.1 + |z₀.2-t₀|,z₀,hpositive z₀ hz₀,hz₀,rfl,?_⟩
  intro z hz
  exact hmin hz

private theorem rn136b_energy_solution_graph_subsolution
    (hDb : Bornology.IsBounded D)
    {a H : ℝ} (hH : 0 < H) {F : PParabolic.Existence.Replacement.SmoothLifting D a (a+H)}
    (S : PParabolic.BoxUnionEnergySolution p hD hDb hH F)
    (Ld : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H))
    (hLd : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H),
      (Ld t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative F x t)
    (e : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (he : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), ∀ v : PParabolic.MixedGraph p hD,
      e t v = inner ℝ (Ld.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)) :
    PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySubsolution p hD a (a+H) S.derivative e
      (fun t x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S.correction t x) := by
  intro v hv hpos
  have htest := S.weakEquation.test v hv
  have hforce (t : PParabolic.FunctionSpaces.Evolution.Time a (a+H)) :
      e t (v t) = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t (v t) := by
    rw [he]
    rw [L2.inner_def]
    unfold PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative
    apply integral_congr_ae
    filter_upwards [hLd (PParabolic.FunctionSpaces.Evolution.Time.toClosed t), ae_restrict_mem hD.measurableSet]
      with x hx hxD
    have hx' : (Ld.interior t : PParabolic.Space n → ℝ) x =
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
      change (Ld (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) : PParabolic.Space n → ℝ) x = _
      rw [hx]
    rw [hx']
    simp only [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative, RCLike.inner_apply, conj_trivial]
    ring
  have hforceInt :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), e t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) =
        ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H) := by
    apply integral_congr_ae
    exact Eventually.of_forall hforce
  have hweak := htest.2.2.2
  have hE : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+H) => e t (v t))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) :=
    htest.2.2.1.congr (Eventually.of_forall (fun t => (hforce t).symm))
  have hflux :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F S.correction t (v t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), (∫ x, inner ℝ
        (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S.correction t x))
        ((v t).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H) := by
    rfl
  have hsplit := rn136b_time_integral_add
    (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+H) => S.derivative t (v t))
    (fun t => e t (v t)) htest.1 hE
  rw [← hflux]
  rw [hsplit]
  linarith [hweak, hforceInt]


private theorem rn136b_energy_solution_graph_supersolution
    (hDb : Bornology.IsBounded D)
    {a H : ℝ} (hH : 0 < H) {F : PParabolic.Existence.Replacement.SmoothLifting D a (a+H)}
    (S : PParabolic.BoxUnionEnergySolution p hD hDb hH F)
    (Ld : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H))
    (hLd : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H),
      (Ld t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative F x t)
    (e : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (he : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), ∀ v : PParabolic.MixedGraph p hD,
      e t v = inner ℝ (Ld.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)) :
    PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySupersolution p hD a (a+H) S.derivative e
      (fun t x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S.correction t x) := by
  intro v hv hpos
  have htest := S.weakEquation.test v hv
  have hforce (t : PParabolic.FunctionSpaces.Evolution.Time a (a+H)) :
      e t (v t) = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t (v t) := by
    rw [he]
    rw [L2.inner_def]
    unfold PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative
    apply integral_congr_ae
    filter_upwards [hLd (PParabolic.FunctionSpaces.Evolution.Time.toClosed t), ae_restrict_mem hD.measurableSet]
      with x hx hxD
    have hx' : (Ld.interior t : PParabolic.Space n → ℝ) x =
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
      change (Ld (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) : PParabolic.Space n → ℝ) x = _
      rw [hx]
    rw [hx']
    simp only [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative, RCLike.inner_apply, conj_trivial]
    ring
  have hforceInt :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), e t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) =
        ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H) := by
    apply integral_congr_ae
    exact Eventually.of_forall hforce
  have hweak := htest.2.2.2
  have hE : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+H) => e t (v t))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) :=
    htest.2.2.1.congr (Eventually.of_forall (fun t => (hforce t).symm))
  have hflux :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F S.correction t (v t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), (∫ x, inner ℝ
        (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S.correction t x))
        ((v t).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H) := by
    rfl
  have hsplit := rn136b_time_integral_add
    (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+H) => S.derivative t (v t))
    (fun t => e t (v t)) htest.1 hE
  rw [← hflux]
  rw [hsplit]
  linarith [hweak, hforceInt]

private theorem rn136b_solution_gradient_ae
    (hDb : Bornology.IsBounded D) {a H : ℝ} (hH : 0 < H)
    {F : PParabolic.Existence.Replacement.SmoothLifting D a (a+H)}
    (S : PParabolic.BoxUnionEnergySolution p hD hDb hH F)
    (ℓ : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.Sobolev p hD)
    (hgrad : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
      ((ℓ t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
      (fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S.correction t x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (S.correction t)+ℓ t).val.snd x := by
  intro t
  have hgraph : (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (S.correction t) : PParabolic.Space n → PParabolic.HilbertVec n)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (S.correction t)).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
    have hLp : (S.correction t).val.fst.val.snd =
        (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (S.correction t)).val.snd := by
      rfl
    exact Lp.ext_iff.mp hLp
  have hsum := Lp.coeFn_add
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (S.correction t)).val.snd (ℓ t).val.snd
  filter_upwards [hgraph,hgrad t, hsum] with x hgraph hxgrad hsum
  change PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (S.correction t) x +
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) =
      ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (S.correction t)).val.snd +
        (ℓ t).val.snd) x
  rw [hsum]
  change PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (S.correction t) x +
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) =
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (S.correction t)).val.snd x +
        (ℓ t).val.snd x
  rw [hgraph, hxgrad]

private theorem rn136b_graph_supersolution_gradient_congr
    {a b : ℝ} (d e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (G₁ G₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Space n → PParabolic.HilbertVec n)
    (hG : ∀ t, G₁ t =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] G₂ t)
    (hsuper : PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySupersolution p hD a b d e G₁) :
    PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySupersolution p hD a b d e G₂ := by
  intro v hv hpos
  have h := hsuper v hv hpos
  have hflux (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G₁ t x)) ((v t).val.fst.val.snd x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G₂ t x)) ((v t).val.fst.val.snd x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    apply integral_congr_ae
    filter_upwards [hG t] with x hx
    rw [hx]
  have htime :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G₁ t x))
        ((v t).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G₂ t x))
        ((v t).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    apply integral_congr_ae
    exact Eventually.of_forall hflux
  rw [← htime]
  exact h

private theorem rn136b_graph_subsolution_gradient_congr
    {a b : ℝ} (d e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (G₁ G₂ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Space n → PParabolic.HilbertVec n)
    (hG : ∀ t, G₁ t =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] G₂ t)
    (hsub : PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySubsolution p hD a b d e G₁) :
    PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySubsolution p hD a b d e G₂ := by
  intro v hv hpos
  have h := hsub v hv hpos
  have hflux (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G₁ t x)) ((v t).val.fst.val.snd x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G₂ t x)) ((v t).val.fst.val.snd x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    apply integral_congr_ae
    filter_upwards [hG t] with x hx
    rw [hx]
  have htime :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G₁ t x))
        ((v t).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G₂ t x))
        ((v t).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    apply integral_congr_ae
    exact Eventually.of_forall hflux
  rw [← htime]
  exact h

end

private theorem rn136b_hpath_add_ae {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (U V : PParabolic.FunctionSpaces.Evolution.HPath D a b) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) :
    ((U+V) t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      ((U t : PParabolic.Space n → ℝ) + (V t : PParabolic.Space n → ℝ)) := by
  have h := Lp.coeFn_add (U t) (V t)
  simpa only [ContinuousMap.add_apply] using h

private theorem rn136b_valueLp_zero_ae {n : ℕ} {D : Set (PParabolic.Space n)}
    (u : PParabolic.FunctionSpaces.ValueLp D) (hu : u = 0) :
    (u : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => 0 := by
  filter_upwards [Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
  simpa [hu] using hx

section LateralNode
variable {n : ℕ} (p : PParabolic.Exponent) (lo hi : PParabolic.Space n)
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.rn136bNodeGraphAdd :
    NormedAddCommGroup
      (PParabolic.MixedGraph p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi)) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi)
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.rn136bNodeGraphSpace :
    NormedSpace ℝ (PParabolic.MixedGraph p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi)) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi)
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.rn136bNodeDualAdd :
    NormedAddCommGroup (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi))) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ
    (PParabolic.MixedGraph p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi)) ℝ
    (inferInstance : NormedAddCommGroup
      (PParabolic.MixedGraph p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi)))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi))
    inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.rn136bNodeDualSpace :
    NormedSpace ℝ (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi))) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ
    (PParabolic.MixedGraph p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi)) ℝ
    (inferInstance : SeminormedAddCommGroup
      (PParabolic.MixedGraph p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi)))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi))
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

private theorem rn136b_lateral_comparison_upper
    {a b δ : ℝ} (f0 : ℝ)
    (hab : a < b) (hδ : 0 < δ)
    (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting (PParabolic.Analysis.Comparison.spatialBox lo hi) a
      (a + ((b-a)+δ)))
    (S : ∀ j, PParabolic.BoxUnionEnergySolution p
      (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi)
      ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure)
      (by linarith : 0 < (b-a)+δ) (F j))
    (x₀ : PParabolic.Space n) (t₀ ε : ℝ) (J : ℕ)
    (P : Set (PParabolic.Space n × ℝ))
    (hP : P =
      ((closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ ({a} : Set ℝ)) ∪
        (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (b+δ))))
    (cap : PParabolic.Space n → ℝ)
    (hcapSmooth : ContDiff ℝ (⊤ : ℕ∞) cap)
    (L A : ℝ)
    (hDb : Bornology.IsBounded (PParabolic.Analysis.Comparison.spatialBox lo hi))
    (hH : 0 < (b-a)+δ)
    (hAT : a < a+((b-a)+δ)) (hn : 1 ≤ n)
    (hweak' : PParabolic.IsWeakSupersolution p
      (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a (a+((b-a)+δ)))
      (fun z => A*cap z.1+L*|z.2-t₀|))
    (hordersTop : ∀ j, J ≤ j → ∀ z ∈ P,
      f0-ε-(A*cap z.1+L*|z.2-t₀|) ≤ (F j).toFun z ∧
      (F j).toFun z ≤ f0+ε+(A*cap z.1+L*|z.2-t₀|)) :
    ∀ j, J ≤ j →
      ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a (a+((b-a)+δ))
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+((b-a)+δ)),
        ∀ᵐ x : PParabolic.Space n ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Analysis.Comparison.spatialBox lo hi),
          (S j).path.interior t x+(F j).toFun (x,t.val) ≤
            f0+ε+(A*cap x+L*|t.val-t₀|) := by
  let D : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox lo hi
  let H : ℝ := (b-a)+δ
  let T : ℝ := a+H
  have hD : IsOpen D := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hT : T = b+δ := by dsimp [T,H]; ring
  let Bup : PParabolic.Space n × ℝ → ℝ := fun z =>
    f0+ε+(A*cap z.1+L*|z.2-t₀|)
  let Blo : PParabolic.Space n × ℝ → ℝ := fun z =>
    f0-ε-(A*cap z.1+L*|z.2-t₀|)
  have hBupcont : ContinuousOn Bup (closure D ×ˢ Icc a T) := by
    have hc : Continuous (fun z : PParabolic.Space n × ℝ => cap z.1) :=
      hcapSmooth.continuous.comp continuous_fst
    have ht : Continuous (fun z : PParabolic.Space n × ℝ => |z.2-t₀|) :=
      continuous_abs.comp (continuous_snd.sub continuous_const)
    have h0 : Continuous (fun _ : PParabolic.Space n × ℝ => f0) := continuous_const
    have hε : Continuous (fun _ : PParabolic.Space n × ℝ => ε) := continuous_const
    have hA : Continuous (fun _ : PParabolic.Space n × ℝ => A) := continuous_const
    have hL : Continuous (fun _ : PParabolic.Space n × ℝ => L) := continuous_const
    change ContinuousOn (fun z : PParabolic.Space n × ℝ =>
      f0+ε+(A*cap z.1+L*|z.2-t₀|)) _
    have hcont : Continuous (fun z : PParabolic.Space n × ℝ =>
        f0+ε+(A*cap z.1+L*|z.2-t₀|)) := by
      fun_prop
    exact hcont.continuousOn
  have hBlocont : ContinuousOn Blo (closure D ×ˢ Icc a T) := by
    have hc : Continuous (fun z : PParabolic.Space n × ℝ => cap z.1) :=
      hcapSmooth.continuous.comp continuous_fst
    have ht : Continuous (fun z : PParabolic.Space n × ℝ => |z.2-t₀|) :=
      continuous_abs.comp (continuous_snd.sub continuous_const)
    have h0 : Continuous (fun _ : PParabolic.Space n × ℝ => f0) := continuous_const
    have hε : Continuous (fun _ : PParabolic.Space n × ℝ => ε) := continuous_const
    have hA : Continuous (fun _ : PParabolic.Space n × ℝ => A) := continuous_const
    have hL : Continuous (fun _ : PParabolic.Space n × ℝ => L) := continuous_const
    change ContinuousOn (fun z : PParabolic.Space n × ℝ =>
      f0-ε-(A*cap z.1+L*|z.2-t₀|)) _
    exact ((h0.sub hε).sub ((hA.mul hc).add (hL.mul ht))).continuousOn
  have hFcont (j : ℕ) : ContinuousOn (F j).toFun (closure D ×ˢ Icc a T) :=
    ((F j).smooth.continuousOn).mono (F j).contains
  intro j hj
  let Fj : PParabolic.Existence.Replacement.SmoothLifting D a T := F j
  let Sj : PParabolic.BoxUnionEnergySolution p hD hDb hH Fj := S j
  obtain ⟨Lf,Ldf,G,hLf,hLdf,hG,hGc,hGnear⟩ :=
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.orderedLift_hpath_and_timeDerivative hD hDb Fj
  obtain ⟨ellF,hellF,hellFvalue,hellFgrad⟩ :=
    rn136b_smooth_lift_sobolev p hD hDb Fj
  let eF : PParabolic.FunctionSpaces.Evolution.Time a T → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    fun t => PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ldf.interior t)
  have heF : MemLp eF p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a T) :=
    rn136b_lift_dual_memLp p hD Ldf
  have heFvalue : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a T, ∀ v : PParabolic.MixedGraph p hD,
      eF t v = inner ℝ (Ldf.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) := by
    intro t v
    rfl
  have hLfId := rn136b_smooth_lift_time_identity p hD hDb Fj
    Lf Ldf G hG hGc hGnear hLf hLdf
  have hWd : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a T, Sj.derivative t v*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a T, inner ℝ (Sj.path (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)*deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T) := by
    intro v φ hφ hcφ hsφ
    have hh := Sj.pathDerivative.test v φ hφ hcφ hsφ
    change (∫ t : PParabolic.FunctionSpaces.Evolution.Time a T, Sj.derivative t v*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a T,
        inner ℝ (Sj.path.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)*deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T)
    have hh' : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a T,
        inner ℝ (Sj.path.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)*deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a T, Sj.derivative t v*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T) := by
      simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior] using hh
    rw [hh']
    ring
  have hWv : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T,
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (Sj.correction t) = Sj.path.interior t :=
    Sj.pathRep
  have hFv : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T,
      ((ellF t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => Fj.toFun (x,t.val) := by
    filter_upwards with t
    exact hellFvalue t
  have hFbnd : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a T, ∀ x ∈ frontier D,
      Fj.toFun (x,t.val) ≤ Bup (x,t.val) := by
    intro t x hx
    have hmem : (x,t.val) ∈ P := by
      rw [hP]
      simp only [mem_union,mem_prod]
      exact Or.inr ⟨hx,⟨t.property.1, by simpa [hT] using t.property.2⟩⟩
    exact (hordersTop j hj (x,t.val) hmem).2
  obtain ⟨ellBup,ellLup,hMemBup,hMemLup,hBupval,hLupval,hBupgrad,hLupgrad⟩ :=
    PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.barrier_lifts_sobolev p hD hDb a T x₀ 0 L (f0) ε A t₀ cap hcapSmooth
  obtain ⟨Uup,eUp,qUp,hUup,heUp,hevalUp,hderUp,hqUp,henergyUp⟩ :=
    PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.lateral_barrier_shifted_graph_supersolution
      (p:=p) (D:=D) (hD:=hD) hn hDb hAT cap hcapSmooth
      (f0) ε A L t₀ hweak'
  let gUp : PParabolic.Space n → PParabolic.HilbertVec n := fun x => PParabolic.HilbertVec.ofVec
    (fun i => fderiv ℝ (fun y : PParabolic.Space n => f0+ε+A*cap y) x (PParabolic.FunctionSpaces.Internal.basisVec i))
  have hqUp' : ∀ v : PParabolic.MixedGraph p hD, qUp v =
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p (gUp x))
        ((v.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    intro v
    simpa [gUp] using hqUp v
  have hgraphUp0 : PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySupersolution p hD a T (fun _ => 0) eUp
      (fun _ x => gUp x) :=
    rn136b_graph_supersolution_of_flux_pairing p hD eUp qUp gUp heUp hqUp'
      henergyUp
  have hgradUp : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a T,
      (fun x => gUp x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD
          (0 : PParabolic.MixedGraph p hD)+ellLup t).val.snd x := by
    intro t
    have hzero : PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD
        (0 : PParabolic.MixedGraph p hD) = 0 := map_zero _
    have hsum : PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD
        (0 : PParabolic.MixedGraph p hD)+ellLup t = ellLup t := by
      rw [hzero, zero_add]
    filter_upwards [hLupgrad t] with x hx
    rw [hsum]
    exact hx.symm
  have hgraphUp : PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySupersolution p hD a T (fun _ => 0) eUp
      (fun t x => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD
        (0 : PParabolic.MixedGraph p hD)+ellLup t).val.snd x) :=
    rn136b_graph_supersolution_gradient_congr p hD (fun _ => 0) eUp
      (fun _ x => gUp x)
      (fun t x => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD
        (0 : PParabolic.MixedGraph p hD)+ellLup t).val.snd x) hgradUp hgraphUp0
  have hWzero : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T,
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (0 : PParabolic.MixedGraph p hD) = (0 : PParabolic.FunctionSpaces.Evolution.HPath D a T).interior t :=
    Eventually.of_forall (fun t => by
      simp only [map_zero,PParabolic.FunctionSpaces.Evolution.HPath.interior,ContinuousMap.zero_apply])
  have hLzero : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a T, (0 : PParabolic.FunctionSpaces.Evolution.Time a T → StrongDual ℝ (PParabolic.MixedGraph p hD)) t v*
        φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a T, inner ℝ ((0 : PParabolic.FunctionSpaces.Evolution.HPath D a T) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)*deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T) := by
    intro v φ hφ hcφ hsφ
    simp
  have hLupval' : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a T,
      ((ellLup t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => Bup (x,t.val) := by
    intro t
    filter_upwards [hLupval t] with x hx
    calc
      ((ellLup t).val.fst : PParabolic.Space n → ℝ) x =
          f0+ε+A*cap x+L*|t.val-t₀| := hx
      _ = Bup (x,t.val) := by simp [Bup]; ring
  have hUupval' : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a T,
      (Uup t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => Bup (x,t.val) := by
    intro t
    filter_upwards [hUup t] with x hx
    calc
      (Uup t : PParabolic.Space n → ℝ) x =
          f0+ε+A*cap x+L*|t.val-t₀| := hx
      _ = Bup (x,t.val) := by simp [Bup]; ring
  have hinitUp : ∀ᵐ x : PParabolic.Space n ∂PParabolic.FunctionSpaces.spatialMeasure D,
      (Sj.path+Lf) (PParabolic.FunctionSpaces.Evolution.initialTime hAT) x ≤ ((0 : PParabolic.FunctionSpaces.Evolution.HPath D a T)+Uup) (PParabolic.FunctionSpaces.Evolution.initialTime hAT) x := by
    have hadd₁ := rn136b_hpath_add_ae Sj.path Lf (PParabolic.FunctionSpaces.Evolution.initialTime hAT)
    have hadd₂ := rn136b_hpath_add_ae (0 : PParabolic.FunctionSpaces.Evolution.HPath D a T) Uup (PParabolic.FunctionSpaces.Evolution.initialTime hAT)
    have hzero₁ := rn136b_valueLp_zero_ae (Sj.path (PParabolic.FunctionSpaces.Evolution.initialTime hAT)) Sj.initialZero
    have hzero₂ := rn136b_valueLp_zero_ae (0 : PParabolic.FunctionSpaces.ValueLp D) rfl
    filter_upwards [ae_restrict_mem hD.measurableSet,
      hLf (PParabolic.FunctionSpaces.Evolution.initialTime hAT), hUup (PParabolic.FunctionSpaces.Evolution.initialTime hAT), hadd₁, hadd₂,
      hzero₁, hzero₂] with x hxD hxF hxU hadd₁ hadd₂ hzero₁ hzero₂
    have hxcl : x ∈ closure D := subset_closure hxD
    have hbd := (hordersTop j hj (x,a) (by
      rw [hP]
      simp only [mem_union,mem_prod]
      exact Or.inl ⟨hxcl,by simp⟩)).2
    have hxF' : (Lf (PParabolic.FunctionSpaces.Evolution.initialTime hAT) : PParabolic.Space n → ℝ) x = Fj.toFun (x,a) := by
      simpa [PParabolic.FunctionSpaces.Evolution.initialTime] using hxF
    have hxU' : (Uup (PParabolic.FunctionSpaces.Evolution.initialTime hAT) : PParabolic.Space n → ℝ) x =
        PParabolic.Equation.Internal.Comparison.lateralTimeBarrier cap (f0) ε A L t₀ (x,a) := by
      simpa [PParabolic.FunctionSpaces.Evolution.initialTime] using hxU
    have hleft : ((Sj.path+Lf) (PParabolic.FunctionSpaces.Evolution.initialTime hAT) : PParabolic.FunctionSpaces.ValueLp D) x = Fj.toFun (x,a) := by
      calc
        ((Sj.path+Lf) (PParabolic.FunctionSpaces.Evolution.initialTime hAT) : PParabolic.FunctionSpaces.ValueLp D) x =
            (Sj.path (PParabolic.FunctionSpaces.Evolution.initialTime hAT) : PParabolic.FunctionSpaces.ValueLp D) x +
              (Lf (PParabolic.FunctionSpaces.Evolution.initialTime hAT) : PParabolic.FunctionSpaces.ValueLp D) x := hadd₁
        _ = Fj.toFun (x,a) := by rw [hzero₁, hxF']; simp
    have hright : (((0 : PParabolic.FunctionSpaces.Evolution.HPath D a T)+Uup) (PParabolic.FunctionSpaces.Evolution.initialTime hAT) : PParabolic.FunctionSpaces.ValueLp D) x =
        Bup (x,a) := by
      calc
        (((0 : PParabolic.FunctionSpaces.Evolution.HPath D a T)+Uup) (PParabolic.FunctionSpaces.Evolution.initialTime hAT) : PParabolic.FunctionSpaces.ValueLp D) x =
            (0 : PParabolic.FunctionSpaces.ValueLp D) x + (Uup (PParabolic.FunctionSpaces.Evolution.initialTime hAT) : PParabolic.FunctionSpaces.ValueLp D) x := hadd₂
        _ = Bup (x,a) := by
          rw [hzero₂, hxU']
          dsimp [PParabolic.Equation.Internal.Comparison.lateralTimeBarrier, Bup]
          ring
    rw [hleft, hright]
    simpa [Bup,PParabolic.Equation.Internal.Comparison.lateralTimeBarrier] using hbd
  have hgraphSolution : PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySupersolution p hD a T Sj.derivative eF
      (fun t x => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (Sj.correction t)+ellF t).val.snd x) := by
    have hbase := rn136b_energy_solution_graph_supersolution
      p hD hDb hH Sj Ldf hLdf eF heFvalue
    have hgradSol := rn136b_solution_gradient_ae p hD hDb hH Sj ellF hellFgrad
    exact rn136b_graph_supersolution_gradient_congr p hD Sj.derivative eF
      (fun t x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p Fj Sj.correction t x)
      (fun t x => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD
        (Sj.correction t)+ellF t).val.snd x) hgradSol hbase
  have hgraphSolutionSub : PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySubsolution p hD a T Sj.derivative eF
      (fun t x => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD
        (Sj.correction t)+ellF t).val.snd x) := by
    have hbase := rn136b_energy_solution_graph_subsolution
      p hD hDb hH Sj Ldf hLdf eF heFvalue
    have hgradSol := rn136b_solution_gradient_ae p hD hDb hH Sj ellF hellFgrad
    exact rn136b_graph_subsolution_gradient_congr p hD Sj.derivative eF
      (fun t x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p Fj Sj.correction t x)
      (fun t x => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD
        (Sj.correction t)+ellF t).val.snd x) hgradSol hbase
  have hcompareUp := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_barrier_lift_comparison p hD hn hDb hAT
    Sj.correction (fun _ => 0) Sj.correctionMemLp (memLp_const 0)
    ellF ellLup hellF hMemLup Fj.toFun Bup
    (hFcont j) (by
      intro z hz
      exact hBupcont z hz)
    hFv (by
      filter_upwards with t
      exact hLupval' t)
    Sj.path (0 : PParabolic.FunctionSpaces.Evolution.HPath D a T) Lf Uup hWv hWzero hLf
    (by
      exact hUupval')
    Sj.derivative eF (fun _ => 0) eUp Sj.derivativeMemLp heF
    (memLp_const 0) heUp hWd hLfId hLzero hderUp
    (by
      intro t x hx
      exact hFbnd t x hx)
    hgraphSolutionSub hgraphUp hinitUp
  have hcompareHigh := hcompareUp.2
  filter_upwards [hcompareHigh] with t hcomp
  have hadd₁ := rn136b_hpath_add_ae Sj.path Lf (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hadd₂ := rn136b_hpath_add_ae (0 : PParabolic.FunctionSpaces.Evolution.HPath D a T) Uup (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hzero := rn136b_valueLp_zero_ae (0 : PParabolic.FunctionSpaces.ValueLp D) rfl
  filter_upwards [hcomp, hLf (PParabolic.FunctionSpaces.Evolution.Time.toClosed t), hUup (PParabolic.FunctionSpaces.Evolution.Time.toClosed t),
    hadd₁, hadd₂, hzero] with x hcomp hF hU hadd₁ hadd₂ hzero
  have hxU : (Uup (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) : PParabolic.Space n → ℝ) x = Bup (x,t.val) := by
    calc
      (Uup (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) : PParabolic.Space n → ℝ) x =
          PParabolic.Equation.Internal.Comparison.lateralTimeBarrier cap f0 ε A L t₀ (x,t.val) := hU
      _ = Bup (x,t.val) := by dsimp [PParabolic.Equation.Internal.Comparison.lateralTimeBarrier,Bup]; ring
  rw [hadd₁, hadd₂] at hcomp
  simp only [ContinuousMap.zero_apply, Pi.add_apply] at hcomp
  rw [hzero] at hcomp
  rw [hF, hxU] at hcomp
  simpa only [zero_add, PParabolic.FunctionSpaces.Evolution.HPath.interior, PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val] using hcomp

private theorem rn136b_lateral_comparison_lower
    {a b δ : ℝ} (f0 : ℝ)
    (hab : a < b) (hδ : 0 < δ)
    (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting (PParabolic.Analysis.Comparison.spatialBox lo hi) a
      (a + ((b-a)+δ)))
    (S : ∀ j, PParabolic.BoxUnionEnergySolution p
      (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi)
      ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure)
      (by linarith : 0 < (b-a)+δ) (F j))
    (x₀ : PParabolic.Space n) (t₀ ε : ℝ) (J : ℕ)
    (P : Set (PParabolic.Space n × ℝ))
    (hP : P =
      ((closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ ({a} : Set ℝ)) ∪
        (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (b+δ))))
    (cap : PParabolic.Space n → ℝ)
    (hcapSmooth : ContDiff ℝ (⊤ : ℕ∞) cap)
    (L A : ℝ)
    (hDb : Bornology.IsBounded (PParabolic.Analysis.Comparison.spatialBox lo hi))
    (hH : 0 < (b-a)+δ)
    (hAT : a < a+((b-a)+δ)) (hn : 1 ≤ n)
    (hweak' : PParabolic.IsWeakSupersolution p
      (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a (a+((b-a)+δ)))
      (fun z => A*cap z.1+L*|z.2-t₀|))
    (hordersTop : ∀ j, J ≤ j → ∀ z ∈ P,
      f0-ε-(A*cap z.1+L*|z.2-t₀|) ≤ (F j).toFun z ∧
      (F j).toFun z ≤ f0+ε+(A*cap z.1+L*|z.2-t₀|)) :
    ∀ j, J ≤ j →
      ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a (a+((b-a)+δ))
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+((b-a)+δ)),
        ∀ᵐ x : PParabolic.Space n ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Analysis.Comparison.spatialBox lo hi),
          f0-ε-(A*cap x+L*|t.val-t₀|) ≤
            (S j).path.interior t x+(F j).toFun (x,t.val) := by
  let D : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox lo hi
  let H : ℝ := (b-a)+δ
  let T : ℝ := a+H
  have hD : IsOpen D := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hT : T = b+δ := by dsimp [T,H]; ring
  let Bup : PParabolic.Space n × ℝ → ℝ := fun z =>
    f0+ε+(A*cap z.1+L*|z.2-t₀|)
  let Blo : PParabolic.Space n × ℝ → ℝ := fun z =>
    f0-ε-(A*cap z.1+L*|z.2-t₀|)
  have hBupcont : ContinuousOn Bup (closure D ×ˢ Icc a T) := by
    have hc : Continuous (fun z : PParabolic.Space n × ℝ => cap z.1) :=
      hcapSmooth.continuous.comp continuous_fst
    have ht : Continuous (fun z : PParabolic.Space n × ℝ => |z.2-t₀|) :=
      continuous_abs.comp (continuous_snd.sub continuous_const)
    have h0 : Continuous (fun _ : PParabolic.Space n × ℝ => f0) := continuous_const
    have hε : Continuous (fun _ : PParabolic.Space n × ℝ => ε) := continuous_const
    have hA : Continuous (fun _ : PParabolic.Space n × ℝ => A) := continuous_const
    have hL : Continuous (fun _ : PParabolic.Space n × ℝ => L) := continuous_const
    change ContinuousOn (fun z : PParabolic.Space n × ℝ =>
      f0+ε+(A*cap z.1+L*|z.2-t₀|)) _
    have hcont : Continuous (fun z : PParabolic.Space n × ℝ =>
        f0+ε+(A*cap z.1+L*|z.2-t₀|)) := by
      fun_prop
    exact hcont.continuousOn
  have hBlocont : ContinuousOn Blo (closure D ×ˢ Icc a T) := by
    have hc : Continuous (fun z : PParabolic.Space n × ℝ => cap z.1) :=
      hcapSmooth.continuous.comp continuous_fst
    have ht : Continuous (fun z : PParabolic.Space n × ℝ => |z.2-t₀|) :=
      continuous_abs.comp (continuous_snd.sub continuous_const)
    have h0 : Continuous (fun _ : PParabolic.Space n × ℝ => f0) := continuous_const
    have hε : Continuous (fun _ : PParabolic.Space n × ℝ => ε) := continuous_const
    have hA : Continuous (fun _ : PParabolic.Space n × ℝ => A) := continuous_const
    have hL : Continuous (fun _ : PParabolic.Space n × ℝ => L) := continuous_const
    change ContinuousOn (fun z : PParabolic.Space n × ℝ =>
      f0-ε-(A*cap z.1+L*|z.2-t₀|)) _
    exact ((h0.sub hε).sub ((hA.mul hc).add (hL.mul ht))).continuousOn
  have hFcont (j : ℕ) : ContinuousOn (F j).toFun (closure D ×ˢ Icc a T) :=
    ((F j).smooth.continuousOn).mono (F j).contains
  intro j hj
  let Fj : PParabolic.Existence.Replacement.SmoothLifting D a T := F j
  let Sj : PParabolic.BoxUnionEnergySolution p hD hDb hH Fj := S j
  obtain ⟨Lf,Ldf,G,hLf,hLdf,hG,hGc,hGnear⟩ :=
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.orderedLift_hpath_and_timeDerivative hD hDb Fj
  obtain ⟨ellF,hellF,hellFvalue,hellFgrad⟩ :=
    rn136b_smooth_lift_sobolev p hD hDb Fj
  let eF : PParabolic.FunctionSpaces.Evolution.Time a T → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    fun t => PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ldf.interior t)
  have heF : MemLp eF p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a T) :=
    rn136b_lift_dual_memLp p hD Ldf
  have heFvalue : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a T, ∀ v : PParabolic.MixedGraph p hD,
      eF t v = inner ℝ (Ldf.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) := by
    intro t v
    rfl
  have hLfId := rn136b_smooth_lift_time_identity p hD hDb Fj
    Lf Ldf G hG hGc hGnear hLf hLdf
  have hWd : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a T, Sj.derivative t v*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a T, inner ℝ (Sj.path (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)*deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T) := by
    intro v φ hφ hcφ hsφ
    have hh := Sj.pathDerivative.test v φ hφ hcφ hsφ
    change (∫ t : PParabolic.FunctionSpaces.Evolution.Time a T, Sj.derivative t v*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a T,
        inner ℝ (Sj.path.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)*deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T)
    have hh' : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a T,
        inner ℝ (Sj.path.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)*deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a T, Sj.derivative t v*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T) := by
      simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior] using hh
    rw [hh']
    ring
  have hWv : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T,
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (Sj.correction t) = Sj.path.interior t :=
    Sj.pathRep
  have hFv : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T,
      ((ellF t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => Fj.toFun (x,t.val) := by
    filter_upwards with t
    exact hellFvalue t
  have hgraphSolution : PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySupersolution p hD a T Sj.derivative eF
      (fun t x => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (Sj.correction t)+ellF t).val.snd x) := by
    have hbase := rn136b_energy_solution_graph_supersolution
      p hD hDb hH Sj Ldf hLdf eF heFvalue
    have hgradSol := rn136b_solution_gradient_ae p hD hDb hH Sj ellF hellFgrad
    exact rn136b_graph_supersolution_gradient_congr p hD Sj.derivative eF
      (fun t x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p Fj Sj.correction t x)
      (fun t x => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD
        (Sj.correction t)+ellF t).val.snd x) hgradSol hbase
  obtain ⟨ellBlo,ellLlo,hMemBlo,hMemLlo,hBloval,hLloval,hBlograd,hLlograd⟩ :=
    PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.barrier_lifts_sobolev p hD hDb a T x₀ 0 L (-f0) ε A t₀ cap hcapSmooth
  obtain ⟨Ulo,eLo,qLo,hUlo,heLo,hevalLo,hderLo,hqLo,henergyLo,hsubLo⟩ :=
    PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.lateral_barrier_shifted_graph_signed
      (p:=p) (D:=D) (hD:=hD) hn hDb hAT cap hcapSmooth
      (-f0) ε A L t₀ hweak'
  let gLo : PParabolic.Space n → PParabolic.HilbertVec n := fun x => PParabolic.HilbertVec.ofVec
    (fun i => fderiv ℝ (fun y : PParabolic.Space n => -f0+ε+A*cap y) x (PParabolic.FunctionSpaces.Internal.basisVec i))
  have hqLo' : ∀ v : PParabolic.MixedGraph p hD, qLo v =
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p (gLo x))
        ((v.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    intro v
    simpa [gLo] using hqLo v
  have hqLoNeg : ∀ v : PParabolic.MixedGraph p hD, (-qLo) v =
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p (-gLo x))
        ((v.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    intro v
    calc
      (-qLo) v = -(qLo v) := by simp
      _ = -∫ x, inner ℝ (PParabolic.Equation.pFlux p (gLo x))
          ((v.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
        rw [hqLo' v]
      _ = ∫ x, inner ℝ (PParabolic.Equation.pFlux p (-gLo x))
          ((v.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
        rw [← integral_neg]
        apply integral_congr_ae
        filter_upwards with x
        rw [PParabolic.Equation.Internal.Evolution.pFlux_neg, inner_neg_left]
  have hgraphSub0 : PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySubsolution p hD a T (fun _ => 0)
      (fun t => -eLo t) (fun _ x => -gLo x) :=
    rn136b_graph_subsolution_of_flux_pairing p hD (fun t => -eLo t) (-qLo)
      (fun x => -gLo x) (MemLp.neg heLo) hqLoNeg hsubLo
  let ellLoNeg : PParabolic.FunctionSpaces.Evolution.Time a T → PParabolic.Sobolev p hD := fun t => -ellLlo t
  have hMemLoNeg : MemLp ellLoNeg p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a T) := MemLp.neg hMemLlo
  have hgradLoNeg : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a T,
      (fun x => -gLo x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD
          (0 : PParabolic.MixedGraph p hD)+ellLoNeg t).val.snd x := by
    intro t
    have hzero : PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD
        (0 : PParabolic.MixedGraph p hD) = 0 := map_zero _
    have hsum : PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD
        (0 : PParabolic.MixedGraph p hD)+ellLoNeg t = ellLoNeg t := by
      rw [hzero, zero_add]
    have hneg : ((ellLoNeg t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => -((ellLlo t).val.snd x) := by
      have hcomponent : (ellLoNeg t).val.snd = -((ellLlo t).val.snd) := by
        change WithLp.snd (-(ellLlo t).val) = _
        rw [WithLp.neg_snd]
      rw [hcomponent]
      have h := Lp.coeFn_neg ((ellLlo t).val.snd)
      filter_upwards [h] with x hx
      exact hx
    filter_upwards [hLlograd t, hneg] with x hx hnegx
    rw [hsum]
    change -gLo x = ((-ellLlo t).val.snd) x
    calc
      -gLo x = -((ellLlo t).val.snd x) := by rw [hx]
      _ = ((ellLoNeg t).val.snd) x := hnegx.symm
  have hgraphSub : PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySubsolution p hD a T (fun _ => 0)
      (fun t => -eLo t)
      (fun t x => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD
        (0 : PParabolic.MixedGraph p hD)+ellLoNeg t).val.snd x) :=
    rn136b_graph_subsolution_gradient_congr p hD (fun _ => 0) (fun t => -eLo t)
      (fun _ x => -gLo x)
      (fun t x => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD
        (0 : PParabolic.MixedGraph p hD)+ellLoNeg t).val.snd x) hgradLoNeg hgraphSub0
  let UloNeg : PParabolic.FunctionSpaces.Evolution.HPath D a T := -Ulo
  have hUloNeg : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a T,
      (UloNeg t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => Blo (x,t.val) := by
    intro t
    have hneg : (UloNeg t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => -(Ulo t : PParabolic.Space n → ℝ) x := by
      have h := Lp.coeFn_neg (Ulo t)
      filter_upwards [h] with x hx
      exact hx
    filter_upwards [hUlo t, hneg] with x hx hnegx
    have hx' := hx
    dsimp [PParabolic.Equation.Internal.Comparison.lateralTimeBarrier] at hx'
    calc
      (UloNeg t : PParabolic.Space n → ℝ) x = -((Ulo t : PParabolic.Space n → ℝ) x) := hnegx
      _ = -((-f0+ε+A*cap x+L*|t.val-t₀|)) := by rw [hx']
      _ = Blo (x,t.val) := by
        dsimp [PParabolic.Equation.Internal.Comparison.lateralTimeBarrier, Blo]
        ring
  have hLloNeg : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a T,
      ((ellLoNeg t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => Blo (x,t.val) := by
    intro t
    have hneg : ((ellLoNeg t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => -((ellLlo t).val.fst x) := by
      have hcomponent : (ellLoNeg t).val.fst = -((ellLlo t).val.fst) := by
        change WithLp.fst (-(ellLlo t).val) = _
        rw [WithLp.neg_fst]
      rw [hcomponent]
      have h := Lp.coeFn_neg ((ellLlo t).val.fst)
      filter_upwards [h] with x hx
      exact hx
    filter_upwards [hLloval t, hneg] with x hx hnegx
    have hx' := hx
    dsimp [PParabolic.Equation.Internal.Comparison.lateralTimeBarrier] at hx'
    calc
      ((ellLoNeg t).val.fst : PParabolic.Space n → ℝ) x = -((ellLlo t).val.fst x) := hnegx
      _ = -((-f0+ε+A*cap x+L*|t.val-t₀|)) := by rw [hx']
      _ = Blo (x,t.val) := by
        dsimp [PParabolic.Equation.Internal.Comparison.lateralTimeBarrier, Blo]
        ring
  have hderLoNeg : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a T, (-eLo t) v*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a T, inner ℝ (UloNeg (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)*deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T) := by
    intro v φ hφ hcφ hsφ
    have hh := hderLo v φ hφ hcφ hsφ
    have hleft : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a T, (-eLo t) v*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a T, eLo t v*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T) := by
      calc
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a T, (-eLo t) v*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T) =
            ∫ t : PParabolic.FunctionSpaces.Evolution.Time a T, -(eLo t v*φ t.val) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T := by
          apply integral_congr_ae
          filter_upwards with t
          simp
        _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a T, eLo t v*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T) := by
          exact integral_neg (fun t : PParabolic.FunctionSpaces.Evolution.Time a T => eLo t v*φ t.val)
    have hright : -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a T,
        inner ℝ (UloNeg (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)*deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time a T,
          inner ℝ (Ulo (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)*deriv φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T := by
      change -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a T,
        inner ℝ (-(Ulo (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)*deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T) = _
      simp only [inner_neg_left, neg_mul, integral_neg, neg_neg]
    calc
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a T, (-eLo t) v*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a T, eLo t v*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T) := hleft
      _ = -(-(∫ t : PParabolic.FunctionSpaces.Evolution.Time a T,
          inner ℝ (Ulo (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)*deriv φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T)) := by
        exact congrArg (fun r : ℝ => -r) hh
      _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a T,
          inner ℝ (UloNeg (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)*deriv φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T) := by
        simpa only [neg_neg] using hright.symm
  have hWzero : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T,
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (0 : PParabolic.MixedGraph p hD) = (0 : PParabolic.FunctionSpaces.Evolution.HPath D a T).interior t :=
    Eventually.of_forall (fun t => by
      simp only [map_zero,PParabolic.FunctionSpaces.Evolution.HPath.interior,ContinuousMap.zero_apply])
  have hWdzero : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a T, (0 : PParabolic.FunctionSpaces.Evolution.Time a T → StrongDual ℝ (PParabolic.MixedGraph p hD)) t v*
        φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a T, inner ℝ ((0 : PParabolic.FunctionSpaces.Evolution.HPath D a T) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)*deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T) := by
    intro v φ hφ hcφ hsφ
    simp
  have hFbLo : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a T, ∀ x ∈ frontier D,
      Blo (x,t.val) ≤ Fj.toFun (x,t.val) := by
    intro t x hx
    have hmem : (x,t.val) ∈ P := by
      rw [hP]
      simp only [mem_union,mem_prod]
      exact Or.inr ⟨hx,⟨t.property.1, by simpa [hT] using t.property.2⟩⟩
    exact (hordersTop j hj (x,t.val) hmem).1
  have hinitLo : ∀ᵐ x : PParabolic.Space n ∂PParabolic.FunctionSpaces.spatialMeasure D,
      ((0 : PParabolic.FunctionSpaces.Evolution.HPath D a T)+UloNeg) (PParabolic.FunctionSpaces.Evolution.initialTime hAT) x ≤ (Sj.path+Lf) (PParabolic.FunctionSpaces.Evolution.initialTime hAT) x := by
    have hadd₁ := rn136b_hpath_add_ae (0 : PParabolic.FunctionSpaces.Evolution.HPath D a T) UloNeg (PParabolic.FunctionSpaces.Evolution.initialTime hAT)
    have hadd₂ := rn136b_hpath_add_ae Sj.path Lf (PParabolic.FunctionSpaces.Evolution.initialTime hAT)
    have hzero₁ := rn136b_valueLp_zero_ae (0 : PParabolic.FunctionSpaces.ValueLp D) rfl
    have hzero₂ := rn136b_valueLp_zero_ae (Sj.path (PParabolic.FunctionSpaces.Evolution.initialTime hAT)) Sj.initialZero
    filter_upwards [ae_restrict_mem hD.measurableSet,
      hUloNeg (PParabolic.FunctionSpaces.Evolution.initialTime hAT), hLf (PParabolic.FunctionSpaces.Evolution.initialTime hAT), hadd₁, hadd₂,
      hzero₁, hzero₂] with x hxD hxU hxF hadd₁ hadd₂ hzero₁ hzero₂
    have hxcl : x ∈ closure D := subset_closure hxD
    have hbd := (hordersTop j hj (x,a) (by
      rw [hP]
      simp only [mem_union,mem_prod]
      exact Or.inl ⟨hxcl,by simp⟩)).1
    have hxU' : (UloNeg (PParabolic.FunctionSpaces.Evolution.initialTime hAT) : PParabolic.Space n → ℝ) x = Blo (x,a) := by
      simpa [PParabolic.FunctionSpaces.Evolution.initialTime] using hxU
    have hxF' : (Lf (PParabolic.FunctionSpaces.Evolution.initialTime hAT) : PParabolic.Space n → ℝ) x = Fj.toFun (x,a) := by
      simpa [PParabolic.FunctionSpaces.Evolution.initialTime] using hxF
    have hleft : (((0 : PParabolic.FunctionSpaces.Evolution.HPath D a T)+UloNeg) (PParabolic.FunctionSpaces.Evolution.initialTime hAT) : PParabolic.FunctionSpaces.ValueLp D) x =
        Blo (x,a) := by
      calc
        (((0 : PParabolic.FunctionSpaces.Evolution.HPath D a T)+UloNeg) (PParabolic.FunctionSpaces.Evolution.initialTime hAT) : PParabolic.FunctionSpaces.ValueLp D) x =
            (0 : PParabolic.FunctionSpaces.ValueLp D) x + (UloNeg (PParabolic.FunctionSpaces.Evolution.initialTime hAT) : PParabolic.FunctionSpaces.ValueLp D) x := hadd₁
        _ = Blo (x,a) := by
          rw [hzero₁, hxU']
          dsimp [PParabolic.Equation.Internal.Comparison.lateralTimeBarrier,Blo]
          ring
    have hright : ((Sj.path+Lf) (PParabolic.FunctionSpaces.Evolution.initialTime hAT) : PParabolic.FunctionSpaces.ValueLp D) x =
        Fj.toFun (x,a) := by
      calc
        ((Sj.path+Lf) (PParabolic.FunctionSpaces.Evolution.initialTime hAT) : PParabolic.FunctionSpaces.ValueLp D) x =
            (Sj.path (PParabolic.FunctionSpaces.Evolution.initialTime hAT) : PParabolic.FunctionSpaces.ValueLp D) x +
              (Lf (PParabolic.FunctionSpaces.Evolution.initialTime hAT) : PParabolic.FunctionSpaces.ValueLp D) x := hadd₂
        _ = Fj.toFun (x,a) := by rw [hzero₂, hxF']; simp
    rw [hleft, hright]
    simpa [Blo,PParabolic.Equation.Internal.Comparison.lateralTimeBarrier] using hbd
  have hcompareLo := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_barrier_lift_comparison p hD hn hDb hAT
    (fun _ => 0) Sj.correction (memLp_const 0) Sj.correctionMemLp
    ellLoNeg ellF hMemLoNeg hellF Blo Fj.toFun
    (by
      intro z hz
      exact hBlocont z hz)
    (hFcont j) (by
      filter_upwards with t
      exact hLloNeg t)
    hFv (0 : PParabolic.FunctionSpaces.Evolution.HPath D a T) Sj.path UloNeg Lf hWzero hWv hUloNeg hLf
    (fun _ => 0) (fun t => -eLo t) Sj.derivative eF
    (memLp_const 0) (MemLp.neg heLo) Sj.derivativeMemLp heF
    hWdzero hderLoNeg hWd hLfId hFbLo hgraphSub hgraphSolution hinitLo
  have hcompareLow := hcompareLo.2
  filter_upwards [hcompareLow] with t hcomp
  have hadd₁ := rn136b_hpath_add_ae (0 : PParabolic.FunctionSpaces.Evolution.HPath D a T) UloNeg (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hadd₂ := rn136b_hpath_add_ae Sj.path Lf (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hzero := rn136b_valueLp_zero_ae (0 : PParabolic.FunctionSpaces.ValueLp D) rfl
  filter_upwards [hcomp, hUloNeg (PParabolic.FunctionSpaces.Evolution.Time.toClosed t), hLf (PParabolic.FunctionSpaces.Evolution.Time.toClosed t),
    hadd₁, hadd₂, hzero] with x hcomp hU hF hadd₁ hadd₂ hzero
  have hxU : (UloNeg (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) : PParabolic.Space n → ℝ) x = Blo (x,t.val) := hU
  rw [hadd₁, hadd₂] at hcomp
  simp only [ContinuousMap.zero_apply, Pi.add_apply] at hcomp
  rw [hzero] at hcomp
  rw [hxU, hF] at hcomp
  simpa only [zero_add, PParabolic.FunctionSpaces.Evolution.HPath.interior, PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val] using hcomp

private theorem rn136b_lateral_comparison
    {a b δ : ℝ} (f0 : ℝ)
    (hab : a < b) (hδ : 0 < δ)
    (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting (PParabolic.Analysis.Comparison.spatialBox lo hi) a
      (a + ((b-a)+δ)))
    (S : ∀ j, PParabolic.BoxUnionEnergySolution p
      (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi)
      ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure)
      (by linarith : 0 < (b-a)+δ) (F j))
    (x₀ : PParabolic.Space n) (t₀ ε : ℝ) (J : ℕ)
    (P : Set (PParabolic.Space n × ℝ))
    (hP : P =
      ((closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ ({a} : Set ℝ)) ∪
        (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (b+δ))))
    (cap : PParabolic.Space n → ℝ)
    (hcapSmooth : ContDiff ℝ (⊤ : ℕ∞) cap)
    (L A : ℝ)
    (hDb : Bornology.IsBounded (PParabolic.Analysis.Comparison.spatialBox lo hi))
    (hH : 0 < (b-a)+δ)
    (hAT : a < a+((b-a)+δ)) (hn : 1 ≤ n)
    (hweak' : PParabolic.IsWeakSupersolution p
      (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a (a+((b-a)+δ)))
      (fun z => A*cap z.1+L*|z.2-t₀|))
    (hordersTop : ∀ j, J ≤ j → ∀ z ∈ P,
      f0-ε-(A*cap z.1+L*|z.2-t₀|) ≤ (F j).toFun z ∧
      (F j).toFun z ≤ f0+ε+(A*cap z.1+L*|z.2-t₀|)) :
    ∀ j, J ≤ j →
      ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a (a+((b-a)+δ))
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+((b-a)+δ)),
        ∀ᵐ x : PParabolic.Space n ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Analysis.Comparison.spatialBox lo hi),
          f0-ε-(A*cap x+L*|t.val-t₀|) ≤
            (S j).path.interior t x+(F j).toFun (x,t.val) ∧
          (S j).path.interior t x+(F j).toFun (x,t.val) ≤
            f0+ε+(A*cap x+L*|t.val-t₀|) := by
  intro j hj
  have hlow := rn136b_lateral_comparison_lower (p:=p) (lo:=lo) (hi:=hi)
    f0 hab hδ F S x₀ t₀ ε J P hP cap hcapSmooth L A hDb hH hAT hn hweak' hordersTop j hj
  have hupp := rn136b_lateral_comparison_upper (p:=p) (lo:=lo) (hi:=hi)
    f0 hab hδ F S x₀ t₀ ε J P hP cap hcapSmooth L A hDb hH hAT hn hweak' hordersTop j hj
  filter_upwards [hlow,hupp] with t hlow hupp
  filter_upwards [hlow,hupp] with x hlow hupp
  exact ⟨hlow,hupp⟩



private theorem rn136b_lateral_seed
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (f : PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting (PParabolic.Analysis.Comparison.spatialBox lo hi) a
      (a + ((b-a)+δ)))
    (S : ∀ j, PParabolic.BoxUnionEnergySolution p
      (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi)
      ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure)
      (by linarith : 0 < (b-a)+δ) (F j))
    (hLiftBound :
      ∃ M : ℝ, 0 < M ∧
        (∀ j, ∀ z ∈
          ((closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ ({a} : Set ℝ)) ∪
            (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (b+δ))),
          |(F j).toFun z| ≤ M) ∧
        (∀ j, ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a (a+((b-a)+δ))
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+((b-a)+δ)),
          ∀ᵐ x : PParabolic.Space n ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Analysis.Comparison.spatialBox lo hi),
            |(S j).path.interior t x+(F j).toFun (x,t.val)| ≤ M) ∧
        (∀ ζ ∈
          ((closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ ({a} : Set ℝ)) ∪
            (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (b+δ))),
          ∀ η : ℝ, 0 < η →
            ∃ J : ℕ, ∃ ρ : ℝ, 0 < ρ ∧
              ∀ j, J ≤ j → ∀ y ∈
                ((closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ ({a} : Set ℝ)) ∪
                  (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (b+δ))),
                PParabolic.spatialLength (y.1-ζ.1)^2 + (y.2-ζ.2)^2 < ρ^2 →
                  |(F j).toFun y-f ζ| < η))
    (x₀ : PParabolic.Space n) (t₀ : ℝ)
    (hx₀ : x₀ ∈ frontier (PParabolic.Analysis.Comparison.spatialBox lo hi))
    (hta : a < t₀) (ht₀ : t₀ ≤ b+δ)
    (ε : ℝ) (hε : 0 < ε) :
    let D : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox lo hi
    let P : Set (PParabolic.Space n × ℝ) :=
      (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (b+δ))
    ∃ M : ℝ, ∃ J : ℕ, ∃ r : ℝ,
      0 < M ∧
      (∀ j, ∀ z ∈ P, |(F j).toFun z| ≤ M) ∧
      (∀ j, ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a (a+((b-a)+δ))
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+((b-a)+δ)),
        ∀ᵐ x : PParabolic.Space n ∂PParabolic.FunctionSpaces.spatialMeasure D,
          |(S j).path.interior t x+(F j).toFun (x,t.val)| ≤ M) ∧
      0 < r ∧
      r ≤ (t₀-a)/2 ∧
      (∀ j, J ≤ j → ∀ y ∈ P,
        PParabolic.spatialLength (y.1-x₀)^2 + (y.2-t₀)^2 < r^2 →
          |(F j).toFun y-f (x₀,t₀)| < ε) := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox lo hi
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (b+δ))
  have hD : IsOpen D := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hDc : IsCompact (closure D) :=
    PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi
  have hfrontc : IsCompact (frontier D) :=
    hDc.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hPc : IsCompact P := by
    dsimp [P]
    exact (hDc.prod isCompact_singleton).union (hfrontc.prod isCompact_Icc)
  have hPspace : ∀ z ∈ P, z.1 ∈ closure D := by
    intro z hz
    simp only [P, mem_union, mem_prod] at hz
    rcases hz with hz | hz
    · exact hz.1
    · exact frontier_subset_closure hz.1
  have hζP : (x₀,t₀) ∈ P := by
    simp only [P, mem_union, mem_prod]
    exact Or.inr ⟨hx₀, ⟨le_of_lt hta, ht₀⟩⟩
  rcases hLiftBound with ⟨M,hM,hFbound,hSbound,hconv⟩
  rcases hconv (x₀,t₀) hζP ε hε with ⟨J,ρ,hρ,hnearρ⟩
  let r : ℝ := min ρ ((t₀-a)/2)
  have hr : 0 < r := by
    dsimp [r]
    exact lt_min hρ (half_pos (sub_pos.mpr hta))
  have hrr : r^2 ≤ ρ^2 := by
    have hrρ : r ≤ ρ := min_le_left _ _
    nlinarith [sq_nonneg (ρ-r)]
  have hnear : ∀ j, J ≤ j → ∀ y ∈ P,
      PParabolic.spatialLength (y.1-x₀)^2+(y.2-t₀)^2 < r^2 →
        |(F j).toFun y-f (x₀,t₀)| < ε := by
    intro j hj y hy hd
    apply hnearρ j hj y hy
    exact lt_of_lt_of_le hd hrr
  exact ⟨M,J,r,hM,hFbound,hSbound,hr,min_le_right _ _,hnear⟩

private theorem rn136b_lateral_cap_weak
    {a d t₀ : ℝ} (cap : PParabolic.Space n → ℝ) (c L A : ℝ)
    (hcapparams : ∀ t0 L' : ℝ, 0 ≤ L' → ∀ A' : ℝ, 0 ≤ A' →
      L' ≤ A'^(p.val-1)*c →
        (∀ x : PParabolic.Space n,
          PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ (fun y => A'*cap y) x (PParabolic.FunctionSpaces.Internal.basisVec j)) =
            A' • PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ cap x (PParabolic.FunctionSpaces.Internal.basisVec j))) ∧
        (∀ x : PParabolic.Space n,
          PParabolic.Equation.pFlux p (A' • PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ cap x (PParabolic.FunctionSpaces.Internal.basisVec j))) =
            A'^(p.val-1) • PParabolic.Equation.pFlux p
              (PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ cap x (PParabolic.FunctionSpaces.Internal.basisVec j)))) ∧
        (∀ ξ : PParabolic.HilbertVec n, PParabolic.Equation.pFlux p (-ξ) = -PParabolic.Equation.pFlux p ξ) ∧
        (0 ≤ -L' + A'^(p.val-1)*c) ∧
        (∀ a' d' : ℝ, a' < d' →
          AbsolutelyContinuousOnInterval (fun t : ℝ => L'*|t-t0|) a' d' ∧
          (∀ᵐ t ∂volume,
            -L' ≤ deriv (fun r : ℝ => L'*|r-t0|) t ∧
            deriv (fun r : ℝ => L'*|r-t0|) t ≤ L') ∧
          (∀ᵐ t ∂volume,
            0 ≤ deriv (fun r : ℝ => L'*|r-t0|) t + A'^(p.val-1)*c) ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule
              (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a' d'),
              (∀ y, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y) →
              (∫ z, -(A'*cap z.1 + L'*|z.2-t0|) *
                PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
                  (φ : PParabolic.Space n × ℝ → ℝ) z
                ∂(volume.restrict (PParabolic.Analysis.Comparison.spatialBox lo hi)).prod volume) =
                L' * ∫ z, (if z.2 < t0 then (-1 : ℝ) else 1) *
                  (φ : PParabolic.Space n × ℝ → ℝ) z
                  ∂(volume.restrict (PParabolic.Analysis.Comparison.spatialBox lo hi)).prod volume ∧
              -(∫ z, (φ : PParabolic.Space n × ℝ → ℝ) z
                  ∂(volume.restrict (PParabolic.Analysis.Comparison.spatialBox lo hi)).prod volume) ≤
                ∫ z, (if z.2 < t0 then (-1 : ℝ) else 1) *
                  (φ : PParabolic.Space n × ℝ → ℝ) z
                  ∂(volume.restrict (PParabolic.Analysis.Comparison.spatialBox lo hi)).prod volume) ∧
          PParabolic.IsWeakSupersolution p
            (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a' d')
            (fun z => A'*cap z.1 + L'*|z.2-t0|) ∧
          PParabolic.IsWeakSubsolution p
            (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a' d')
            (fun z => -(A'*cap z.1 + L'*|z.2-t0|)) ∧
          (∀ V : Set (PParabolic.Space n), IsOpen V → Bornology.IsBounded V →
            V ⊆ PParabolic.Analysis.Comparison.spatialBox lo hi →
            PParabolic.IsWeakSupersolution p (V ×ˢ Ioo a' d')
              (fun z => A'*cap z.1 + L'*|z.2-t0|) ∧
            PParabolic.IsWeakSubsolution p (V ×ˢ Ioo a' d')
              (fun z => -(A'*cap z.1 + L'*|z.2-t0|)))))
    (hL0 : 0 ≤ L) (hA0 : 0 ≤ A)
    (hcapcondition : L ≤ A^(p.val-1)*c)
    (hAT : a < d) :
    PParabolic.IsWeakSupersolution p
      (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a d)
      (fun z => A*cap z.1+L*|z.2-t₀|) := by
  rcases hcapparams t₀ L hL0 A hA0 hcapcondition with
    ⟨_,_,_,_,htime⟩
  have htime' := htime a d hAT
  exact htime'.2.2.2.2.1

private theorem rn136b_lateral_choose_parameters
    {a b δ : ℝ} (f : PParabolic.Space n × ℝ → ℝ)
    (x₀ : PParabolic.Space n) (t₀ : ℝ) (M c m : ℝ)
    (hM : 0 < M) (hc : 0 < c) (hm : 0 < m)
    (cap : PParabolic.Space n → ℝ)
    (hweakFn : ∀ L A : ℝ, 0 ≤ L → 0 ≤ A →
      L ≤ A^(p.val-1)*c →
      PParabolic.IsWeakSupersolution p
        (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a (a+((b-a)+δ)))
        (fun z => A*cap z.1+L*|z.2-t₀|)) :
    ∃ L A : ℝ,
      2*M+|f (x₀,t₀)|+1 ≤ L*m ∧
      (2*M+|f (x₀,t₀)|+1)/m ≤ L ∧
      max L ((L/c)^(1/(p.val-1))) ≤ A ∧
      0 ≤ A ∧
      L ≤ A^(p.val-1)*c ∧
      PParabolic.IsWeakSupersolution p
        (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a (a+((b-a)+δ)))
        (fun z => A*cap z.1+L*|z.2-t₀|) := by
  have hLpos : 0 < (2*M+|f (x₀,t₀)|+1)/m := by positivity
  let L : ℝ := (2*M+|f (x₀,t₀)|+1)/m
  let A : ℝ := max L ((L/c)^(1/(p.val-1)))
  have hL : 0 < L := by simpa [L] using hLpos
  have hL0 : 0 ≤ L := hL.le
  have hA0 : 0 ≤ A := le_trans hL0 (le_max_left L ((L/c)^(1/(p.val-1))))
  have hq : 0 < p.val-1 := sub_pos.mpr p.one_lt
  have hbase : 0 < L/c := div_pos hL hc
  have hroot : (L/c)^(1/(p.val-1)) ≤ A := le_max_right _ _
  have hpow : L/c ≤ A^(p.val-1) := by
    have hle := Real.rpow_le_rpow
      (Real.rpow_nonneg hbase.le _) hroot hq.le
    rw [← Real.rpow_mul hbase.le,
      one_div_mul_cancel hq.ne', Real.rpow_one] at hle
    exact hle
  have hcapcondition : L ≤ A^(p.val-1)*c := by
    calc
      L = (L/c)*c := by field_simp [hc.ne']
      _ ≤ A^(p.val-1)*c := mul_le_mul_of_nonneg_right hpow hc.le
  have hthreshold : 2*M+|f (x₀,t₀)|+1 ≤ L*m := by
    dsimp [L]
    rw [div_mul_cancel₀ _ hm.ne']
  have hratio : (2*M+|f (x₀,t₀)|+1)/m ≤ L := le_of_eq rfl
  have hweak := hweakFn L A hL0 hA0 hcapcondition
  exact ⟨L,A,hthreshold,hratio,le_rfl,hA0,hcapcondition,hweak⟩

private theorem rn136b_lateral_cap_stage
    (hbox : ∀ i : Fin n, lo i < hi i)
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (f : PParabolic.Space n × ℝ → ℝ) (x₀ : PParabolic.Space n) (t₀ : ℝ)
    (hx₀ : x₀ ∈ frontier (PParabolic.Analysis.Comparison.spatialBox lo hi))
    (M : ℝ) (hM : 0 < M)
    (hPc : IsCompact
      ((closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ ({a} : Set ℝ)) ∪
        (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (b+δ))))
    (hPspace : ∀ z ∈
      ((closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ ({a} : Set ℝ)) ∪
        (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (b+δ))),
      z.1 ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi))
    (r : ℝ) (hr : 0 < r)
    (hQ : (((closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ ({a} : Set ℝ)) ∪
      (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (b+δ))) \
        {z | PParabolic.spatialLength (z.1-x₀)^2+(z.2-t₀)^2 < r^2}).Nonempty) :
    let D : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox lo hi
    let H : ℝ := (b-a)+δ
    let T : ℝ := a+H
    let P : Set (PParabolic.Space n × ℝ) :=
      (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (b+δ))
    ∃ cap : PParabolic.Space n → ℝ, ∃ c m : ℝ, ∃ zmin : PParabolic.Space n × ℝ, ∃ L A : ℝ,
      ContDiff ℝ (⊤ : ℕ∞) cap ∧ cap x₀ = 0 ∧
      (∀ x ∈ closure D, x ≠ x₀ → 0 < cap x) ∧
      (∀ x ∈ closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall x₀ 1, 1 ≤ cap x) ∧
      (∀ z ∈ P, cap z.1+|z.2-t₀| = 0 → z = (x₀,t₀)) ∧
      (∀ x ∈ D,
        (∑ k : Fin n, fderiv ℝ (fun y : PParabolic.Space n =>
          PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ cap y (PParabolic.FunctionSpaces.Internal.basisVec j))) k)
          x (PParabolic.FunctionSpaces.Internal.basisVec k)) ≤ -c) ∧
      0 < c ∧ 0 < m ∧
      IsCompact (P \ {z | PParabolic.spatialLength (z.1-x₀)^2+(z.2-t₀)^2 < r^2}) ∧
      zmin ∈ P ∧
      ¬(PParabolic.spatialLength (zmin.1-x₀)^2+(zmin.2-t₀)^2 < r^2) ∧
      m = cap zmin.1+|zmin.2-t₀| ∧
      (∀ z ∈ P,
        ¬(PParabolic.spatialLength (z.1-x₀)^2+(z.2-t₀)^2 < r^2) →
          m ≤ cap z.1+|z.2-t₀|) ∧
      2*M+|f (x₀,t₀)|+1 ≤ L*m ∧
      (2*M+|f (x₀,t₀)|+1)/m ≤ L ∧
      max L ((L/c)^(1/(p.val-1))) ≤ A ∧ 0 ≤ A ∧
      L ≤ A^(p.val-1)*c ∧
      PParabolic.IsWeakSupersolution p
        (D ×ˢ Ioo a T) (fun z => A*cap z.1+L*|z.2-t₀|) := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox lo hi
  let H : ℝ := (b-a)+δ
  let T : ℝ := a+H
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (b+δ))
  have hAT : a < T := by dsimp [T,H]; linarith
  have hn : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst n
    simp [PParabolic.Analysis.Comparison.spatialBox] at hx₀
  obtain ⟨cap,c,i,s,ecap,μ,hprofile,hs,hεcap,hμ,houter,hc,
    hcapSmooth,hcapzero,hcappos,hcapfar,hcapdiv,hgradne,hcapparams⟩ :=
      PParabolic.Dirichlet.Internal.Comparison.DD32_full_range_lateral_barrier p lo hi x₀ hbox hx₀ 1 (by norm_num)
  have hzeroUnique : ∀ z ∈ P, cap z.1+|z.2-t₀| = 0 → z = (x₀,t₀) := by
    intro z hz hsum
    have hbnonneg : 0 ≤ cap z.1 := by
      by_cases heq : z.1=x₀
      · simp [heq,hcapzero]
      · exact le_of_lt (hcappos z.1 (hPspace z hz) heq)
    have habsnonneg : 0 ≤ |z.2-t₀| := abs_nonneg _
    have hbval : cap z.1 = 0 := by nlinarith
    have habsval : |z.2-t₀| = 0 := by nlinarith
    have hxval : z.1=x₀ := by
      by_contra hne
      exact (ne_of_gt (hcappos z.1 (hPspace z hz) hne)) hbval
    have htval : z.2=t₀ := by
      have := abs_eq_zero.mp habsval
      linarith
    exact Prod.ext hxval htval
  obtain ⟨hQcompact,m,zmin,hm,hzmin,hmval,hmin⟩ :=
    rn136b_positive_cap_minimum P hPc hPspace hQ hr cap hcapSmooth
      hcapzero hcappos
  have hweakFn : ∀ L A : ℝ, 0 ≤ L → 0 ≤ A →
      L ≤ A^(p.val-1)*c →
      PParabolic.IsWeakSupersolution p
        (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a (a+((b-a)+δ)))
        (fun z => A*cap z.1+L*|z.2-t₀|) := by
    intro L A hL hA hcapcondition
    simpa [D,T,H] using
      (@rn136b_lateral_cap_weak n p lo hi a T t₀ cap c L A hcapparams
        hL hA hcapcondition hAT)
  rcases @rn136b_lateral_choose_parameters n p lo hi a b δ f x₀ t₀ M c m
      hM hc hm cap hweakFn with
    ⟨L,A,hthreshold,hratio,hmaxA,hA0,hcapcondition,hweak'⟩
  exact ⟨cap,c,m,zmin,L,A,hcapSmooth,hcapzero,hcappos,hcapfar,hzeroUnique,
    hcapdiv,hc,hm,hQcompact,hzmin.1,hzmin.2,hmval,
    (fun z hz hout => hmin z ⟨hz,hout⟩),hthreshold,hratio,hmaxA,hA0,
    hcapcondition,hweak'⟩

private theorem rn136b_lateral_boundary_orders
    {a b δ : ℝ}
    (f : PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting (PParabolic.Analysis.Comparison.spatialBox lo hi) a
      (a+((b-a)+δ)))
    (x₀ : PParabolic.Space n) (t₀ ε : ℝ) (hε : 0 < ε)
    (M : ℝ) (J : ℕ) (r : ℝ)
    (hFbound : ∀ j, ∀ z ∈
      ((closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ ({a} : Set ℝ)) ∪
        (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (b+δ))),
      |(F j).toFun z| ≤ M)
    (hnear : ∀ j, J ≤ j → ∀ y ∈
      ((closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ ({a} : Set ℝ)) ∪
        (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (b+δ))),
      PParabolic.spatialLength (y.1-x₀)^2+(y.2-t₀)^2 < r^2 →
        |(F j).toFun y-f (x₀,t₀)| < ε)
    (cap : PParabolic.Space n → ℝ) (m L A : ℝ) (hAL : L ≤ A)
    (hcapzero : cap x₀ = 0)
    (hcappos : ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi),
      x ≠ x₀ → 0 < cap x)
    (hmin : ∀ z ∈
      ((closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ ({a} : Set ℝ)) ∪
        (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (b+δ))),
      ¬(PParabolic.spatialLength (z.1-x₀)^2+(z.2-t₀)^2 < r^2) →
        m ≤ cap z.1+|z.2-t₀|)
    (hPspace : ∀ z ∈
      ((closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ ({a} : Set ℝ)) ∪
        (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (b+δ))),
      z.1 ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi))
    (hthreshold : 2*M+|f (x₀,t₀)|+1 ≤ L*m)
    (hL0 : 0 ≤ L) :
    ∀ j, J ≤ j → ∀ z ∈
      ((closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ ({a} : Set ℝ)) ∪
        (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (b+δ))),
      f (x₀,t₀)-ε-(A*cap z.1+L*|z.2-t₀|) ≤ (F j).toFun z ∧
      (F j).toFun z ≤ f (x₀,t₀)+ε+(A*cap z.1+L*|z.2-t₀|) := by
  let D : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox lo hi
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (b+δ))
  have horder := @rn136b_boundary_order n D P J r M m L A ε (x₀,t₀)
    (fun j z => (F j).toFun z) f cap hFbound hnear hmin hPspace
    hcapzero hcappos hthreshold hL0 hAL hε.le
  intro j hj z hz
  have hh := horder j hj z hz
  constructor
  · simpa only [sub_eq_add_neg, add_assoc, add_left_comm, add_comm,
      neg_add_rev, neg_sub] using hh.1
  · exact hh.2

private theorem rn136b_lateral_boundary_estimates
    {a b δ : ℝ}
    (f : PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting (PParabolic.Analysis.Comparison.spatialBox lo hi) a
      (a+((b-a)+δ)))
    (x₀ : PParabolic.Space n) (t₀ ε : ℝ)
    (M : ℝ) (hM : 0 < M) (J : ℕ) (r : ℝ)
    (cap : PParabolic.Space n → ℝ) (c m L A : ℝ) (hm : 0 < m)
    (hmaxA : max L ((L/c)^(1/(p.val-1))) ≤ A)
    (hcapzero : cap x₀ = 0)
    (hcappos : ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi),
      x ≠ x₀ → 0 < cap x)
    (hmin : ∀ z ∈
      ((closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ ({a} : Set ℝ)) ∪
        (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (b+δ))),
      ¬(PParabolic.spatialLength (z.1-x₀)^2+(z.2-t₀)^2 < r^2) →
        m ≤ cap z.1+|z.2-t₀|)
    (hPspace : ∀ z ∈
      ((closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ ({a} : Set ℝ)) ∪
        (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (b+δ))),
      z.1 ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi))
    (horders : ∀ j, J ≤ j → ∀ z ∈
      ((closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ ({a} : Set ℝ)) ∪
        (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (b+δ))),
      f (x₀,t₀)-ε-(A*cap z.1+L*|z.2-t₀|) ≤ (F j).toFun z ∧
      (F j).toFun z ≤ f (x₀,t₀)+ε+(A*cap z.1+L*|z.2-t₀|))
    (hthreshold : 2*M+|f (x₀,t₀)|+1 ≤ L*m)
    (hratio : (2*M+|f (x₀,t₀)|+1)/m ≤ L)
    (hA0 : 0 ≤ A) :
    let D : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox lo hi
    let P : Set (PParabolic.Space n × ℝ) :=
      (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (b+δ))
    (∀ x ∈ closure D, 0 ≤ A*cap x+L*|a-t₀|) ∧
    (∀ z ∈ P,
      ¬(PParabolic.spatialLength (z.1-x₀)^2+(z.2-t₀)^2 < r^2) →
        2*M+|f (x₀,t₀)|+1 ≤ A*cap z.1+L*|z.2-t₀|) ∧
    (∀ j, J ≤ j → ∀ z ∈ P,
      f (x₀,t₀)-ε-(A*cap z.1+L*|z.2-t₀|) ≤ (F j).toFun z ∧
      (F j).toFun z ≤ f (x₀,t₀)+ε+(A*cap z.1+L*|z.2-t₀|)) ∧
    (∀ j, J ≤ j → ∀ᵐ x : PParabolic.Space n ∂PParabolic.FunctionSpaces.spatialMeasure D,
      f (x₀,t₀)-ε-(A*cap x+L*|a-t₀|) ≤ (F j).toFun (x,a) ∧
      (F j).toFun (x,a) ≤ f (x₀,t₀)+ε+(A*cap x+L*|a-t₀|)) := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox lo hi
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (b+δ))
  have hD : IsOpen D := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hL0 : 0 ≤ L := by
    have hnum : 0 < 2*M+|f (x₀,t₀)|+1 := by positivity
    exact le_trans (div_pos hnum hm).le hratio
  have hcapnonneg : ∀ x ∈ closure D, 0 ≤ cap x := by
    intro x hx
    by_cases heq : x=x₀
    · simpa [heq] using (le_of_eq hcapzero.symm)
    · exact le_of_lt (hcappos x hx heq)
  have hbottom : ∀ x ∈ closure D, 0 ≤ A*cap x+L*|a-t₀| := by
    intro x hx
    exact add_nonneg (mul_nonneg hA0 (hcapnonneg x hx))
      (mul_nonneg hL0 (abs_nonneg _))
  have hcomplement : ∀ z ∈ P,
      ¬(PParabolic.spatialLength (z.1-x₀)^2+(z.2-t₀)^2 < r^2) →
      2*M+|f (x₀,t₀)|+1 ≤ A*cap z.1+L*|z.2-t₀| := by
    intro z hz hzout
    have hgap := hmin z hz hzout
    have hbz := hcapnonneg z.1 (hPspace z hz)
    have hAL : L ≤ A := le_trans (le_max_left _ _) hmaxA
    have hcompare : L*(cap z.1+|z.2-t₀|) ≤ A*cap z.1+L*|z.2-t₀| := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hAL) hbz]
    calc
      2*M+|f (x₀,t₀)|+1 ≤ L*m := hthreshold
      _ ≤ L*(cap z.1+|z.2-t₀|) := mul_le_mul_of_nonneg_left hgap hL0
      _ ≤ A*cap z.1+L*|z.2-t₀| := hcompare
  have hinitial : ∀ j, J ≤ j → ∀ᵐ x : PParabolic.Space n ∂PParabolic.FunctionSpaces.spatialMeasure D,
      f (x₀,t₀)-ε-(A*cap x+L*|a-t₀|) ≤ (F j).toFun (x,a) ∧
      (F j).toFun (x,a) ≤ f (x₀,t₀)+ε+(A*cap x+L*|a-t₀|) := by
    intro j hj
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    have hxcl : x ∈ closure D := subset_closure hx
    have hh := horders j hj (x,a) (by
      simp only [mem_union,mem_prod]
      exact Or.inl ⟨hxcl,by simp⟩)
    simpa using hh
  exact ⟨hbottom,hcomplement,horders,hinitial⟩

private theorem rn136b_lateral_prepare
    (hbox : ∀ i : Fin n, lo i < hi i)
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (f : PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting (PParabolic.Analysis.Comparison.spatialBox lo hi) a
      (a + ((b-a)+δ)))
    (S : ∀ j, PParabolic.BoxUnionEnergySolution p
      (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi)
      ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure)
      (by linarith : 0 < (b-a)+δ) (F j))
    (hf : ContinuousOn f
      ((closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ ({a} : Set ℝ)) ∪
        (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (b+δ))))
    (x₀ : PParabolic.Space n) (t₀ : ℝ)
    (hx₀ : x₀ ∈ frontier (PParabolic.Analysis.Comparison.spatialBox lo hi))
    (hta : a < t₀) (ht₀ : t₀ ≤ b+δ)
    (ε : ℝ) (hε : 0 < ε)
    (hLiftBound :
      ∃ M : ℝ, 0 < M ∧
        (∀ j, ∀ z ∈
          ((closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ ({a} : Set ℝ)) ∪
            (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (b+δ))),
          |(F j).toFun z| ≤ M) ∧
        (∀ j, ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a (a+((b-a)+δ))
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+((b-a)+δ)),
          ∀ᵐ x : PParabolic.Space n ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Analysis.Comparison.spatialBox lo hi),
            |(S j).path.interior t x+(F j).toFun (x,t.val)| ≤ M) ∧
        (∀ ζ ∈
          ((closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ ({a} : Set ℝ)) ∪
            (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (b+δ))),
          ∀ η : ℝ, 0 < η →
            ∃ J : ℕ, ∃ ρ : ℝ, 0 < ρ ∧
              ∀ j, J ≤ j → ∀ y ∈
                ((closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ ({a} : Set ℝ)) ∪
                  (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (b+δ))),
                PParabolic.spatialLength (y.1-ζ.1)^2 + (y.2-ζ.2)^2 < ρ^2 →
                  |(F j).toFun y-f ζ| < η)) :
    ∃ M : ℝ, ∃ J : ℕ, ∃ r : ℝ,
    ∃ cap : PParabolic.Space n → ℝ, ∃ c m : ℝ, ∃ zmin : PParabolic.Space n × ℝ,
    ∃ L A : ℝ,
      let D : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox lo hi
      let H : ℝ := (b-a)+δ
      let T : ℝ := a+H
      let P : Set (PParabolic.Space n × ℝ) :=
        (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (b+δ))
      0 < M ∧
      (∀ j, ∀ z ∈ P,
        |(F j).toFun z| ≤ M) ∧
      (∀ j, ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T,
        ∀ᵐ x : PParabolic.Space n ∂PParabolic.FunctionSpaces.spatialMeasure D,
          |(S j).path.interior t x+(F j).toFun (x,t.val)| ≤ M) ∧
      0 < r ∧
      (∀ j, J ≤ j → ∀ y ∈ P,
        PParabolic.spatialLength (y.1-x₀)^2 + (y.2-t₀)^2 < r^2 →
          |(F j).toFun y-f (x₀,t₀)| < ε) ∧
      ContDiff ℝ (⊤ : ℕ∞) cap ∧ cap x₀ = 0 ∧
      (∀ x ∈ closure D, x ≠ x₀ → 0 < cap x) ∧
      (∀ x ∈ closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall x₀ 1,
        1 ≤ cap x) ∧
      (∀ z ∈ P, cap z.1+|z.2-t₀| = 0 → z = (x₀,t₀)) ∧
      (∀ x ∈ D,
        (∑ k : Fin n, fderiv ℝ (fun y : PParabolic.Space n =>
          PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ cap y (PParabolic.FunctionSpaces.Internal.basisVec j))) k)
          x (PParabolic.FunctionSpaces.Internal.basisVec k)) ≤ -c) ∧
      0 < c ∧ 0 < m ∧
      IsCompact (P \ {z | PParabolic.spatialLength (z.1-x₀)^2 + (z.2-t₀)^2 < r^2}) ∧
      zmin ∈
        P ∧
      ¬(PParabolic.spatialLength (zmin.1-x₀)^2 + (zmin.2-t₀)^2 < r^2) ∧
      m = cap zmin.1+|zmin.2-t₀| ∧
      (∀ z ∈ P,
        ¬(PParabolic.spatialLength (z.1-x₀)^2 + (z.2-t₀)^2 < r^2) →
          m ≤ cap z.1+|z.2-t₀|) ∧
      (2*M+|f (x₀,t₀)|+1)/m ≤ L ∧
      max L ((L/c)^(1/(p.val-1))) ≤ A ∧ 0 ≤ A ∧
      L ≤ A^(p.val-1)*c ∧
      PParabolic.IsWeakSupersolution p
        (D ×ˢ Ioo a T)
        (fun z => A*cap z.1+L*|z.2-t₀|) ∧
      (∀ x ∈ closure D,
        0 ≤ A*cap x+L*|a-t₀|) ∧
      (∀ z ∈ P,
        ¬(PParabolic.spatialLength (z.1-x₀)^2 + (z.2-t₀)^2 < r^2) →
          2*M+|f (x₀,t₀)|+1 ≤ A*cap z.1+L*|z.2-t₀|) ∧
      (∀ j, J ≤ j → ∀ z ∈ P,
        f (x₀,t₀)-ε-(A*cap z.1+L*|z.2-t₀|) ≤ (F j).toFun z ∧
        (F j).toFun z ≤ f (x₀,t₀)+ε+(A*cap z.1+L*|z.2-t₀|)) ∧
      (∀ j, J ≤ j → ∀ᵐ x : PParabolic.Space n ∂PParabolic.FunctionSpaces.spatialMeasure
        D,
        f (x₀,t₀)-ε-(A*cap x+L*|a-t₀|) ≤ (F j).toFun (x,a) ∧
        (F j).toFun (x,a) ≤ f (x₀,t₀)+ε+(A*cap x+L*|a-t₀|)) := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox lo hi
  let H : ℝ := (b-a)+δ
  let T : ℝ := a+H
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (b+δ))
  have hD : IsOpen D := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hDc : IsCompact (closure D) :=
    PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi
  have hDb : Bornology.IsBounded D := hDc.isBounded.subset subset_closure
  have hH : 0 < H := by dsimp [H]; linarith
  have hT : T = b+δ := by dsimp [T,H]; ring
  have hAT : a < T := by rw [hT]; linarith
  have hfrontc : IsCompact (frontier D) :=
    hDc.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hPc : IsCompact P := by
    dsimp [P]
    exact (hDc.prod isCompact_singleton).union (hfrontc.prod isCompact_Icc)
  have hPspace : ∀ z ∈ P, z.1 ∈ closure D := by
    intro z hz
    simp only [P, mem_union, mem_prod] at hz
    rcases hz with hz | hz
    · exact hz.1
    · exact frontier_subset_closure hz.1
  rcases @rn136b_lateral_seed n p lo hi a b δ hab hδ f F S hLiftBound
      x₀ t₀ hx₀ hta ht₀ ε hε with
    ⟨M,J,r,hM,hFbound,hSbound,hr,hrhalf,hnear⟩
  have hbotP : (x₀,a) ∈ P := by
    simp only [P, mem_union, mem_prod]
    exact Or.inl ⟨frontier_subset_closure hx₀, by simp⟩
  have hbotOut : ¬(PParabolic.spatialLength (x₀-x₀)^2+(a-t₀)^2 < r^2) := by
    have hrta : r < t₀-a := by
      linarith
    have hsq : r^2 < (t₀-a)^2 := by nlinarith [sq_nonneg (t₀-a-r)]
    have hr2 : r^2 ≤ (a-t₀)^2 := by nlinarith [hsq]
    simpa [PParabolic.Analysis.spatialLength_eq_norm] using (not_lt_of_ge hr2)
  have hQ : (P \ {z | PParabolic.spatialLength (z.1-x₀)^2+(z.2-t₀)^2 < r^2}).Nonempty :=
    ⟨(x₀,a),hbotP,hbotOut⟩
  have hn : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst n
    simp [PParabolic.Analysis.Comparison.spatialBox] at hx₀
  rcases @rn136b_lateral_cap_stage n p lo hi hbox a b δ hab hδ
      f x₀ t₀ hx₀ M hM hPc hPspace r hr hQ with
    ⟨cap,c,m,zmin,L,A,hcapSmooth,hcapzero,hcappos,hcapfar,hzeroUnique,
      hcapdiv,hc,hm,hQcompact,hzminP,hzminOut,hmval,hmin,hthreshold,hratio,hmaxA,hA0,
      hcapcondition,hweak'⟩
  have hnum : 0 < 2*M+|f (x₀,t₀)|+1 := by positivity
  have hL0 : 0 ≤ L := le_trans (div_pos hnum hm).le hratio
  have hAL : L ≤ A := le_trans (le_max_left _ _) hmaxA
  have horders := rn136b_lateral_boundary_orders
    (f:=f) (F:=F) (x₀:=x₀) (t₀:=t₀) (ε:=ε) (hε:=hε)
    (M:=M) (J:=J) (r:=r) (hFbound:=hFbound) (hnear:=hnear)
    (cap:=cap) (m:=m) (L:=L) (A:=A) (hAL:=hAL) (hcapzero:=hcapzero)
    (hcappos:=hcappos) (hmin:=hmin) (hPspace:=hPspace)
    (hthreshold:=hthreshold) (hL0:=hL0)
  rcases rn136b_lateral_boundary_estimates
      (f:=f) (F:=F) (x₀:=x₀) (t₀:=t₀) (ε:=ε)
      (M:=M) (hM:=hM) (J:=J) (r:=r) (cap:=cap) (c:=c) (m:=m)
      (L:=L) (A:=A) (hm:=hm) (hmaxA:=hmaxA) (hcapzero:=hcapzero)
      (hcappos:=hcappos) (hmin:=hmin) (hPspace:=hPspace)
      (horders:=horders) (hthreshold:=hthreshold) (hratio:=hratio)
      (hA0:=hA0) with
    ⟨hbottom,hcomplement,_,hinitial⟩
  exact ⟨M,J,r,cap,c,m,zmin,L,A,hM,hFbound,hSbound,hr,hnear,
    hcapSmooth,hcapzero,hcappos,hcapfar,hzeroUnique,hcapdiv,hc,hm,hQcompact,
    hzminP,hzminOut,
    hmval,hmin,hratio,hmaxA,hA0,hcapcondition,hweak',hbottom,hcomplement,
    horders,hinitial⟩

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.DD33_lateral_boundary_sandwich
    (hbox : ∀ i : Fin n, lo i < hi i)
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (f : PParabolic.Space n × ℝ → ℝ)
    (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting (PParabolic.Analysis.Comparison.spatialBox lo hi) a
      (a + ((b-a)+δ)))
    (S : ∀ j, PParabolic.BoxUnionEnergySolution p
      (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi)
      ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure)
      (by linarith : 0 < (b-a)+δ) (F j))
    (hf : ContinuousOn f
      ((closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ ({a} : Set ℝ)) ∪
        (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (b+δ))))
    (x₀ : PParabolic.Space n) (t₀ : ℝ)
    (hx₀ : x₀ ∈ frontier (PParabolic.Analysis.Comparison.spatialBox lo hi))
    (hta : a < t₀) (ht₀ : t₀ ≤ b+δ)
    (ε : ℝ) (hε : 0 < ε)
    (hconv : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ∀ z ∈ (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ ({a} : Set ℝ)) ∪
        (frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (b+δ)),
        |(F j).toFun z - f z| < ε) :
    ∃ M : ℝ, ∃ J : ℕ, ∃ r : ℝ,
    ∃ cap : PParabolic.Space n → ℝ, ∃ c m : ℝ, ∃ zmin : PParabolic.Space n × ℝ,
    ∃ L A : ℝ,
      let D : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox lo hi
      let H : ℝ := (b-a)+δ
      let T : ℝ := a+H
      let P : Set (PParabolic.Space n × ℝ) :=
        (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (b+δ))
      0 < M ∧
      (∀ j, ∀ z ∈ P,
        |(F j).toFun z| ≤ M) ∧
      (∀ j, ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T,
        ∀ᵐ x : PParabolic.Space n ∂PParabolic.FunctionSpaces.spatialMeasure D,
          |(S j).path.interior t x+(F j).toFun (x,t.val)| ≤ M) ∧
      0 < r ∧
      (∀ j, J ≤ j → ∀ y ∈ P,
        PParabolic.spatialLength (y.1-x₀)^2 + (y.2-t₀)^2 < r^2 →
          |(F j).toFun y-f (x₀,t₀)| < ε) ∧
      ContDiff ℝ (⊤ : ℕ∞) cap ∧ cap x₀ = 0 ∧
      (∀ x ∈ closure D, x ≠ x₀ → 0 < cap x) ∧
      (∀ x ∈ closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall x₀ 1,
        1 ≤ cap x) ∧
      (∀ z ∈ P, cap z.1+|z.2-t₀| = 0 → z = (x₀,t₀)) ∧
      (∀ x ∈ D,
        (∑ k : Fin n, fderiv ℝ (fun y : PParabolic.Space n =>
          PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ cap y (PParabolic.FunctionSpaces.Internal.basisVec j))) k)
          x (PParabolic.FunctionSpaces.Internal.basisVec k)) ≤ -c) ∧
      0 < c ∧ 0 < m ∧
      IsCompact (P \ {z | PParabolic.spatialLength (z.1-x₀)^2 + (z.2-t₀)^2 < r^2}) ∧
      zmin ∈ P ∧
      ¬(PParabolic.spatialLength (zmin.1-x₀)^2 + (zmin.2-t₀)^2 < r^2) ∧
      m = cap zmin.1+|zmin.2-t₀| ∧
      (∀ z ∈ P,
        ¬(PParabolic.spatialLength (z.1-x₀)^2 + (z.2-t₀)^2 < r^2) →
          m ≤ cap z.1+|z.2-t₀|) ∧
      (2*M+|f (x₀,t₀)|+1)/m ≤ L ∧
      max L ((L/c)^(1/(p.val-1))) ≤ A ∧ 0 ≤ A ∧
      L ≤ A^(p.val-1)*c ∧
      PParabolic.IsWeakSupersolution p
        (D ×ˢ Ioo a T)
        (fun z => A*cap z.1+L*|z.2-t₀|) ∧
      (∀ x ∈ closure D,
        0 ≤ A*cap x+L*|a-t₀|) ∧
      (∀ z ∈ P,
        ¬(PParabolic.spatialLength (z.1-x₀)^2 + (z.2-t₀)^2 < r^2) →
          2*M+|f (x₀,t₀)|+1 ≤ A*cap z.1+L*|z.2-t₀|) ∧
      (∀ j, J ≤ j → ∀ z ∈ P,
        f (x₀,t₀)-ε-(A*cap z.1+L*|z.2-t₀|) ≤ (F j).toFun z ∧
        (F j).toFun z ≤ f (x₀,t₀)+ε+(A*cap z.1+L*|z.2-t₀|)) ∧
      (∀ j, J ≤ j → ∀ᵐ x : PParabolic.Space n ∂PParabolic.FunctionSpaces.spatialMeasure
        D,
        f (x₀,t₀)-ε-(A*cap x+L*|a-t₀|) ≤ (F j).toFun (x,a) ∧
        (F j).toFun (x,a) ≤ f (x₀,t₀)+ε+(A*cap x+L*|a-t₀|)) ∧
      (∀ j, J ≤ j →
        ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T,
        ∀ᵐ x : PParabolic.Space n ∂PParabolic.FunctionSpaces.spatialMeasure D,
          f (x₀,t₀)-ε-(A*cap x+L*|t.val-t₀|) ≤
            (S j).path.interior t x+(F j).toFun (x,t.val) ∧
          (S j).path.interior t x+(F j).toFun (x,t.val) ≤
          f (x₀,t₀)+ε+(A*cap x+L*|t.val-t₀|)) := by
  classical
  let D := PParabolic.Analysis.Comparison.spatialBox lo hi
  let H := (b-a)+δ
  have hH : 0 < H := by dsimp [H]; linarith
  have hT : a+H = b+δ := by dsimp [H]; ring
  have hn : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst n
    simp [PParabolic.Analysis.Comparison.spatialBox] at hx₀
  have hf' : ContinuousOn f ((closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (a+H))) := by
    simpa only [hT] using hf
  have hconv' : ∀ e : ℝ, 0 < e → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ∀ z ∈ (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (a+H)),
        |(F j).toFun z-f z| < e := by simpa only [hT] using hconv
  obtain ⟨M,hM,hMF,hMS,hnear⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd33_lift_boundary_bounds hn p
    (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi)
    ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure)
    hH f hf' F hconv' S
  have hLiftBound : ∃ M : ℝ, 0 < M ∧
      (∀ j, ∀ z ∈ ((closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (b+δ))),
        |(F j).toFun z| ≤ M) ∧
      (∀ j, ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        |(S j).path.interior t x+(F j).toFun (x,t.val)| ≤ M) ∧
      (∀ z ∈ ((closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (b+δ))),
        ∀ η : ℝ, 0 < η → ∃ J : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ j, J ≤ j →
          ∀ y ∈ ((closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (b+δ))),
            PParabolic.spatialLength (y.1-z.1)^2+(y.2-z.2)^2 < ρ^2 → |(F j).toFun y-f z| < η) := by
    refine ⟨M,hM,?_,?_,?_⟩
    · simpa only [hT] using hMF
    · intro j
      exact Filter.Eventually.of_forall (fun t => hMS j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    · intro z hz η hη
      have hz' : z ∈ ((closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (a+H))) := by
        simpa only [hT] using hz
      obtain ⟨r,hr,J,hfnear,hconvlate,hFnear⟩ := hnear z hz' η hη
      refine ⟨J,r,hr,?_⟩
      intro j hj y hy hy2
      have hy' : y ∈ ((closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (a+H))) := by
        simpa only [hT] using hy
      have hsq : 0 ≤ PParabolic.spatialLength (y.1-z.1)^2+(y.2-z.2)^2 := by positivity
      have hsqrt := Real.sq_sqrt hsq
      have hsqrt0 := Real.sqrt_nonneg (PParabolic.spatialLength (y.1-z.1)^2+(y.2-z.2)^2)
      have hsqrtr : Real.sqrt (PParabolic.spatialLength (y.1-z.1)^2+(y.2-z.2)^2) < r := by nlinarith
      exact hFnear j hj y hy' hsqrtr
  rcases Wiener.Resolutivity.Dirichlet.rn136b_lateral_prepare (p:=p) (lo:=lo) (hi:=hi)
    hbox hab hδ f F S hf x₀ t₀ hx₀ hta ht₀ ε hε hLiftBound with
    ⟨M,J,r,cap,c,m,zmin,L,A,hM,hFbound,hSbound,hr,hnear,
      hcapSmooth,hcapzero,hcappos,hcapfar,hzeroUnique,hcapdiv,hc,hm,hQcompact,
      hzminP,hzminOut,
      hmval,hminout,hratio,hmax,hA0,hcapcondition,hweak,hbottom,hcomplement,
      horders,hinitial⟩
  let T : ℝ := a+H
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (b+δ))
  have hD : IsOpen D := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hDc : IsCompact (closure D) := PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi
  have hDb : Bornology.IsBounded D := hDc.isBounded.subset subset_closure
  have hT' : T = b+δ := by dsimp [T,H]; ring
  have hAT : a < T := by rw [hT']; linarith
  have hweak' : PParabolic.IsWeakSupersolution p
      (D ×ˢ Ioo a T) (fun z => A*cap z.1+L*|z.2-t₀|) := by
    simpa [D,H,T] using hweak
  have hLiftedComparison := Wiener.Resolutivity.Dirichlet.rn136b_lateral_comparison
    (p:=p) (lo:=lo) (hi:=hi) (f (x₀,t₀)) hab hδ F S x₀ t₀ ε J P rfl
      cap hcapSmooth L A hDb hH hAT hn hweak' horders
  exact ⟨M,J,r,cap,c,m,zmin,L,A,hM,hFbound,hSbound,hr,hnear,
    hcapSmooth,hcapzero,hcappos,hcapfar,hzeroUnique,hcapdiv,hc,hm,hQcompact,
    hzminP,hzminOut,
    hmval,hminout,hratio,hmax,hA0,hcapcondition,hweak',hbottom,hcomplement,
    horders,hinitial,hLiftedComparison⟩


end LateralNode
end Wiener.Resolutivity.Dirichlet
end
