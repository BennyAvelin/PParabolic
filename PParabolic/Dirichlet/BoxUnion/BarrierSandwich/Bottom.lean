/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.Euclidean
public import PParabolic.FunctionSpaces.Sobolev.Energy.Space
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingStep
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergySolution
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.BarrierLiftComparison
import PParabolic.Comparison.Energy.BoxUnion.OrderedLiftComparison
import PParabolic.Dirichlet.BoxUnion.BottomPowerFluxBarrier
import PParabolic.Elliptic.Resolutivity.Dirichlet.GraphEnergyComparison.BottomGraphSigned
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.LiftDerivative
import PParabolic.Elliptic.Resolutivity.Dirichlet.GraphEnergyComparison.LiftSobolev
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.LiftIdentity
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.ScalarTime
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates.Lift
import PParabolic.Dirichlet.BoxUnion.BarrierSandwich.LiftBound
import PParabolic.Equation.Evolution.TruncationDissipativity
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


@[expose] public section
noncomputable section
open Wiener MeasureTheory Set Filter
open Wiener.Evolution Wiener.Replacement
open scoped ENNReal Topology

namespace Wiener.Resolutivity.Dirichlet
private theorem source_smooth_lift_bundle
    {n : ℕ} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ L Ld : PParabolic.FunctionSpaces.Evolution.HPath D a b, ∃ G : PParabolic.Space n × ℝ → ℝ,
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
        (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => F.toFun (x,t.val)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
        (Ld t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => (fderiv ℝ F.toFun (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ))) ∧
      ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧
      ∀ z ∈ closure D ×ˢ Icc a b, G =ᶠ[𝓝 z] F.toFun :=
  @PParabolic.Existence.Internal.Resolutivity.Dirichlet.orderedLift_hpath_and_timeDerivative n D a b hD hDb F

section LiftDual
variable {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
local instance _root_.PParabolic.Dirichlet.Internal.instDD33Bottom32979cf5 : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Dirichlet.Internal.instDD33Bottom1c24b3e4 : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Dirichlet.Internal.instDD33Bottom2615accd : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Dirichlet.Internal.instDD33Bottom17a35a5d : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ)
    inferInstance ℝ inferInstance inferInstance inferInstance

private theorem source_lift_adjoint_aestronglyMeasurable
    {a b : ℝ} (Ld : PParabolic.FunctionSpaces.Evolution.HPath D a b) :
    AEStronglyMeasurable
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  have hEarg : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => Ld (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) :=
    Ld.continuous.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed a b)
  exact (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD).continuous.comp_aestronglyMeasurable
    hEarg.aestronglyMeasurable

private theorem source_lift_adjoint_bounded
    {a b : ℝ} (Ld : PParabolic.FunctionSpaces.Evolution.HPath D a b) :
    ∃ C : ℝ, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld t)‖ ≤ C := by
  let Eclosed : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    fun t => PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld t)
  have hEclosed : Continuous Eclosed :=
    (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD).continuous.comp Ld.continuous
  let C := (isCompact_univ.bddAbove_image hEclosed.norm.continuousOn).choose
  have hC := (isCompact_univ.bddAbove_image hEclosed.norm.continuousOn).choose_spec
  refine ⟨max C 0, fun t => ?_⟩
  have ht := hC (mem_image_of_mem _ (Set.mem_univ t))
  exact ht.trans (le_max_left _ _)

private theorem source_lift_adjoint_memLp
    {a b : ℝ} (Ld : PParabolic.FunctionSpaces.Evolution.HPath D a b) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  let hbound := source_lift_adjoint_bounded p hD Ld
  let C := hbound.choose
  have hC := hbound.choose_spec
  have hEtBound : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))‖ ≤ C :=
    fun t => hC (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  exact MemLp.of_bound (source_lift_adjoint_aestronglyMeasurable p hD Ld)
    C (Eventually.of_forall hEtBound)

private theorem source_lift_adjoint_apply
    (hDb : Bornology.IsBounded D) {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (Ld : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hLd : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (Ld t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => (fderiv ℝ F.toFun (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ))) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∀ v : PParabolic.MixedGraph p hD,
      PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) v =
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t v := by
  intro t v
  have hAdj := (PParabolic.FunctionSpaces.Internal.source_function_space_A2 p hD hDb).2.2.2.2
  have hderiv : (Ld.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
    filter_upwards [hLd (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx
    change Ld.interior t x = _ at hx
    simpa only [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative] using hx
  rw [hAdj, L2.inner_def]
  unfold PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing
  apply integral_congr_ae
  filter_upwards [hderiv] with x hx
  simp only [RCLike.inner_apply, conj_trivial]
  change (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x) * Ld.interior t x = _
  rw [hx]
  ring

private theorem source_smooth_lift_dual_profile
    (hDb : Bornology.IsBounded D) {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (Ld : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hLd : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (Ld t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => (fderiv ℝ F.toFun (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ))) :
    ∃ e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD),
      MemLp e p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∀ v : PParabolic.MixedGraph p hD,
        e t v = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t v := by
  let E : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    fun t => PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
  exact ⟨E, source_lift_adjoint_memLp p hD Ld,
    source_lift_adjoint_apply p hD hDb F Ld hLd⟩

private theorem source_smooth_lift_distributional_identity
    (hDb : Bornology.IsBounded D) {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (L : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => F.toFun (x,t.val))
    (G : PParabolic.Space n × ℝ → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hGc : HasCompactSupport G)
    (hGnear : ∀ z ∈ closure D ×ˢ Icc a b, G =ᶠ[𝓝 z] F.toFun)
    (e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (he : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∀ v : PParabolic.MixedGraph p hD,
      e t v = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t v) :
    ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, e t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          inner ℝ (L.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) *
            deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  intro v φ hφ hcφ hsφ
  let vH := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v
  let J : ℝ → ℝ := fun t => ∫ x, G (x,t) * vH x ∂PParabolic.FunctionSpaces.spatialMeasure D
  let K : ℝ → ℝ := fun t =>
    ∫ x, (fderiv ℝ G (x,t)) ((0 : PParabolic.Space n),(1 : ℝ)) * vH x
      ∂PParabolic.FunctionSpaces.spatialMeasure D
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
    have hGnear' := (hGnear (x,t.val)
      ⟨subset_closure hxD,⟨t.property.1.le,t.property.2.le⟩⟩).eq_of_nhds
    change L.interior t x = F.toFun (x,t.val) at hx
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hx, ← hGnear']
    ring
  have hEtoK : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, e t v = K t.val := by
    filter_upwards with t
    rw [he t v]
    unfold PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing K
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    have hlocal := hGnear (x,t.val)
      ⟨subset_closure hx,⟨t.property.1.le,t.property.2.le⟩⟩
    have hfd : fderiv ℝ F.toFun (x,t.val) = fderiv ℝ G (x,t.val) :=
      hlocal.symm.fderiv_eq
    have hfd' : (fderiv ℝ F.toFun (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ)) =
        (fderiv ℝ G (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ)) := by
      exact congrArg (fun d : (PParabolic.Space n × ℝ) →L[ℝ] ℝ =>
        d ((0 : PParabolic.Space n),(1 : ℝ))) hfd
    change (fderiv ℝ F.toFun (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ)) * vH x = _
    rw [hfd']
  have hleft :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        inner ℝ (L.interior t) vH * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, J t.val * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    apply integral_congr_ae
    exact Eventually.of_forall fun t => congrArg
      (fun z : ℝ => z * deriv φ t.val) (hJpair t)
  have hright :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, e t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, K t.val * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    apply integral_congr_ae
    filter_upwards [hEtoK] with t ht
    rw [ht]
  have hleftTime :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, J t.val * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        ∫ t : ℝ, J t * deriv φ t := by
    calc
      _ = ∫ t in Ioo a b, J t * deriv φ t :=
        PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (fun t => J t * deriv φ t)
      _ = _ := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro t ht
        rw [deriv_of_notMem_tsupport (fun h => ht (hsφ h)), mul_zero]
  have hrightTime :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, K t.val * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        ∫ t : ℝ, K t * φ t := by
    calc
      _ = ∫ t in Ioo a b, K t * φ t :=
        PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (fun t => K t * φ t)
      _ = _ := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro t ht
        rw [image_eq_zero_of_notMem_tsupport (fun h => ht (hsφ h)), mul_zero]
  rw [hleft, hright, hleftTime, hrightTime]
  linarith [hIBP]

private theorem source_smooth_lift_sobolev_profile
    (hDb : Bornology.IsBounded D) {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ ell : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD,
      MemLp ell p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        ((ell t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => F.toFun (x,t.val)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        ((ell t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
  obtain ⟨G,hG,hGc,hnear⟩ := PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hDb F
  obtain ⟨l,hlc,hlv,hlg⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_continuous_sobolev_profile_of_compact_smooth p hD hDb G hG hGc
  let ell : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD := fun t => l t.val
  refine ⟨ell,PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction hlc p.q,?_,?_⟩
  · intro t
    filter_upwards [hlv t.val,ae_restrict_mem hD.measurableSet] with x hx hxD
    have hEq := hnear (x,t.val)
      ⟨subset_closure hxD,⟨t.property.1.le,t.property.2.le⟩⟩
    have hpt := hEq.eq_of_nhds
    change (ell t).val.fst x = F.toFun (x,t.val)
    rw [hx,hpt]
  · intro t
    filter_upwards [hlg t.val,ae_restrict_mem hD.measurableSet] with x hx hxD
    let xs : D := ⟨x,hxD⟩
    have hderiv := PParabolic.Existence.Internal.Replacement.lifting_derivatives_of_local_extension F G hG hnear xs
      (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    change ((ell t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x = _
    change ((l t.val).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x = _ at hx
    rw [hx]
    exact hderiv.1.symm

private theorem source_dd2_lifted_gradient_identity
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a H : ℝ} (hH : 0 < H)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a + H))
    (S : PParabolic.BoxUnionEnergySolution p hD hDb hH F)
    (ell : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.Sobolev p hD)
    (hellgrad : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
      ((ell t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
      ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (S.correction t) + ell t).val.snd :
        PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S.correction t := by
  intro t
  let A := PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (S.correction t)
  have hproj : (A + ell t).val.snd = A.val.snd + (ell t).val.snd := by
    change WithLp.sndL p.q ℝ _ _ (A.val + (ell t).val) =
      WithLp.sndL p.q ℝ _ _ A.val + WithLp.sndL p.q ℝ _ _ (ell t).val
    exact (WithLp.sndL p.q ℝ _ _).map_add _ _
  have hA : (A.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (S.correction t) := rfl
  have hadd := Lp.coeFn_add A.val.snd (ell t).val.snd
  filter_upwards [hellgrad t, hadd] with x hx hsum
  change ((A + ell t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x = _
  rw [hproj, hsum]
  change A.val.snd x + (ell t).val.snd x = _
  rw [hx, hA]
  rfl

private theorem source_dd2_energy_graph_bounds
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a H : ℝ} (hH : 0 < H)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a + H))
    (S : PParabolic.BoxUnionEnergySolution p hD hDb hH F)
    (ell : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.Sobolev p hD)
    (hgrad : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
      ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (S.correction t) + ell t).val.snd :
        PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S.correction t)
    (e : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (he : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), ∀ v : PParabolic.MixedGraph p hD,
      e t v = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t v) :
    PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySubsolution p hD a (a + H) S.derivative e
      (fun t x => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (S.correction t) + ell t).val.snd x) ∧
    PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySupersolution p hD a (a + H) S.derivative e
      (fun t x => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (S.correction t) + ell t).val.snd x) := by
  have henergy (v : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD)
      (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H))) :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), S.derivative t (v t) + e t (v t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) +
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), ∫ x,
          inner ℝ (PParabolic.Equation.pFlux p ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (S.correction t) + ell t).val.snd x))
            ((v t).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H) = 0 := by
    let IA : ℝ := ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), S.derivative t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)
    let IB : ℝ := ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), ∫ x,
      inner ℝ (PParabolic.Equation.pFlux p ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (S.correction t) + ell t).val.snd x))
        ((v t).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)
    let IC : ℝ := ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t (v t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)
    let IE : ℝ := ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), e t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)
    obtain ⟨hdIntegrable, hfluxIntegrable, hforceIntegrable, hweak⟩ :=
      S.weakEquation.test v hv
    have hforcing : IE = IC := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => he t (v t)
    have hflux : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F S.correction t (v t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) = IB := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        unfold PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing
        apply integral_congr_ae
        filter_upwards [hgrad t] with x hx
        change inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S.correction t x))
            (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (v t) x) =
          inner ℝ (PParabolic.Equation.pFlux p ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD
            (S.correction t) + ell t).val.snd x))
            (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (v t) x)
        rw [← hx]
    have hweak' : IA + IB = -IC := by
      dsimp [IA, IC]
      rw [← hflux]
      exact hweak
    have heIntegrable : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a + H) => e t (v t))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) := by
      apply hforceIntegrable.congr
      filter_upwards with t
      exact (he t (v t)).symm
    have hsplit : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), S.derivative t (v t) + e t (v t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) = IA + IE := by
      simpa [IA, IE] using integral_add hdIntegrable heIntegrable
    calc
      _ = (IA + IE) + IB := by
        simpa [IB] using congrArg (fun r : ℝ => r + IB) hsplit
      _ = 0 := by rw [hforcing]; linarith [hweak']
  constructor
  · intro v hv hnonneg
    have h := henergy v hv
    exact le_of_eq h
  · intro v hv hnonneg
    have h := henergy v hv
    exact le_of_eq h.symm

private theorem source_continuous_function_memLp_on_bounded_domain
    {n : ℕ} {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (f : PParabolic.Space n → ℝ) (hf : Continuous f) :
    MemLp f 2 (PParabolic.FunctionSpaces.spatialMeasure D) := by
  have hfinite : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := by
    dsimp [PParabolic.FunctionSpaces.spatialMeasure]
    exact isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  obtain ⟨C,hC⟩ := hDb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn.norm
  have hbound : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ‖f x‖ ≤ C := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    have h := hC x (subset_closure hx)
    simpa [Real.norm_eq_abs, abs_abs] using h
  exact @MemLp.of_bound (PParabolic.Space n) ℝ _ 2 (PParabolic.FunctionSpaces.spatialMeasure D) inferInstance hfinite
    f hf.aestronglyMeasurable.restrict C hbound

private theorem source_bottom_barrier_graph_energy
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a H : ℝ} (_hH : 0 < H) (x₀ : PParabolic.Space n) (K : ℝ)
    (e : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (q : StrongDual ℝ (PParabolic.MixedGraph p hD))
    (he : MemLp e p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)))
    (hq : ∀ v : PParabolic.MixedGraph p hD, q v =
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ
        (fun y : PParabolic.Space n => K * PParabolic.spatialLength (y-x₀)^(p.val/(p.val-1))) x (PParabolic.FunctionSpaces.Internal.basisVec i))))
        (v.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (hgraph : ∀ v : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.MixedGraph p hD,
      MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v t) x) →
      0 ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), e t (v t) + q (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H))
    (hgraphNeg : ∀ v : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.MixedGraph p hD,
      MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v t) x) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), (-e t) (v t) + (-q) (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) ≤ 0)
    (ellPlus ellMinus : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.Sobolev p hD)
    (hEllPlusGrad : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
      ((ellPlus t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ
          (fun y : PParabolic.Space n => K * PParabolic.spatialLength (y-x₀)^(p.val/(p.val-1))) x (PParabolic.FunctionSpaces.Internal.basisVec i)))
    (hEllMinusGrad : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
      ((ellMinus t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => -PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ
          (fun y : PParabolic.Space n => K * PParabolic.spatialLength (y-x₀)^(p.val/(p.val-1))) x (PParabolic.FunctionSpaces.Internal.basisVec i))) :
    PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySupersolution p hD a (a+H) (fun _ => 0) e
      (fun t x => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (0 : PParabolic.MixedGraph p hD) + ellPlus t).val.snd x) ∧
    PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySubsolution p hD a (a+H) (fun _ => 0) (fun t => -e t)
      (fun t x => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (0 : PParabolic.MixedGraph p hD) + ellMinus t).val.snd x) := by
  let fb : PParabolic.Space n → ℝ := fun x => K * PParabolic.spatialLength (x-x₀)^(p.val/(p.val-1))
  let Gplus : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.Space n → PParabolic.HilbertVec n := fun t x =>
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (0 : PParabolic.MixedGraph p hD) + ellPlus t).val.snd x
  let Gminus : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.Space n → PParabolic.HilbertVec n := fun t x =>
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (0 : PParabolic.MixedGraph p hD) + ellMinus t).val.snd x
  have hGplus : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), Gplus t =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ fb x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
    intro t
    filter_upwards [hEllPlusGrad t] with x hx
    change ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (0 : PParabolic.MixedGraph p hD) + ellPlus t).val.snd) x = _
    simpa only [map_zero, zero_add] using hx
  have hGminus : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), Gminus t =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => -PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ fb x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
    intro t
    filter_upwards [hEllMinusGrad t] with x hx
    change ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (0 : PParabolic.MixedGraph p hD) + ellMinus t).val.snd) x = _
    simpa only [map_zero, zero_add] using hx
  have hFluxPlus : ∀ v : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.MixedGraph p hD, ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
      q (v t) = ∫ x, inner ℝ (PParabolic.Equation.pFlux p (Gplus t x)) ((v t).val.fst.val.snd x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    intro v t
    rw [hq]
    apply integral_congr_ae
    filter_upwards [hGplus t] with x hx
    rw [hx]
  have hFluxMinus : ∀ v : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.MixedGraph p hD, ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
      (-q) (v t) = ∫ x, inner ℝ (PParabolic.Equation.pFlux p (Gminus t x)) ((v t).val.fst.val.snd x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    intro v t
    have hneg : (-q) (v t) = -(q (v t)) := by rfl
    rw [hneg, hq (v t), ← integral_neg]
    apply integral_congr_ae
    filter_upwards [hGminus t] with x hx
    rw [hx, PParabolic.Equation.Internal.Evolution.pFlux_neg, inner_neg_left]
  have heNeg : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+H) => -e t)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) := he.neg
  have hsuper : PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySupersolution p hD a (a+H) (fun _ => 0) e Gplus := by
    intro v hv hpos
    have hsign := hgraph v hv hpos
    have heInt := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p he hv
    have hqInt := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p (memLp_const q) hv
    have hfluxInt : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+H) =>
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p (Gplus t x)) ((v t).val.fst.val.snd x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) := by
      apply hqInt.congr
      exact Eventually.of_forall fun t => hFluxPlus v t
    have hfluxEq : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p (Gplus t x)) ((v t).val.fst.val.snd x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), q (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H) :=
      integral_congr_ae (Eventually.of_forall fun t => (hFluxPlus v t).symm)
    have hsplit :
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), e t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) +
          ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
            ∫ x, inner ℝ (PParabolic.Equation.pFlux p (Gplus t x)) ((v t).val.fst.val.snd x)
              ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), e t (v t) + q (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H) := by
      calc
        _ = (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), e t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) +
            ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), q (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H) :=
          congrArg (fun z : ℝ => (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), e t (v t)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) + z) hfluxEq
        _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), e t (v t) + q (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H) :=
          (integral_add heInt hqInt).symm
    change 0 ≤ _
    calc
      0 ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), e t (v t) + q (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H) := hsign
      _ = (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), e t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) +
          ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), ∫ x, inner ℝ (PParabolic.Equation.pFlux p (Gplus t x))
            ((v t).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H) := hsplit.symm
      _ = (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), (fun _ : PParabolic.FunctionSpaces.Evolution.Time a (a+H) =>
            (0 : StrongDual ℝ (PParabolic.MixedGraph p hD))) t (v t) +
            e t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) +
          ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), ∫ x, inner ℝ (PParabolic.Equation.pFlux p (Gplus t x))
            ((v t).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H) := by simp
  have hsub : PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySubsolution p hD a (a+H) (fun _ => 0)
      (fun t => -e t) Gminus := by
    intro v hv hpos
    have hsign := hgraphNeg v hv hpos
    have heInt := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p heNeg hv
    have hqInt := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p (memLp_const (-q)) hv
    have hfluxInt : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+H) =>
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p (Gminus t x)) ((v t).val.fst.val.snd x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) := by
      apply hqInt.congr
      exact Eventually.of_forall fun t => hFluxMinus v t
    have hfluxEq : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p (Gminus t x)) ((v t).val.fst.val.snd x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), (-q) (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H) :=
      integral_congr_ae (Eventually.of_forall fun t => (hFluxMinus v t).symm)
    have hsplit :
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), (-e t) (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) +
          ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
            ∫ x, inner ℝ (PParabolic.Equation.pFlux p (Gminus t x)) ((v t).val.fst.val.snd x)
              ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), (-e t) (v t) + (-q) (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H) := by
      calc
        _ = (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), (-e t) (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) +
            ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), (-q) (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H) :=
          congrArg (fun z : ℝ => (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), (-e t) (v t)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) + z) hfluxEq
        _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), (-e t) (v t) + (-q) (v t)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H) := (integral_add heInt hqInt).symm
    change _ ≤ 0
    calc
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), (fun _ : PParabolic.FunctionSpaces.Evolution.Time a (a+H) =>
          (0 : StrongDual ℝ (PParabolic.MixedGraph p hD))) t (v t) +
          (-e t) (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) +
          ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), ∫ x, inner ℝ (PParabolic.Equation.pFlux p (Gminus t x))
            ((v t).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H) =
          ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), (-e t) (v t) + (-q) (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H) := by
        simpa only [zero_apply, zero_add] using hsplit
      _ ≤ 0 := hsign
  exact ⟨hsuper,hsub⟩

private theorem source_bottom_barrier_profiles
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)]
    {a H : ℝ} (x₀ : PParabolic.Space n) (K L c : ℝ) :
    ∃ ellPlus ellMinus : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.Sobolev p hD,
      MemLp ellPlus p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) ∧
      MemLp ellMinus p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) ∧
      MemLp (fun x : PParabolic.Space n => c + K * PParabolic.spatialLength (x-x₀)^(p.val/(p.val-1)))
        2 (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      MemLp (fun x : PParabolic.Space n => c - K * PParabolic.spatialLength (x-x₀)^(p.val/(p.val-1)))
        2 (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
        ((ellPlus t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => c + PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L (x,t.val)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
        ((ellMinus t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => c - PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L (x,t.val)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
        ((ellPlus t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ
            (fun y : PParabolic.Space n => K * PParabolic.spatialLength (y-x₀) ^ (p.val/(p.val-1)))
            x (PParabolic.FunctionSpaces.Internal.basisVec i))) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
        ((ellMinus t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => -PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ
            (fun y : PParabolic.Space n => K * PParabolic.spatialLength (y-x₀) ^ (p.val/(p.val-1)))
            x (PParabolic.FunctionSpaces.Internal.basisVec i))) := by
  let qexp : ℝ := p.val/(p.val-1)
  let fb : PParabolic.Space n → ℝ := fun x => K * PParabolic.spatialLength (x-x₀)^qexp
  let fplus : PParabolic.Space n → ℝ := fun x => c + fb x
  let fminus : PParabolic.Space n → ℝ := fun x => c - fb x
  let gplus : ℝ → ℝ := fun t => L*(t-a)
  let gminus : ℝ → ℝ := fun t => (-L)*(t-a)
  have hfb : ContDiff ℝ 1 fb := by
    have hbar := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x₀ a K L
    have htime : ContDiff ℝ 1 (fun x : PParabolic.Space n => (x,a)) := contDiff_id.prodMk contDiff_const
    have hcomp := hbar.comp htime
    simpa only [fb, qexp, Function.comp_def, PParabolic.Equation.Internal.Comparison.bottomPowerBarrier,
      sub_self, mul_zero, add_zero] using hcomp
  have hfplus : ContDiff ℝ 1 fplus := by
    dsimp [fplus]
    exact contDiff_const.add (hfb.of_le (by norm_num))
  have hfminus : ContDiff ℝ 1 fminus := by
    dsimp [fminus]
    exact contDiff_const.sub (hfb.of_le (by norm_num))
  have hgplus : Continuous gplus := by
    exact continuous_const.mul (continuous_id.sub continuous_const)
  have hgminus : Continuous gminus := by
    exact (continuous_const.neg).mul (continuous_id.sub continuous_const)
  have hmemPlus : MemLp fplus 2 (PParabolic.FunctionSpaces.spatialMeasure D) :=
    source_continuous_function_memLp_on_bounded_domain hD hDb fplus hfplus.continuous
  have hmemMinus : MemLp fminus 2 (PParabolic.FunctionSpaces.spatialMeasure D) :=
    source_continuous_function_memLp_on_bounded_domain hD hDb fminus hfminus.continuous
  let ellPlus : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.Sobolev p hD :=
    Classical.choose (PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.separable_lift_sobolev p hD hDb a (a+H) fplus hfplus gplus hgplus)
  have hellPlus := Classical.choose_spec
    (PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.separable_lift_sobolev p hD hDb a (a+H) fplus hfplus gplus hgplus)
  let ellMinus : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.Sobolev p hD :=
    Classical.choose (PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.separable_lift_sobolev p hD hDb a (a+H) fminus hfminus gminus hgminus)
  have hellMinus := Classical.choose_spec
    (PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.separable_lift_sobolev p hD hDb a (a+H) fminus hfminus gminus hgminus)
  have hEllPlusVal : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
      ((ellPlus t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => c + PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L (x,t.val) := by
    intro t
    have h := hellPlus.2.1 t
    filter_upwards [h] with x hx
    rw [hx]
    simp [PParabolic.Equation.Internal.Comparison.bottomPowerBarrier, fplus, gplus, fb, qexp]
    ring
  have hEllMinusVal : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
      ((ellMinus t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => c - PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L (x,t.val) := by
    intro t
    have h := hellMinus.2.1 t
    filter_upwards [h] with x hx
    rw [hx]
    simp [PParabolic.Equation.Internal.Comparison.bottomPowerBarrier, fminus, gminus, fb, qexp]
    ring
  have hderivPlus (x : PParabolic.Space n) (i : Fin n) :
      fderiv ℝ fplus x (PParabolic.FunctionSpaces.Internal.basisVec i) = fderiv ℝ fb x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    simp [fplus]
  have hderivMinus (x : PParabolic.Space n) (i : Fin n) :
      fderiv ℝ fminus x (PParabolic.FunctionSpaces.Internal.basisVec i) = -fderiv ℝ fb x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    have hconst : DifferentiableAt ℝ (fun _ : PParabolic.Space n => c) x := differentiableAt_const _
    have hfbD : Differentiable ℝ fb := hfb.differentiable (by norm_num)
    have hfbx : DifferentiableAt ℝ fb x := hfbD.differentiableAt
    rw [show fminus = (fun _ : PParabolic.Space n => c) - fb by rfl]
    rw [fderiv_sub hconst hfbx]
    simp
  have hEllPlusGrad : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
      ((ellPlus t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ fb x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
    intro t
    filter_upwards [hellPlus.2.2 t] with x hx
    have hv : PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ fplus x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
        PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ fb x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
      apply congrArg PParabolic.HilbertVec.ofVec
      funext i
      exact hderivPlus x i
    exact hx.trans hv
  have hEllMinusGrad : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
      ((ellMinus t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => -PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ fb x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
    intro t
    filter_upwards [hellMinus.2.2 t] with x hx
    have hv : PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ fminus x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
        -PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ fb x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
      rw [show (fun i => fderiv ℝ fminus x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
        fun i => -(fderiv ℝ fb x (PParabolic.FunctionSpaces.Internal.basisVec i)) from funext (hderivMinus x)]
      change WithLp.toLp 2 (-(fun i => fderiv ℝ fb x (PParabolic.FunctionSpaces.Internal.basisVec i))) =
        -WithLp.toLp 2 (fun i => fderiv ℝ fb x (PParabolic.FunctionSpaces.Internal.basisVec i))
      exact WithLp.toLp_neg 2 _
    exact hx.trans hv
  exact ⟨ellPlus,ellMinus,hellPlus.1,hellMinus.1,hmemPlus,hmemMinus,
    hEllPlusVal,hEllMinusVal,hEllPlusGrad,hEllMinusGrad⟩

private theorem source_bottom_barrier_paths
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)]
    {a H : ℝ} (hH : 0 < H) (x₀ : PParabolic.Space n) (K L c : ℝ)
    (e : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H))
    (hU : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H),
      (U t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L (x,t.val))
    (hev : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), ∀ v : PParabolic.MixedGraph p hD,
      e t v = L * ∫ x, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (hmemPlus : MemLp (fun x : PParabolic.Space n => c + K * PParabolic.spatialLength (x-x₀)^(p.val/(p.val-1)))
      2 (PParabolic.FunctionSpaces.spatialMeasure D))
    (hmemMinus : MemLp (fun x : PParabolic.Space n => c - K * PParabolic.spatialLength (x-x₀)^(p.val/(p.val-1)))
      2 (PParabolic.FunctionSpaces.spatialMeasure D)) :
    ∃ Uplus Uminus : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H),
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H),
        (Uplus t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => c + PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L (x,t.val)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H),
        (Uminus t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => c - PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L (x,t.val)) ∧
      (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a (a+H) →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), e t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
            inner ℝ (Uplus (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) *
              deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H))) ∧
      (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a (a+H) →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), (-e t) v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
            inner ℝ (Uminus (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) *
              deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H))) := by
  let fplus : PParabolic.Space n → ℝ := fun x => c + K * PParabolic.spatialLength (x-x₀)^(p.val/(p.val-1))
  let fminus : PParabolic.Space n → ℝ := fun x => c - K * PParabolic.spatialLength (x-x₀)^(p.val/(p.val-1))
  let gplus : ℝ → ℝ := fun t => L*(t-a)
  let gminus : ℝ → ℝ := fun t => (-L)*(t-a)
  have hgplus : Continuous gplus := by
    exact continuous_const.mul (continuous_id.sub continuous_const)
  have hgminus : Continuous gminus := by
    exact (continuous_const.neg).mul (continuous_id.sub continuous_const)
  let cH : PParabolic.FunctionSpaces.ValueLp D := (memLp_const c).toLp (fun _ : PParabolic.Space n => c)
  let constPath : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H) := ⟨fun _ => cH, continuous_const⟩
  let Uplus : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H) := U + constPath
  let Uminus : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H) := constPath - U
  have hcH : (cH : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => c :=
    (memLp_const c).coeFn_toLp
  have hUplus : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H),
      (Uplus t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => c + PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L (x,t.val) := by
    intro t
    have hadd := Lp.coeFn_add (U t) cH
    filter_upwards [hU t, hadd, hcH] with x hUₜ hadd hc
    change (U t + cH : PParabolic.FunctionSpaces.ValueLp D) x = _
    rw [hadd]
    change (U t : PParabolic.Space n → ℝ) x + cH x = _
    rw [hc,hUₜ]
    simp only [PParabolic.Equation.Internal.Comparison.bottomPowerBarrier]
    ring
  have hUminus : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H),
      (Uminus t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => c - PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L (x,t.val) := by
    intro t
    have hsub := Lp.coeFn_sub cH (U t)
    filter_upwards [hU t, hsub, hcH] with x hUₜ hsub hc
    change (cH - U t : PParabolic.FunctionSpaces.ValueLp D) x = _
    rw [hsub]
    change cH x - (U t : PParabolic.Space n → ℝ) x = _
    rw [hc,hUₜ]
  have hUplusSep : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H),
      (Uplus t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => fplus x + gplus t.val := by
    intro t
    filter_upwards [hUplus t] with x hx
    rw [hx]
    simp [PParabolic.Equation.Internal.Comparison.bottomPowerBarrier, fplus, gplus]
    ring
  have hUminusSep : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H),
      (Uminus t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => fminus x + gminus t.val := by
    intro t
    filter_upwards [hUminus t] with x hx
    rw [hx]
    simp [PParabolic.Equation.Internal.Comparison.bottomPowerBarrier, fminus, gminus]
    ring
  have htimePlus : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), ∀ v : PParabolic.MixedGraph p hD,
      e t v = L * ∫ x, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x ∂PParabolic.FunctionSpaces.spatialMeasure D := hev
  have htimeMinus : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), ∀ v : PParabolic.MixedGraph p hD,
      (-e t) v = (-L) * ∫ x, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    intro t v
    change -(e t v) = _
    rw [hev t v]
    ring
  have hscalarPlus : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a (a+H) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), L * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), L*(t.val-a)*deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) := by
    intro φ hφ hc hs
    exact PParabolic.Comparison.Internal.Resolutivity.Dirichlet.bottom_time_distributional_identity a (a+H) L φ hφ hc hs
  have hscalarMinus : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a (a+H) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), (-L) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), (-L)*(t.val-a)*deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) := by
    intro φ hφ hc hs
    exact PParabolic.Comparison.Internal.Resolutivity.Dirichlet.bottom_time_distributional_identity a (a+H) (-L) φ hφ hc hs
  have hdistPlus := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_separable_lift_distributional_identity
    p hD hDb (lt_add_of_pos_right a hH) fplus hmemPlus gplus (fun _ => L) hgplus
    Uplus hUplusSep e htimePlus hscalarPlus
  have hdistMinus := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_separable_lift_distributional_identity
    p hD hDb (lt_add_of_pos_right a hH) fminus hmemMinus gminus (fun _ => -L) hgminus
    Uminus hUminusSep (fun t => -e t) htimeMinus hscalarMinus
  exact ⟨Uplus,Uminus,hUplus,hUminus,hdistPlus,hdistMinus⟩

private theorem source_dd33_bottom_boundary_order
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {a H : ℝ}
    (f : PParabolic.Space n × ℝ → ℝ) (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (a+H))
    (x₀ : PParabolic.Space n) (ε : ℝ) (hε : 0 < ε)
    (P : Set (PParabolic.Space n × ℝ)) (rho : PParabolic.Space n × ℝ → ℝ)
    (M r : ℝ) (J : ℕ) (m K L : ℝ)
    (hM : 0 < M)
    (hMF : ∀ j : ℕ, ∀ z ∈ P, |(F j).toFun z| ≤ M)
    (hnear : ∀ j : ℕ, J ≤ j → ∀ y ∈ P, rho y < r →
      |(F j).toFun y - f (x₀,a)| < ε)
    (hPtime : ∀ y ∈ P, a ≤ y.2)
    (hm : 0 < m)
    (hmin : ∀ y ∈ P, r ≤ rho y →
      m ≤ PParabolic.spatialLength (y.1-x₀)^(p.val/(p.val-1)) + (y.2-a))
    (hK : (2*M + |f (x₀,a)| + 1) / m ≤ K)
    (hL : max K ((n : ℝ) * (K * (p.val/(p.val-1)))^(p.val-1)) ≤ L) :
    ∀ j : ℕ, J ≤ j → ∀ y ∈ P,
      f (x₀,a) - ε -
          (K * PParabolic.spatialLength (y.1-x₀)^(p.val/(p.val-1)) + L*(y.2-a)) ≤
        (F j).toFun y ∧
      (F j).toFun y ≤ f (x₀,a) + ε +
          (K * PParabolic.spatialLength (y.1-x₀)^(p.val/(p.val-1)) + L*(y.2-a)) := by
  intro j hj y hyP
  have htime : 0 ≤ y.2-a := sub_nonneg.mpr (hPtime y hyP)
  have hspace : 0 ≤ PParabolic.spatialLength (y.1-x₀) := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    exact norm_nonneg _
  have hpow : 0 ≤ PParabolic.spatialLength (y.1-x₀)^(p.val/(p.val-1)) :=
    Real.rpow_nonneg hspace _
  have hnumPos : 0 < 2*M + |f (x₀,a)| + 1 := by positivity
  have hKpos : 0 < K := by
    have hdiv : 0 < (2*M + |f (x₀,a)| + 1) / m := div_pos hnumPos hm
    exact lt_of_lt_of_le hdiv hK
  have hLK : K ≤ L := le_trans (le_max_left _ _) hL
  have hLpos : 0 ≤ L := hKpos.le.trans hLK
  have hBpos : 0 ≤ K * PParabolic.spatialLength (y.1-x₀)^(p.val/(p.val-1)) + L*(y.2-a) :=
    add_nonneg (mul_nonneg hKpos.le hpow) (mul_nonneg hLpos htime)
  by_cases hynear : rho y < r
  · have hclose := hnear j hj y hyP hynear
    have habs := abs_lt.mp hclose
    constructor <;> linarith
  · have hyr : r ≤ rho y := le_of_not_gt hynear
    have hQ : m ≤ PParabolic.spatialLength (y.1-x₀)^(p.val/(p.val-1)) + (y.2-a) :=
      hmin y hyP hyr
    have hnumK : 2*M + |f (x₀,a)| + 1 ≤ K*m := (div_le_iff₀ hm).mp hK
    have hKmQ : K*m ≤ K *
        (PParabolic.spatialLength (y.1-x₀)^(p.val/(p.val-1)) + (y.2-a)) :=
      mul_le_mul_of_nonneg_left hQ hKpos.le
    have hKQ_B : K *
        (PParabolic.spatialLength (y.1-x₀)^(p.val/(p.val-1)) + (y.2-a)) ≤
        K * PParabolic.spatialLength (y.1-x₀)^(p.val/(p.val-1)) + L*(y.2-a) := by
      calc
        _ = K * PParabolic.spatialLength (y.1-x₀)^(p.val/(p.val-1)) + K*(y.2-a) := by ring
        _ ≤ K * PParabolic.spatialLength (y.1-x₀)^(p.val/(p.val-1)) + L*(y.2-a) :=
          by nlinarith [mul_le_mul_of_nonneg_right hLK htime]
    have hBlarge : 2*M + |f (x₀,a)| + 1 ≤
        K * PParabolic.spatialLength (y.1-x₀)^(p.val/(p.val-1)) + L*(y.2-a) :=
      hnumK.trans (hKmQ.trans hKQ_B)
    have hMbound := abs_le.mp (hMF j y hyP)
    have habsf := le_abs_self (f (x₀,a))
    have hnegabsf := neg_abs_le (f (x₀,a))
    constructor <;> nlinarith

private theorem source_hpath_add_coe_ae
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (W L : PParabolic.FunctionSpaces.Evolution.HPath D a b) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b)
    (w ell : PParabolic.Space n → ℝ)
    (hW : (W t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] w)
    (hL : (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ell) :
    ((W+L) t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => w x + ell x := by
  have hadd := Lp.coeFn_add (W t) (L t)
  filter_upwards [hadd,hW,hL] with x hadd hW hL
  change ((W t + L t : PParabolic.FunctionSpaces.ValueLp D) x) = _
  rw [hadd]
  change (W t : PParabolic.Space n → ℝ) x + (L t : PParabolic.Space n → ℝ) x = _
  rw [hW,hL]

private theorem source_dd33_smooth_solution_bundle
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a H : ℝ} (hH : 0 < H)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a+H))
    (S : PParabolic.BoxUnionEnergySolution p hD hDb hH F) :
    ∃ ellF : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.Sobolev p hD,
    ∃ L1 Ld1 : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H),
    ∃ eF : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → StrongDual ℝ (PParabolic.MixedGraph p hD),
      MemLp ellF p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
        ((ellF t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => F.toFun (x,t.val)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
        ((ellF t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H),
        (L1 t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => F.toFun (x,t.val)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H),
        (Ld1 t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => (fderiv ℝ F.toFun (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ))) ∧
      MemLp eF p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), ∀ v : PParabolic.MixedGraph p hD,
        eF t v = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t v) ∧
      (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a (a+H) →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), eF t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
            inner ℝ (L1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) *
              deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H))) ∧
      PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySubsolution p hD a (a+H) S.derivative eF
        (fun t x => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (S.correction t) + ellF t).val.snd x) ∧
      PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySupersolution p hD a (a+H) S.derivative eF
        (fun t x => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (S.correction t) + ellF t).val.snd x) := by
  let hProfile := source_smooth_lift_sobolev_profile p hD hDb F
  let ellF := Classical.choose hProfile
  have hProfileSpec := Classical.choose_spec hProfile
  have hmemF := hProfileSpec.1
  have hFval := hProfileSpec.2.1
  have hFgrad := hProfileSpec.2.2
  let hLift := source_smooth_lift_bundle hD hDb F
  let L1 := Classical.choose hLift
  have hLift1 := Classical.choose_spec hLift
  let Ld1 := Classical.choose hLift1
  have hLift2 := Classical.choose_spec hLift1
  let G := Classical.choose hLift2
  have hLiftSpec := Classical.choose_spec hLift2
  have hL1 := hLiftSpec.1
  have hLd1 := hLiftSpec.2.1
  have hG := hLiftSpec.2.2.1
  have hGc := hLiftSpec.2.2.2.1
  have hGnear := hLiftSpec.2.2.2.2
  let hDual := source_smooth_lift_dual_profile p hD hDb F Ld1 hLd1
  let eF := Classical.choose hDual
  have hDualSpec := Classical.choose_spec hDual
  have heF := hDualSpec.1
  have heFval := hDualSpec.2
  have hgradSolution := source_dd2_lifted_gradient_identity p hD hDb hH F S ellF hFgrad
  have henergy := source_dd2_energy_graph_bounds p hD hDb hH F S ellF
    hgradSolution eF heFval
  have hsubSolution := henergy.1
  have hsuperSolution := henergy.2
  have hdistF := source_smooth_lift_distributional_identity
    p hD hDb F L1 hL1 G hG hGc hGnear eF heFval
  exact ⟨ellF,L1,Ld1,eF,hmemF,hFval,hFgrad,hL1,hLd1,heF,heFval,
    hdistF,hsubSolution,hsuperSolution⟩

private theorem source_bottom_barrier_plus_data
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    [hfinite : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)]
    {a H : ℝ} (hH : 0 < H) (x₀ : PParabolic.Space n) (K L c : ℝ)
    (hK : 0 ≤ K)
    (hL : (n : ℝ) * (K * (p.val/(p.val-1)))^(p.val-1) ≤ L) :
    ∃ e : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → StrongDual ℝ (PParabolic.MixedGraph p hD),
    ∃ Uplus : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H),
    ∃ ellPlus : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.Sobolev p hD,
      MemLp e p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) ∧
      MemLp ellPlus p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H),
        (Uplus t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => c + PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L (x,t.val)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
        ((ellPlus t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => c + PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L (x,t.val)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
        ((ellPlus t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ
            (fun y : PParabolic.Space n => K * PParabolic.spatialLength (y-x₀)^(p.val/(p.val-1)))
            x (PParabolic.FunctionSpaces.Internal.basisVec i))) ∧
      (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a (a+H) →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), e t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
            inner ℝ (Uplus (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) *
              deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H))) ∧
      PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySupersolution p hD a (a+H) (fun _ => 0) e
        (fun t x => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (0 : PParabolic.MixedGraph p hD) +
          ellPlus t).val.snd x) := by
  let hProfiles := @source_bottom_barrier_profiles n p D hD hDb hfinite a H x₀ K L c
  let ellPlus := Classical.choose hProfiles
  have hProfiles1 := Classical.choose_spec hProfiles
  let ellMinus := Classical.choose hProfiles1
  have hProfiles2 := Classical.choose_spec hProfiles1
  have hmemEllPlus := hProfiles2.1
  have hmemEllMinus := hProfiles2.2.1
  have hmemPlus := hProfiles2.2.2.1
  have hEllPlusVal := hProfiles2.2.2.2.2.1
  have hEllPlusGrad := hProfiles2.2.2.2.2.2.2.1
  have hEllMinusGrad := hProfiles2.2.2.2.2.2.2.2
  have hab : a < a+H := lt_add_of_pos_right a hH
  let hSigned := PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.bottom_barrier_graph_signed p hD hn hDb hab x₀ K L hK hL
  let U := Classical.choose hSigned
  have hSigned1 := Classical.choose_spec hSigned
  let e := Classical.choose hSigned1
  have hSigned2 := Classical.choose_spec hSigned1
  let q := Classical.choose hSigned2
  have hSigned3 := Classical.choose_spec hSigned2
  have hU := hSigned3.1
  have he := hSigned3.2.1
  have hev := hSigned3.2.2.1
  have hq := hSigned3.2.2.2.2.1
  have hgraph := hSigned3.2.2.2.2.2.1
  have hgraphNeg := hSigned3.2.2.2.2.2.2
  let hPaths := @source_bottom_barrier_paths n p D hD hDb hfinite a H hH x₀ K L c
      e U hU hev hmemPlus hProfiles2.2.2.2.1
  let Uplus := Classical.choose hPaths
  have hPaths1 := Classical.choose_spec hPaths
  let Uminus := Classical.choose hPaths1
  have hPaths2 := Classical.choose_spec hPaths1
  have hUplus := hPaths2.1
  have hdistPlus := hPaths2.2.2.1
  have hbarEnergy := source_bottom_barrier_graph_energy p hD hH x₀ K
    e q he hq hgraph hgraphNeg ellPlus ellMinus hEllPlusGrad hEllMinusGrad
  exact ⟨e,Uplus,ellPlus,he,hmemEllPlus,hUplus,hEllPlusVal,hEllPlusGrad,
    hdistPlus,hbarEnergy.1⟩

private theorem source_bottom_barrier_minus_data
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    [hfinite : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)]
    {a H : ℝ} (hH : 0 < H) (x₀ : PParabolic.Space n) (K L c : ℝ)
    (hK : 0 ≤ K)
    (hL : (n : ℝ) * (K * (p.val/(p.val-1)))^(p.val-1) ≤ L) :
    ∃ e : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → StrongDual ℝ (PParabolic.MixedGraph p hD),
    ∃ Uminus : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H),
    ∃ ellMinus : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.Sobolev p hD,
      MemLp e p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) ∧
      MemLp ellMinus p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H),
        (Uminus t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => c - PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L (x,t.val)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
        ((ellMinus t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => c - PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L (x,t.val)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
        ((ellMinus t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => -PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ
            (fun y : PParabolic.Space n => K * PParabolic.spatialLength (y-x₀)^(p.val/(p.val-1)))
            x (PParabolic.FunctionSpaces.Internal.basisVec i))) ∧
      (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a (a+H) →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), (-e t) v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
            inner ℝ (Uminus (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) *
              deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H))) ∧
      PParabolic.Comparison.Internal.Resolutivity.Dirichlet.GraphEnergySubsolution p hD a (a+H) (fun _ => 0) (fun t => -e t)
        (fun t x => (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (0 : PParabolic.MixedGraph p hD) +
          ellMinus t).val.snd x) := by
  let hProfiles := @source_bottom_barrier_profiles n p D hD hDb hfinite a H x₀ K L c
  let ellPlus := Classical.choose hProfiles
  have hProfiles1 := Classical.choose_spec hProfiles
  let ellMinus := Classical.choose hProfiles1
  have hProfiles2 := Classical.choose_spec hProfiles1
  have hmemEllMinus := hProfiles2.2.1
  have hmemMinus := hProfiles2.2.2.2.1
  have hEllMinusVal := hProfiles2.2.2.2.2.2.1
  have hEllPlusGrad := hProfiles2.2.2.2.2.2.2.1
  have hEllMinusGrad := hProfiles2.2.2.2.2.2.2.2
  have hab : a < a+H := lt_add_of_pos_right a hH
  let hSigned := PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.bottom_barrier_graph_signed p hD hn hDb hab x₀ K L hK hL
  let U := Classical.choose hSigned
  have hSigned1 := Classical.choose_spec hSigned
  let e := Classical.choose hSigned1
  have hSigned2 := Classical.choose_spec hSigned1
  let q := Classical.choose hSigned2
  have hSigned3 := Classical.choose_spec hSigned2
  have hU := hSigned3.1
  have he := hSigned3.2.1
  have hev := hSigned3.2.2.1
  have hq := hSigned3.2.2.2.2.1
  have hgraph := hSigned3.2.2.2.2.2.1
  have hgraphNeg := hSigned3.2.2.2.2.2.2
  let hPaths := @source_bottom_barrier_paths n p D hD hDb hfinite a H hH x₀ K L c
      e U hU hev hProfiles2.2.2.1 hmemMinus
  let Uplus := Classical.choose hPaths
  have hPaths1 := Classical.choose_spec hPaths
  let Uminus := Classical.choose hPaths1
  have hPaths2 := Classical.choose_spec hPaths1
  have hUminus := hPaths2.2.1
  have hdistMinus := hPaths2.2.2.2
  have hbarEnergy := source_bottom_barrier_graph_energy p hD hH x₀ K
    e q he hq hgraph hgraphNeg ellPlus ellMinus hEllPlusGrad hEllMinusGrad
  exact ⟨e,Uminus,ellMinus,he,hmemEllMinus,hUminus,hEllMinusVal,hEllMinusGrad,
    hdistMinus,hbarEnergy.2⟩

private theorem source_dd33_bottom_upper_at_index
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a H : ℝ} (hH : 0 < H)
    (f : PParabolic.Space n × ℝ → ℝ) (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (a+H))
    (S : ∀ j : ℕ, PParabolic.BoxUnionEnergySolution p hD hDb hH (F j))
    (x₀ : PParabolic.Space n) (ε : ℝ) (hε : 0 < ε)
    (P : Set (PParabolic.Space n × ℝ)) (rho : PParabolic.Space n × ℝ → ℝ)
    (hPbottom : ∀ x ∈ closure D, (x,a) ∈ P)
    (hPboundary : ∀ x ∈ frontier D, ∀ t ∈ Icc a (a+H), (x,t) ∈ P)
    (hPtime : ∀ y ∈ P, a ≤ y.2)
    (M r : ℝ) (J : ℕ) (m K L : ℝ)
    (hM : 0 < M)
    (hMF : ∀ j : ℕ, ∀ z ∈ P, |(F j).toFun z| ≤ M)
    (hnear : ∀ j : ℕ, J ≤ j → ∀ y ∈ P, rho y < r →
      |(F j).toFun y - f (x₀,a)| < ε)
    (hm : 0 < m)
    (hmin : ∀ y ∈ P, r ≤ rho y →
      m ≤ PParabolic.spatialLength (y.1-x₀)^(p.val/(p.val-1)) + (y.2-a))
    (hK : (2*M + |f (x₀,a)| + 1) / m ≤ K)
    (hL : max K ((n : ℝ) * (K * (p.val/(p.val-1)))^(p.val-1)) ≤ L)
    (j : ℕ) (hj : J ≤ j) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      (S j).path (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x + (F j).toFun (x,t.val) ≤
        f (x₀,a) + ε + (K * PParabolic.spatialLength (x-x₀)^(p.val/(p.val-1)) + L*(t.val-a)) := by
  have hab : a < a+H := lt_add_of_pos_right a hH
  have hfinite : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := by
    dsimp [PParabolic.FunctionSpaces.spatialMeasure]
    exact isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hOrder := source_dd33_bottom_boundary_order p f F x₀ ε hε P rho M r J m K L
    hM hMF hnear hPtime hm hmin hK hL j hj
  have hnumPos : 0 < 2*M + |f (x₀,a)| + 1 := by positivity
  have hKpos : 0 < K := lt_of_lt_of_le (div_pos hnumPos hm) hK
  have hLflux : (n : ℝ) * (K*(p.val/(p.val-1)))^(p.val-1) ≤ L :=
    le_trans (le_max_right _ _) hL
  obtain ⟨ellF,L1,Ld1,eF,hmemF,hFval,hFgrad,hL1,hLd1,heF,heFval,hdistF,
      hsubSolution,hsuperSolution⟩ :=
    source_dd33_smooth_solution_bundle p hD hDb hH (F j) (S j)
  obtain ⟨e,Uplus,ellPlus,he,hellPlusMem,hUplus,hEllPlusVal,hDistPlus,hbarSuper⟩ :=
    @source_bottom_barrier_plus_data n hn p D hD hDb hfinite a H hH x₀ K L
      (f (x₀,a)+ε) hKpos.le hLflux
  let zeroPath : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H) := ⟨fun _ => 0, continuous_const⟩
  let zeroGraph : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.MixedGraph p hD := fun _ => 0
  let zeroDual : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → StrongDual ℝ (PParabolic.MixedGraph p hD) := fun _ => 0
  have hzeroPath : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H),
      (zeroPath t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => 0 := by
    intro t
    change ((0 : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => 0
    exact Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)
  have hzeroDualMem : MemLp zeroDual p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) := MemLp.zero
  have hzeroGraphMem : MemLp zeroGraph p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) := MemLp.zero
  have hzeroDualDist : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a (a+H) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), zeroDual t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), inner ℝ (zeroPath (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) := by
    intro v φ _ _ _
    simp [zeroDual,zeroPath]
  have hzeroWv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (zeroGraph t) = zeroPath.interior t := by
    filter_upwards with t
    change PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (0 : PParabolic.MixedGraph p hD) =
      (0 : PParabolic.FunctionSpaces.ValueLp D)
    simp
  have hbarrierCont : Continuous
      (fun z : PParabolic.Space n × ℝ => PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L z) :=
    (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x₀ a K L).continuous
  let Fplus : PParabolic.Space n × ℝ → ℝ := fun z => f (x₀,a) + ε +
    PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L z
  have hFplusCont : Continuous Fplus := by
    dsimp [Fplus]
    exact (continuous_const.add continuous_const).add hbarrierCont
  have hFjCont : ContinuousOn (F j).toFun (closure D ×ˢ Icc a (a+H)) :=
    ((F j).smooth.continuousOn).mono (fun z hz => (F j).contains hz)
  have hFv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
      ((ellF t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => (F j).toFun (x,t.val) := by
    filter_upwards with t
    exact hFval t
  have hFplusV : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
      ((ellPlus t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => Fplus (x,t.val) := by
    filter_upwards with t
    exact hEllPlusVal t
  have hboundary : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H), ∀ x ∈ frontier D,
      (F j).toFun (x,t.val) ≤ Fplus (x,t.val) := by
    intro t x hx
    exact (hOrder (x,t.val) (hPboundary x hx t.val t.property)).2
  have hab0 : a < a+H := hab
  let t₀ : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H) := PParabolic.FunctionSpaces.Evolution.initialTime hab0
  have ht₀ : t₀ = (⟨a,le_rfl,le_add_of_nonneg_right hH.le⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H)) := by
    apply Subtype.ext
    rfl
  have hsolutionZero : (S j).path t₀ = 0 := by
    rw [ht₀]
    exact (S j).initialZero
  have hsolutionZeroAE : ((S j).path t₀ : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun _ => 0 := by
    rw [hsolutionZero]
    exact Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)
  have hLinitial : (L1 t₀ : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => (F j).toFun (x,a) := by
    have htval : t₀.val = a := by simp [t₀]
    filter_upwards [hL1 t₀] with x hx
    simpa only [htval] using hx
  have hsolutionInitial := source_hpath_add_coe_ae (S j).path L1 t₀
    (fun _ => 0) (fun x => (F j).toFun (x,a)) hsolutionZeroAE hLinitial
  have hbarInitial := source_hpath_add_coe_ae zeroPath Uplus t₀
    (fun _ => 0) (fun x => f (x₀,a) + ε +
      PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L (x,a))
    (hzeroPath t₀) (hUplus t₀)
  have hinit : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      ((S j).path + L1) t₀ x ≤ (zeroPath + Uplus) t₀ x := by
    filter_upwards [hsolutionInitial,hbarInitial,ae_restrict_mem hD.measurableSet]
      with x hsol hbar hx
    have hpoint := (hOrder (x,a) (hPbottom x (subset_closure hx))).2
    rw [hsol,hbar]
    simpa [ht₀, zero_add, PParabolic.Equation.Internal.Comparison.bottomPowerBarrier] using hpoint
  have hsolutionAdd : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H),
      (((S j).path + L1) t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => (S j).path t x + (F j).toFun (x,t.val) := by
    intro t
    exact source_hpath_add_coe_ae (S j).path L1 t
      (fun x => (S j).path t x) (fun x => (F j).toFun (x,t.val))
      (Eventually.of_forall fun _ => rfl) (hL1 t)
  have hbarAdd : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H),
      ((zeroPath + Uplus) t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => f (x₀,a) + ε + PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L (x,t.val) := by
    intro t
    have h := source_hpath_add_coe_ae zeroPath Uplus t (fun _ => 0)
      (fun x => f (x₀,a) + ε + PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L (x,t.val))
      (hzeroPath t) (hUplus t)
    simpa [zero_add] using h
  have hpathDist : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a (a+H) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), (S j).derivative t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
          inner ℝ ((S j).path (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) *
            deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) := by
    intro v φ hφ hcφ hts
    have h := (S j).pathDerivative.test v φ hφ hcφ hts
    change (∫ τ : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
      inner ℝ ((S j).path (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) *
        deriv φ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) =
      -(∫ τ : PParabolic.FunctionSpaces.Evolution.Time a (a+H), (S j).derivative τ v * φ τ.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) at h
    rw [h]
    ring
  have hcomp := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_barrier_lift_comparison p hD hn hDb hab
    (S j).correction zeroGraph (S j).correctionMemLp hzeroGraphMem
    ellF ellPlus hmemF hellPlusMem
    (F j).toFun Fplus hFjCont hFplusCont.continuousOn hFv hFplusV
    (S j).path zeroPath L1 Uplus (S j).pathRep hzeroWv hL1 hUplus
    (S j).derivative eF zeroDual e
    (S j).derivativeMemLp heF hzeroDualMem he
    hpathDist hdistF hzeroDualDist hbarSuper.1
    hboundary hsubSolution hbarSuper.2 hinit
  filter_upwards [hcomp.2] with t ht
  filter_upwards [hsolutionAdd (PParabolic.FunctionSpaces.Evolution.Time.toClosed t),hbarAdd (PParabolic.FunctionSpaces.Evolution.Time.toClosed t),ht] with x hsol hbar hpoint
  rw [hsol,hbar] at hpoint
  simpa [zero_add, PParabolic.Equation.Internal.Comparison.bottomPowerBarrier] using hpoint

private theorem source_dd33_bottom_lower_at_index
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a H : ℝ} (hH : 0 < H)
    (f : PParabolic.Space n × ℝ → ℝ) (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (a+H))
    (S : ∀ j : ℕ, PParabolic.BoxUnionEnergySolution p hD hDb hH (F j))
    (x₀ : PParabolic.Space n) (ε : ℝ) (hε : 0 < ε)
    (P : Set (PParabolic.Space n × ℝ)) (rho : PParabolic.Space n × ℝ → ℝ)
    (hPbottom : ∀ x ∈ closure D, (x,a) ∈ P)
    (hPboundary : ∀ x ∈ frontier D, ∀ t ∈ Icc a (a+H), (x,t) ∈ P)
    (hPtime : ∀ y ∈ P, a ≤ y.2)
    (M r : ℝ) (J : ℕ) (m K L : ℝ)
    (hM : 0 < M)
    (hMF : ∀ j : ℕ, ∀ z ∈ P, |(F j).toFun z| ≤ M)
    (hnear : ∀ j : ℕ, J ≤ j → ∀ y ∈ P, rho y < r →
      |(F j).toFun y - f (x₀,a)| < ε)
    (hm : 0 < m)
    (hmin : ∀ y ∈ P, r ≤ rho y →
      m ≤ PParabolic.spatialLength (y.1-x₀)^(p.val/(p.val-1)) + (y.2-a))
    (hK : (2*M + |f (x₀,a)| + 1) / m ≤ K)
    (hL : max K ((n : ℝ) * (K * (p.val/(p.val-1)))^(p.val-1)) ≤ L)
    (j : ℕ) (hj : J ≤ j) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      f (x₀,a) - ε - (K * PParabolic.spatialLength (x-x₀)^(p.val/(p.val-1)) + L*(t.val-a)) ≤
        (S j).path (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x + (F j).toFun (x,t.val) := by
  have hab : a < a+H := lt_add_of_pos_right a hH
  have hfinite : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := by
    dsimp [PParabolic.FunctionSpaces.spatialMeasure]
    exact isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hOrder := source_dd33_bottom_boundary_order p f F x₀ ε hε P rho M r J m K L
    hM hMF hnear hPtime hm hmin hK hL j hj
  have hnumPos : 0 < 2*M + |f (x₀,a)| + 1 := by positivity
  have hKpos : 0 < K := lt_of_lt_of_le (div_pos hnumPos hm) hK
  have hLflux : (n : ℝ) * (K*(p.val/(p.val-1)))^(p.val-1) ≤ L :=
    le_trans (le_max_right _ _) hL
  obtain ⟨ellF,L1,Ld1,eF,hmemF,hFval,hFgrad,hL1,hLd1,heF,heFval,hdistF,
      hsubSolution,hsuperSolution⟩ :=
    source_dd33_smooth_solution_bundle p hD hDb hH (F j) (S j)
  obtain ⟨e,Uminus,ellMinus,he,hellMinusMem,hUminus,hEllMinusVal,hDistMinus,hbarSub⟩ :=
    @source_bottom_barrier_minus_data n hn p D hD hDb hfinite a H hH x₀ K L
      (f (x₀,a)-ε) hKpos.le hLflux
  let zeroPath : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H) := ⟨fun _ => 0, continuous_const⟩
  let zeroGraph : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.MixedGraph p hD := fun _ => 0
  let zeroDual : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → StrongDual ℝ (PParabolic.MixedGraph p hD) := fun _ => 0
  have hzeroPath : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H),
      (zeroPath t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => 0 := by
    intro t
    change ((0 : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => 0
    exact Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)
  have hzeroDualMem : MemLp zeroDual p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) := MemLp.zero
  have hzeroGraphMem : MemLp zeroGraph p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) := MemLp.zero
  have hzeroDualDist : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a (a+H) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), zeroDual t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), inner ℝ (zeroPath (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) := by
    intro v φ _ _ _
    simp [zeroDual,zeroPath]
  have hzeroWv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (zeroGraph t) = zeroPath.interior t := by
    filter_upwards with t
    change PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (0 : PParabolic.MixedGraph p hD) =
      (0 : PParabolic.FunctionSpaces.ValueLp D)
    simp
  have hbarrierCont : Continuous
      (fun z : PParabolic.Space n × ℝ => PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L z) :=
    (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x₀ a K L).continuous
  let Fminus : PParabolic.Space n × ℝ → ℝ := fun z => f (x₀,a) - ε -
    PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L z
  have hFminusCont : Continuous Fminus := by
    dsimp [Fminus]
    exact continuous_const.sub hbarrierCont
  have hFjCont : ContinuousOn (F j).toFun (closure D ×ˢ Icc a (a+H)) :=
    ((F j).smooth.continuousOn).mono (fun z hz => (F j).contains hz)
  have hFv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
      ((ellF t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => (F j).toFun (x,t.val) := by
    filter_upwards with t
    exact hFval t
  have hFminusV : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
      ((ellMinus t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => Fminus (x,t.val) := by
    filter_upwards with t
    exact hEllMinusVal t
  have hboundary : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H), ∀ x ∈ frontier D,
      Fminus (x,t.val) ≤ (F j).toFun (x,t.val) := by
    intro t x hx
    exact (hOrder (x,t.val) (hPboundary x hx t.val t.property)).1
  have ht0 : PParabolic.FunctionSpaces.Evolution.initialTime hab = (⟨a,le_rfl,le_add_of_nonneg_right hH.le⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H)) := by
    apply Subtype.ext
    rfl
  let t₀ : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H) := PParabolic.FunctionSpaces.Evolution.initialTime hab
  have hsolutionZero : (S j).path t₀ = 0 := by
    rw [show t₀ = PParabolic.FunctionSpaces.Evolution.initialTime hab from rfl, ht0]
    exact (S j).initialZero
  have hsolutionZeroAE : ((S j).path t₀ : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun _ => 0 := by
    rw [hsolutionZero]
    exact Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)
  have hLinitial : (L1 t₀ : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => (F j).toFun (x,a) := by
    have htval : t₀.val = a := by simp [t₀]
    filter_upwards [hL1 t₀] with x hx
    simpa only [htval] using hx
  have hsolutionInitial := source_hpath_add_coe_ae (S j).path L1 t₀
    (fun _ => 0) (fun x => (F j).toFun (x,a)) hsolutionZeroAE hLinitial
  have hbarInitial := source_hpath_add_coe_ae zeroPath Uminus t₀
    (fun _ => 0) (fun x => f (x₀,a) - ε -
      PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L (x,a))
    (hzeroPath t₀) (hUminus t₀)
  have hinit : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      (zeroPath + Uminus) t₀ x ≤ ((S j).path + L1) t₀ x := by
    filter_upwards [hbarInitial,hsolutionInitial,ae_restrict_mem hD.measurableSet]
      with x hbar hsol hx
    have hpoint := (hOrder (x,a) (hPbottom x (subset_closure hx))).1
    rw [hbar,hsol]
    simpa [ht0, zero_add, PParabolic.Equation.Internal.Comparison.bottomPowerBarrier] using hpoint
  have hsolutionAdd : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H),
      (((S j).path + L1) t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => (S j).path t x + (F j).toFun (x,t.val) := by
    intro t
    exact source_hpath_add_coe_ae (S j).path L1 t
      (fun x => (S j).path t x) (fun x => (F j).toFun (x,t.val))
      (Eventually.of_forall fun _ => rfl) (hL1 t)
  have hbarAdd : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H),
      ((zeroPath + Uminus) t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => f (x₀,a) - ε - PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L (x,t.val) := by
    intro t
    have h := source_hpath_add_coe_ae zeroPath Uminus t (fun _ => 0)
      (fun x => f (x₀,a) - ε - PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L (x,t.val))
      (hzeroPath t) (hUminus t)
    simpa [zero_add] using h
  have hpathDist : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a (a+H) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H), (S j).derivative t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
          inner ℝ ((S j).path (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) *
            deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) := by
    intro v φ hφ hcφ hts
    have h := (S j).pathDerivative.test v φ hφ hcφ hts
    change (∫ τ : PParabolic.FunctionSpaces.Evolution.Time a (a+H),
      inner ℝ ((S j).path (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) *
        deriv φ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) =
      -(∫ τ : PParabolic.FunctionSpaces.Evolution.Time a (a+H), (S j).derivative τ v * φ τ.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) at h
    rw [h]
    ring
  have hcomp := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_barrier_lift_comparison p hD hn hDb hab
    zeroGraph (S j).correction hzeroGraphMem (S j).correctionMemLp
    ellMinus ellF hellMinusMem hmemF
    Fminus (F j).toFun hFminusCont.continuousOn hFjCont hFminusV hFv
    zeroPath (S j).path Uminus L1 hzeroWv (S j).pathRep hUminus hL1
    zeroDual (fun t => -e t) (S j).derivative eF
    hzeroDualMem he.neg (S j).derivativeMemLp heF
    hzeroDualDist hbarSub.1 hpathDist hdistF
    hboundary hbarSub.2 hsuperSolution hinit
  filter_upwards [hcomp.2] with t ht
  filter_upwards [hbarAdd (PParabolic.FunctionSpaces.Evolution.Time.toClosed t),hsolutionAdd (PParabolic.FunctionSpaces.Evolution.Time.toClosed t),ht] with x hbar hsol hpoint
  rw [hbar,hsol] at hpoint
  simpa [zero_add, PParabolic.Equation.Internal.Comparison.bottomPowerBarrier] using hpoint

private theorem source_dd33_bottom_sandwich_at_index
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a H : ℝ} (hH : 0 < H)
    (f : PParabolic.Space n × ℝ → ℝ) (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (a+H))
    (S : ∀ j : ℕ, PParabolic.BoxUnionEnergySolution p hD hDb hH (F j))
    (x₀ : PParabolic.Space n) (ε : ℝ) (hε : 0 < ε)
    (P : Set (PParabolic.Space n × ℝ)) (rho : PParabolic.Space n × ℝ → ℝ)
    (hPbottom : ∀ x ∈ closure D, (x,a) ∈ P)
    (hPboundary : ∀ x ∈ frontier D, ∀ t ∈ Icc a (a+H), (x,t) ∈ P)
    (hPtime : ∀ y ∈ P, a ≤ y.2)
    (M r : ℝ) (J : ℕ) (m K L : ℝ)
    (hM : 0 < M)
    (hMF : ∀ j : ℕ, ∀ z ∈ P, |(F j).toFun z| ≤ M)
    (hnear : ∀ j : ℕ, J ≤ j → ∀ y ∈ P, rho y < r →
      |(F j).toFun y - f (x₀,a)| < ε)
    (hm : 0 < m)
    (hmin : ∀ y ∈ P, r ≤ rho y →
      m ≤ PParabolic.spatialLength (y.1-x₀)^(p.val/(p.val-1)) + (y.2-a))
    (hK : (2*M + |f (x₀,a)| + 1) / m ≤ K)
    (hL : max K ((n : ℝ) * (K * (p.val/(p.val-1)))^(p.val-1)) ≤ L)
    (j : ℕ) (hj : J ≤ j) :
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      f (x₀,a) - ε - (K * PParabolic.spatialLength (x-x₀)^(p.val/(p.val-1)) + L*(t.val-a)) ≤
        (S j).path (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x + (F j).toFun (x,t.val)) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      (S j).path (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x + (F j).toFun (x,t.val) ≤
        f (x₀,a) + ε + (K * PParabolic.spatialLength (x-x₀)^(p.val/(p.val-1)) + L*(t.val-a))) := by
  exact ⟨source_dd33_bottom_lower_at_index hn p hD hDb hH f F S x₀ ε hε P rho
      hPbottom hPboundary hPtime M r J m K L hM hMF hnear hm hmin hK hL j hj,
    source_dd33_bottom_upper_at_index hn p hD hDb hH f F S x₀ ε hε P rho
      hPbottom hPboundary hPtime M r J m K L hM hMF hnear hm hmin hK hL j hj⟩

private theorem source_dd33_bottom_parameters
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hDne : D.Nonempty)
    {a H : ℝ} (hH : 0 < H)
    (f : PParabolic.Space n × ℝ → ℝ) (hf : ContinuousOn f
      ((closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (a + H))))
    (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (a + H))
    (hconv : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ∀ z ∈ (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (a + H)),
        |(F j).toFun z - f z| < ε)
    (S : ∀ j : ℕ, PParabolic.BoxUnionEnergySolution p hD hDb hH (F j))
    (x₀ : PParabolic.Space n) (hx₀ : x₀ ∈ closure D) (ε : ℝ) (hε : 0 < ε) :
    let P : Set (PParabolic.Space n × ℝ) :=
      (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (a + H))
    let rho : PParabolic.Space n × ℝ → ℝ := fun y =>
      Real.sqrt (PParabolic.spatialLength (y.1 - x₀) ^ 2 + (y.2 - a) ^ 2)
    let Q : PParabolic.Space n × ℝ → ℝ := fun y =>
      PParabolic.spatialLength (y.1 - x₀) ^ (p.val / (p.val - 1)) + (y.2 - a)
    ∃ M r : ℝ, ∃ J : ℕ, ∃ m K L : ℝ, ∃ yₘ : PParabolic.Space n × ℝ,
      0 < M ∧
      (∀ j : ℕ, ∀ z ∈ P, |(F j).toFun z| ≤ M) ∧
      (∀ j : ℕ, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        |(S j).path t x + (F j).toFun (x,t.val)| ≤ M) ∧
      0 < r ∧
      IsCompact {y : PParabolic.Space n × ℝ | y ∈ P ∧ r ≤ rho y} ∧
      (∀ y ∈ P, rho y < r → |f y - f (x₀,a)| < ε / 2) ∧
      (∀ j : ℕ, J ≤ j → ∀ y ∈ P, |(F j).toFun y - f y| < ε / 2) ∧
      (∀ j : ℕ, J ≤ j → ∀ y ∈ P, rho y < r → |(F j).toFun y - f (x₀,a)| < ε) ∧
      0 < m ∧ yₘ ∈ P ∧ r ≤ rho yₘ ∧ Q yₘ = m ∧
      (∀ y ∈ P, r ≤ rho y → m ≤ Q y) ∧
      K ≥ (2 * M + |f (x₀,a)| + 1) / m ∧
      L ≥ max K ((n : ℝ) * (K * (p.val / (p.val - 1))) ^ (p.val - 1)) := by
  dsimp
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (a + H))
  let rho : PParabolic.Space n × ℝ → ℝ := fun y =>
    Real.sqrt (PParabolic.spatialLength (y.1 - x₀) ^ 2 + (y.2 - a) ^ 2)
  let Q : PParabolic.Space n × ℝ → ℝ := fun y =>
    PParabolic.spatialLength (y.1 - x₀) ^ (p.val / (p.val - 1)) + (y.2 - a)
  obtain ⟨M,hMpos,hMF,hMS,hlocal⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd33_lift_boundary_bounds hn p hD hDb hH f hf F hconv S
  have hζP : (x₀,a) ∈ P := Or.inl ⟨hx₀, by simp⟩
  obtain ⟨r₀,hr₀,J,hfnear,hconvLate,hFnear⟩ := hlocal (x₀,a) hζP ε hε
  let r : ℝ := min r₀ (H / 2)
  have hr : 0 < r := lt_min hr₀ (half_pos hH)
  have hrle₀ : r ≤ r₀ := min_le_left _ _
  have hrleH : r ≤ H / 2 := min_le_right _ _
  have hfront : IsCompact (frontier D) :=
    hDb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hPcompact : IsCompact P := by
    dsimp [P]
    exact (hDb.isCompact_closure.prod isCompact_singleton).union
      (hfront.prod isCompact_Icc)
  have hrhoCont : Continuous rho := by
    have hrad : Continuous (fun y : PParabolic.Space n × ℝ =>
        PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a 1 1 y) :=
      (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x₀ a 1 1).continuous
    have hsp : Continuous (fun y : PParabolic.Space n × ℝ => PParabolic.spatialLength (y.1 - x₀)) := by
      have heq : (fun y : PParabolic.Space n × ℝ => PParabolic.spatialLength (y.1 - x₀)) =
          fun y => ‖PParabolic.HilbertVec.ofVec (y.1 - x₀)‖ := by
        funext y
        exact PParabolic.Analysis.spatialLength_eq_norm _
      rw [heq]
      exact continuous_norm.comp
        ((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_fst.sub continuous_const))
    have hradicand : Continuous (fun y : PParabolic.Space n × ℝ =>
        PParabolic.spatialLength (y.1 - x₀) ^ 2 + (y.2 - a) ^ 2) :=
      (hsp.pow 2).add ((continuous_snd.sub continuous_const).pow 2)
    change Continuous (fun y : PParabolic.Space n × ℝ =>
      Real.sqrt (PParabolic.spatialLength (y.1 - x₀) ^ 2 + (y.2 - a) ^ 2))
    exact Real.continuous_sqrt.comp hradicand
  have hQcont : Continuous Q := by
    have hrad : Continuous (fun y : PParabolic.Space n × ℝ =>
        PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a 1 1 y) :=
      (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x₀ a 1 1).continuous
    have heq : Q = fun y => PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a 1 1 y := by
      funext y
      simp [Q, PParabolic.Equation.Internal.Comparison.bottomPowerBarrier]
    rw [heq]
    exact hrad
  let C : Set (PParabolic.Space n × ℝ) := {y | y ∈ P ∧ r ≤ rho y}
  have hCclosed : IsClosed C := by
    change IsClosed (P ∩ {y | r ≤ rho y})
    exact hPcompact.isClosed.inter (isClosed_le continuous_const hrhoCont)
  have hCcompact : IsCompact C :=
    hPcompact.of_isClosed_subset hCclosed (by intro y hy; exact hy.1)
  have hfrontne : (frontier D).Nonempty :=
    PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_frontier_nonempty_of_bounded_open hn hDb hDne
  obtain ⟨xB,hxB⟩ := hfrontne
  let yB : PParabolic.Space n × ℝ := (xB,a+H)
  have hyBP : yB ∈ P := by
    exact Or.inr ⟨hxB, ⟨le_add_of_nonneg_right hH.le, le_rfl⟩⟩
  have hyBrho : r ≤ rho yB := by
    have hsq : H ^ 2 ≤ PParabolic.spatialLength (xB - x₀) ^ 2 + ((a + H) - a) ^ 2 := by
      nlinarith [sq_nonneg (PParabolic.spatialLength (xB - x₀))]
    have hroot : H ≤ Real.sqrt
        (PParabolic.spatialLength (xB - x₀) ^ 2 + ((a + H) - a) ^ 2) := by
      calc
        H = Real.sqrt (H ^ 2) := by
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hH.le]
        _ ≤ Real.sqrt (PParabolic.spatialLength (xB - x₀) ^ 2 + ((a + H) - a) ^ 2) :=
          Real.sqrt_le_sqrt hsq
    dsimp [rho, yB]
    linarith
  have hCne : C.Nonempty := ⟨yB, ⟨hyBP, hyBrho⟩⟩
  have hQpos : ∀ y ∈ C, 0 < Q y := by
    intro y hyC
    have hyP := hyC.1
    have ht : a ≤ y.2 := by
      rcases hyP with ⟨_,ht⟩ | ⟨_,ht⟩
      · simp_all
      · exact ht.1
    have hspaceNonneg : 0 ≤ PParabolic.spatialLength (y.1 - x₀) := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      exact norm_nonneg _
    by_cases hta : y.2 = a
    · have hspacePos : 0 < PParabolic.spatialLength (y.1 - x₀) := by
        by_contra hnot
        have hzero : PParabolic.spatialLength (y.1 - x₀) = 0 :=
          le_antisymm (le_of_not_gt hnot) hspaceNonneg
        have hvec : PParabolic.HilbertVec.ofVec (y.1 - x₀) = 0 := by
          apply norm_eq_zero.mp
          simpa [PParabolic.Analysis.spatialLength_eq_norm] using hzero
        have hcoord : y.1 = x₀ := by
          funext i
          have hi := congrFun (congrArg PParabolic.HilbertVec.toVec hvec) i
          simp [PParabolic.HilbertVec.toVec] at hi
          exact sub_eq_zero.mp hi
        have hrhozero : rho y = 0 := by
          simp [rho, hcoord, hta, PParabolic.Analysis.spatialLength_eq_norm]
        linarith [hr, hyC.2]
      have hpow : 0 < PParabolic.spatialLength (y.1 - x₀) ^ (p.val / (p.val - 1)) :=
        Real.rpow_pos_of_pos hspacePos _
      simpa [Q, hta] using hpow
    · have htimePos : 0 < y.2 - a :=
        sub_pos.mpr (lt_of_le_of_ne ht (Ne.symm hta))
      exact add_pos_of_nonneg_of_pos
        (Real.rpow_nonneg hspaceNonneg _) htimePos
  obtain ⟨yₘ,hyₘC,hmin⟩ :=
    hCcompact.exists_isMinOn hCne (f := Q) hQcont.continuousOn
  let m : ℝ := Q yₘ
  have hmpos : 0 < m := by
    dsimp [m]
    exact hQpos yₘ hyₘC
  have hmmin : ∀ y ∈ P, r ≤ rho y → m ≤ Q y := by
    intro y hyP hyr
    have hmin' : ∀ y ∈ C, Q yₘ ≤ Q y := by
      simpa [IsMinOn, IsMinFilter] using hmin
    exact hmin' y ⟨hyP,hyr⟩
  let K : ℝ := (2 * M + |f (x₀,a)| + 1) / m
  let L : ℝ := max K ((n : ℝ) * (K * (p.val / (p.val - 1))) ^ (p.val - 1))
  refine ⟨M,r,J,m,K,L,yₘ,hMpos,hMF,hMS,hr,hCcompact,?_,hconvLate,?_,
    hmpos,hyₘC.1,hyₘC.2,?_,hmmin,?_,?_⟩
  · intro y hyP hyr
    simpa [rho] using hfnear y hyP (lt_of_lt_of_le hyr hrle₀)
  · intro j hj y hyP hyr
    simpa [rho] using hFnear j hj y hyP (lt_of_lt_of_le hyr hrle₀)
  · rfl
  · dsimp [K]
    exact le_of_eq rfl
  · exact le_of_eq rfl

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd33_bottom_barrier_sandwich
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hDne : D.Nonempty)
    {a H : ℝ} (hH : 0 < H)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hf : ContinuousOn f
      ((closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (a+H))))
    (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (a+H))
    (hconv : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ∀ z ∈ (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (a+H)),
        |(F j).toFun z - f z| < ε)
    (S : ∀ j : ℕ, PParabolic.BoxUnionEnergySolution p hD hDb hH (F j))
    (x₀ : PParabolic.Space n) (hx₀ : x₀ ∈ closure D) (ε : ℝ) (hε : 0 < ε) :
    let P : Set (PParabolic.Space n × ℝ) :=
      (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (a+H))
    let rho : PParabolic.Space n × ℝ → ℝ := fun y =>
      Real.sqrt (PParabolic.spatialLength (y.1-x₀)^2 + (y.2-a)^2)
    let Q : PParabolic.Space n × ℝ → ℝ := fun y =>
      PParabolic.spatialLength (y.1-x₀)^(p.val/(p.val-1)) + (y.2-a)
    ∃ M r : ℝ, ∃ J : ℕ, ∃ m K L : ℝ, ∃ yₘ : PParabolic.Space n × ℝ,
      0 < M ∧
      (∀ j : ℕ, ∀ z ∈ P, |(F j).toFun z| ≤ M) ∧
      (∀ j : ℕ, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+H), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        |(S j).path t x + (F j).toFun (x,t.val)| ≤ M) ∧
      0 < r ∧
      IsCompact {y : PParabolic.Space n × ℝ | y ∈ P ∧ r ≤ rho y} ∧
      (∀ y ∈ P, rho y < r → |f y - f (x₀,a)| < ε/2) ∧
      (∀ j : ℕ, J ≤ j → ∀ y ∈ P, |(F j).toFun y - f y| < ε/2) ∧
      (∀ j : ℕ, J ≤ j → ∀ y ∈ P, rho y < r → |(F j).toFun y - f (x₀,a)| < ε) ∧
      0 < m ∧ yₘ ∈ P ∧ r ≤ rho yₘ ∧ Q yₘ = m ∧
      (∀ y ∈ P, r ≤ rho y → m ≤ Q y) ∧
      (2*M + |f (x₀,a)| + 1) / m ≤ K ∧
      max K ((n : ℝ) * (K*(p.val/(p.val-1)))^(p.val-1)) ≤ L ∧
      (∀ j : ℕ, J ≤ j →
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          f (x₀,a) - ε -
            (K*PParabolic.spatialLength (x-x₀)^(p.val/(p.val-1)) + L*(t.val-a)) ≤
              (S j).path (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x + (F j).toFun (x,t.val)) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          (S j).path (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x + (F j).toFun (x,t.val) ≤
            f (x₀,a) + ε +
              (K*PParabolic.spatialLength (x-x₀)^(p.val/(p.val-1)) + L*(t.val-a)))) := by
  dsimp
  obtain ⟨M,r,J,m,K,L,yₘ,hMpos,hMF,hMS,hr,hCcompact,hfnear,
      hconvLate,hFnear,hmpos,hyₘP,hyr,hyₘQ,hmin,hK,hL⟩ :=
    Wiener.Resolutivity.Dirichlet.source_dd33_bottom_parameters hn p hD hDb hDne hH f hf F hconv S x₀ hx₀ ε hε
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (a+H))
  let rho : PParabolic.Space n × ℝ → ℝ := fun y =>
    Real.sqrt (PParabolic.spatialLength (y.1-x₀)^2 + (y.2-a)^2)
  let Q : PParabolic.Space n × ℝ → ℝ :=
    fun y => PParabolic.spatialLength (y.1-x₀)^(p.val/(p.val-1)) + (y.2-a)
  have hPbottom : ∀ x ∈ closure D, (x,a) ∈ P := by
    intro x hx
    exact Or.inl ⟨hx, by simp⟩
  have hPboundary : ∀ x ∈ frontier D, ∀ t ∈ Icc a (a+H), (x,t) ∈ P := by
    intro x hx t ht
    exact Or.inr ⟨hx,ht⟩
  have hPtime : ∀ y ∈ P, a ≤ y.2 := by
    intro y hy
    rcases hy with ⟨_,hy⟩ | ⟨_,hy⟩
    · exact le_of_eq hy.symm
    · exact hy.1
  have hmin' : ∀ y ∈ P, r ≤ rho y →
      m ≤ PParabolic.spatialLength (y.1-x₀)^(p.val/(p.val-1)) + (y.2-a) := by
    intro y hy hyr
    simpa [Q] using hmin y hy hyr
  refine ⟨M,r,J,m,K,L,yₘ,hMpos,hMF,hMS,hr,hCcompact,hfnear,hconvLate,
    hFnear,hmpos,hyₘP,hyr,hyₘQ,hmin,hK,hL,?_⟩
  intro j hj
  exact Wiener.Resolutivity.Dirichlet.source_dd33_bottom_sandwich_at_index hn p hD hDb hH f F S x₀ ε hε
    P rho hPbottom hPboundary hPtime M r J m K L hMpos hMF hFnear hmpos
    hmin' hK hL j hj

end LiftDual
end Wiener.Resolutivity.Dirichlet
end
