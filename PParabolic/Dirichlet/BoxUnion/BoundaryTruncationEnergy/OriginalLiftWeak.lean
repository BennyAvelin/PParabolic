/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates.Lift
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
public import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open MeasureTheory Set Filter Wiener.Evolution
open scoped ENNReal Topology ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The original smooth lift's ordinary time derivative represents the weak
time derivative of its actual L2 path on every source mixed-graph vector. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.original_lift_graph_weak_time_derivative {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (L Ld : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => F.toFun (x,t.val))
    (hLd : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, (Ld t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => (fderiv ℝ F.toFun (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ))) :
    ∀ (v : PParabolic.MixedGraph p hD) (θ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) θ →
      HasCompactSupport θ → tsupport θ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior t) v * θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (L.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) *
          deriv θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  let hExt := PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hDb F
  let G := Classical.choose hExt
  have hG := (Classical.choose_spec hExt).1
  have hcG := (Classical.choose_spec hExt).2.1
  have hEq := (Classical.choose_spec hExt).2.2
  intro v θ hθ hcθ hsθ
  let vH := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v
  let J := fun t : ℝ => ∫ x, G (x,t) * vH x ∂PParabolic.FunctionSpaces.spatialMeasure D
  let K := fun t : ℝ => ∫ x, (fderiv ℝ G (x,t)) ((0 : PParabolic.Space n),(1 : ℝ)) * vH x ∂PParabolic.FunctionSpaces.spatialMeasure D
  let hp := PParabolic.Existence.Internal.Replacement.hasDerivAt_compact_smooth_pairing hDb G hG hcG vH
  have hKc := hp.1
  have hJd := hp.2
  change Continuous K at hKc
  change ∀ t, HasDerivAt J (K t) t at hJd
  have hJc : Continuous J := continuous_iff_continuousAt.mpr (fun t => (hJd t).continuousAt)
  have hθdc : Continuous (deriv θ) := hθ.continuous_deriv (by norm_num)
  have hIBP := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := J) (u' := K) (v := θ) (v' := deriv θ)
    (fun t _ => hJd t) (fun t _ => (hθ.differentiable (by norm_num) t).hasDerivAt)
    ((hJc.mul hθdc).integrable_of_hasCompactSupport hcθ.deriv.mul_left)
    ((hKc.mul hθ.continuous).integrable_of_hasCompactSupport hcθ.mul_left)
    ((hJc.mul hθ.continuous).integrable_of_hasCompactSupport hcθ.mul_left)
  have hpair (t : PParabolic.FunctionSpaces.Evolution.Time a b) : inner ℝ (L.interior t) vH = J t.val := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hL (PParabolic.FunctionSpaces.Evolution.Time.toClosed t),ae_restrict_mem hD.measurableSet] with x hx hxD
    have heq := (hEq (x,t.val) ⟨subset_closure hxD,⟨t.property.1.le,t.property.2.le⟩⟩).eq_of_nhds
    change L.interior t x = F.toFun (x,t.val) at hx
    simp only [RCLike.inner_apply,conj_trivial]
    rw [hx, ← heq]
    ring
  have hderpair (t : PParabolic.FunctionSpaces.Evolution.Time a b) : inner ℝ (Ld.interior t) vH = K t.val := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hLd (PParabolic.FunctionSpaces.Evolution.Time.toClosed t),ae_restrict_mem hD.measurableSet] with x hx hxD
    have he : fderiv ℝ G (x,t.val) = fderiv ℝ F.toFun (x,t.val) :=
      (hEq (x,t.val) ⟨subset_closure hxD,⟨t.property.1.le,t.property.2.le⟩⟩).fderiv_eq
    change Ld.interior t x = (fderiv ℝ F.toFun (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ)) at hx
    simp only [RCLike.inner_apply,conj_trivial]
    rw [hx, ← he]
    ring
  have hleft : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (L.interior t) vH*deriv θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ t : ℝ, J t*deriv θ t := by
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, J t.val*deriv θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
        apply integral_congr_ae
        exact Eventually.of_forall fun t => congrArg (fun x => x * deriv θ t.val) (hpair t)
      _ = ∫ t in Ioo a b, J t*deriv θ t := PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (b := a) (T := b) (fun t => J t*deriv θ t)
      _ = _ := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro t ht
        rw [deriv_of_notMem_tsupport (fun h => ht (hsθ h)),mul_zero]
  have hright : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior t) v * θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ t : ℝ, K t*θ t := by
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, K t.val*θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
        apply integral_congr_ae
        filter_upwards with t
        change inner ℝ (Ld.interior t) vH * θ t.val = _
        rw [hderpair t]
      _ = ∫ t in Ioo a b, K t*θ t := PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (b := a) (T := b) (fun t => K t*θ t)
      _ = _ := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro t ht
        rw [image_eq_zero_of_notMem_tsupport (fun h => ht (hsθ h)),mul_zero]
  rw [hright,hleft]
  linarith only [hIBP]
end Wiener.Resolutivity.Dirichlet
