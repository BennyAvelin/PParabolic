/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingStep
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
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

/-- Two locally equal source lifts have identical time derivatives wherever
an actual graph test of the form `phi * q` can be nonzero. -/
private theorem lift_time_derivative_difference_annihilates_weighted_graph {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (F F0 : PParabolic.Existence.Replacement.SmoothLifting D a b) (k : ℝ)
    (φ : PParabolic.Space n × ℝ → ℝ)
    (hnear : ∀ z ∈ tsupport φ, z ∈ closure D ×ˢ Icc a b →
      F0.toFun =ᶠ[𝓝 z] (fun y => F.toFun y - k))
    (q : PParabolic.Space n × ℝ → ℝ) (w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hw : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      (w t).val.snd x = φ (x,t.val) * q (x,t.val)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      ((fderiv ℝ F0.toFun (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ)) -
        (fderiv ℝ F.toFun (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ))) * (w t).val.snd x = 0 := by
  filter_upwards [hw] with t ht
  filter_upwards [ht, ae_restrict_mem hD.measurableSet] with x hx hxD
  by_cases hφ : φ (x,t.val) = 0
  · rw [hx,hφ,zero_mul,mul_zero]
  · have hs : (x,t.val) ∈ tsupport φ := subset_tsupport φ hφ
    have hz : (x,t.val) ∈ closure D ×ˢ Icc a b :=
      ⟨subset_closure hxD,⟨t.property.1.le,t.property.2.le⟩⟩
    have hd := (F.smooth.differentiableOn (by norm_num)).differentiableAt
      (F.isOpen.mem_nhds (F.contains hz))
    have he : fderiv ℝ F0.toFun (x,t.val) = fderiv ℝ F.toFun (x,t.val) := by
      rw [(hnear (x,t.val) hs hz).fderiv_eq, (hd.hasFDerivAt.sub_const k).fderiv]
    rw [he,sub_self,zero_mul]

/-- The localized lift replacement leaves the graph-adjoint time pairing
unchanged on the same weighted graph test. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.lift_adjoint_time_pairing_cancellation {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (F F0 : PParabolic.Existence.Replacement.SmoothLifting D a b) (k : ℝ)
    (φ : PParabolic.Space n × ℝ → ℝ)
    (hnear : ∀ z ∈ tsupport φ, z ∈ closure D ×ˢ Icc a b →
      F0.toFun =ᶠ[𝓝 z] (fun y => F.toFun y - k))
    (q : PParabolic.Space n × ℝ → ℝ) (w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hw : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      (w t).val.snd x = φ (x,t.val) * q (x,t.val))
    (Ld Ld0 : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.ValueLp D)
    (hLd : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (Ld t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => (fderiv ℝ F.toFun (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ)))
    (hLd0 : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (Ld0 t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => (fderiv ℝ F0.toFun (x,t.val)) ((0 : PParabolic.Space n),(1 : ℝ))) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld0 t - Ld t) (w t) = 0 := by
  have hc := Wiener.Resolutivity.Dirichlet.lift_time_derivative_difference_annihilates_weighted_graph p hD F F0 k φ hnear q w hw
  filter_upwards [hc,hLd,hLd0] with t ht hf hf0
  change inner ℝ (Ld0 t - Ld t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t)) = 0
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [ht,hf,hf0,Lp.coeFn_sub (Ld0 t) (Ld t)] with x hzero hx hx0 hxsub
  simp only [RCLike.inner_apply, conj_trivial]
  change (w t).val.snd x * (Ld0 t - Ld t) x = 0
  rw [hxsub]
  change (w t).val.snd x * (Ld0 t x - Ld t x) = 0
  rw [hx0,hx]
  simpa only [mul_comm] using hzero

end Wiener.Resolutivity.Dirichlet
