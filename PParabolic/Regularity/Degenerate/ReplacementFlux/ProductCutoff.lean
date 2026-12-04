/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Power.PowerFamily
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace Wiener.Necessity

/-- Constant scalar multiplication has its literal physical spatial gradient. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.smoothSpatialGradient_const_mul {n : ℕ} {f : PParabolic.Space n → ℝ}
    (hf : Differentiable ℝ f) (c : ℝ) (x : PParabolic.Space n) :
    PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => c*f y) x = c • PParabolic.FunctionSpaces.smoothSpatialGradient f x := by
  apply PiLp.ext
  intro i
  change fderiv ℝ (fun y => c*f y) x (PParabolic.FunctionSpaces.Internal.basisVec i) = c*fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)
  rw [((hf x).hasFDerivAt.const_mul c).fderiv]
  rfl

/-- Construct actual BCF time/spatial product cutoffs, with the exact physical
gradient and support needed by the full-energy variable primitive theorem. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_time_power_spatial_cutoff {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (chi : PParabolic.Space n → ℝ)
    (hchi : ContDiff ℝ (⊤ : ℕ∞) chi) (hcchi : HasCompactSupport chi)
    (hschi : tsupport chi ⊆ D) (hchi0 : ∀ x, 0 ≤ chi x)
    (a : ℝ → ℝ) (ha : ContDiff ℝ 1 a) :
    ∃ (q : ℝ → PParabolic.Space n →ᵇ ℝ) (dq : ℝ → PParabolic.Space n →ᵇ PParabolic.HilbertVec n),
      ContDiff ℝ 1 q ∧ Continuous dq ∧
      (∀ t x, q t x = a t*(chi x)^p.val) ∧
      (∀ t x, dq t x = (a t*p.val*(chi x)^(p.val-1)) • PParabolic.FunctionSpaces.smoothSpatialGradient chi x) ∧
      (∀ t, ContDiff ℝ 1 (q t : PParabolic.Space n → ℝ)) ∧
      (∀ t, HasCompactSupport (q t : PParabolic.Space n → ℝ)) ∧
      (∀ t, tsupport (q t : PParabolic.Space n → ℝ) ⊆ D) ∧
      (∀ t x, dq t x = PParabolic.FunctionSpaces.smoothSpatialGradient (q t) x) ∧
      (∀ t, 0 ≤ a t → ∀ x, 0 ≤ q t x) := by
  have hqc := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.contDiff_powerCutoff p hchi
  have hgc := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient hqc
  obtain ⟨Q,DQ,hQ,hDQ,hval⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_cutoff_bcf_family p
    (fun _ : Unit => chi) hcchi.isCompact (fun _ => hchi)
    (hchi.continuous.comp continuous_snd) (hgc := by
      exact (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
        (hchi.of_le (by simp) : ContDiff ℝ 1 chi)).comp continuous_snd)
    (fun _ => Subset.rfl)
  let q : ℝ → PParabolic.Space n →ᵇ ℝ := fun t => a t • Q ()
  let dq : ℝ → PParabolic.Space n →ᵇ PParabolic.HilbertVec n := fun t => a t • DQ ()
  have hqval (t : ℝ) : (q t : PParabolic.Space n → ℝ) = fun x => a t*(chi x)^p.val := by
    funext x
    change a t * Q () x = _
    rw [(hval ()).1]
    rfl
  have hdqval (t : ℝ) (x : PParabolic.Space n) : dq t x =
      (a t*p.val*(chi x)^(p.val-1)) • PParabolic.FunctionSpaces.smoothSpatialGradient chi x := by
    change a t • DQ () x = _
    rw [(hval ()).2,PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.gradient_powerCutoff p hchi,smul_smul]
    congr 1
    ring
  have hqsp (t : ℝ) : ContDiff ℝ 1 (q t : PParabolic.Space n → ℝ) := by
    rw [hqval]
    exact contDiff_const.mul hqc
  have hsupport (t : ℝ) : tsupport (q t : PParabolic.Space n → ℝ) ⊆ tsupport chi := by
    rw [hqval]
    apply closure_mono
    intro x hx
    contrapose! hx
    simp only [Function.mem_support,not_not] at hx ⊢
    rw [hx,Real.zero_rpow p.pos.ne',mul_zero]
  refine ⟨q,dq,ha.smul contDiff_const,ha.continuous.smul continuous_const,
    fun t x => congrFun (hqval t) x,hdqval,hqsp,
    fun t => hcchi.isCompact.of_isClosed_subset isClosed_closure (hsupport t),
    fun t => (hsupport t).trans hschi,?_,?_⟩
  · intro t x
    rw [hqval]
    change dq t x = PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => a t*PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p chi y) x
    rw [PParabolic.Regularity.Internal.Necessity.smoothSpatialGradient_const_mul (hqc.differentiable (by norm_num)) (a t) x,
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.gradient_powerCutoff p hchi,smul_smul,hdqval]
    congr 1
    ring
  · intro t ht x
    rw [hqval]
    exact mul_nonneg ht (Real.rpow_nonneg (hchi0 x) _)
end Wiener.Necessity
