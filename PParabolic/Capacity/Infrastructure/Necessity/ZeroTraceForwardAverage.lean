/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonFutureGradientIdentities
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonForwardGradient
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- Hölder-integrable weighted averages of global zero-trace profiles retain
both literal scalar and gradient time integrals. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.zeroTrace_weighted_global_integral_sections
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hb : Bornology.IsBounded D) {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [SFinite ν] (w : α → PParabolic.FunctionSpaces.ZeroTraceClass p hD)
    (hw : MemLp w p.q ν) (k : α → ℝ) (hk : MemLp k p.dual.q ν)
    (u : PParabolic.Space n × α → ℝ) (G : PParabolic.Space n × α → PParabolic.HilbertVec n)
    (hu : Integrable (fun z => k z.2 * u z) ((volume.restrict D).prod ν))
    (hG : Integrable (fun z => k z.2 • G z) ((volume.restrict D).prod ν))
    (hsec : ∀ᵐ t ∂ν,
      (((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => u (x,t)) ∧
      (((w t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D] fun x => G (x,t))) :
    ∃ W : PParabolic.FunctionSpaces.ZeroTraceClass p hD,
      W = ∫ t, k t • w t ∂ν ∧
      (((W.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => ∫ t, k t * u (x,t) ∂ν)) ∧
      (((W.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D] fun x => ∫ t, k t • G (x,t) ∂ν)) ∧
      PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => ∫ t, k t * u (x,t) ∂ν)
        (fun x i => (∫ t, k t • G (x,t) ∂ν) i) := by
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hwk : MemLp (fun t => k t • w t) 1 ν := hw.smul hk
  have hwki : Integrable (fun t => k t • w t) ν := memLp_one_iff_integrable.mp hwk
  have hweighted : ∀ᵐ t ∂ν,
      ((((k t • w t).val.fst : Lp ℝ p.q (volume.restrict D)) : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
        fun x => k t * u (x,t)) ∧
      ((((k t • w t).val.snd : Lp (PParabolic.HilbertVec n) p.q (volume.restrict D)) : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
        fun x => k t • G (x,t)) := by
    filter_upwards [hsec] with t ht
    constructor
    · filter_upwards [Lp.coeFn_smul (k t) (w t).val.fst,ht.1] with x hx hu'
      change (k t • (w t).val.fst) x = k t * u (x,t)
      rw [hx,Pi.smul_apply,hu',smul_eq_mul]
    · filter_upwards [Lp.coeFn_smul (k t) (w t).val.snd,ht.2] with x hx hg'
      change (k t • (w t).val.snd) x = k t • G (x,t)
      rw [hx,Pi.smul_apply,hg']
  exact PParabolic.Capacity.Internal.Necessity.zeroTrace_integral_of_raw_sections p hD hb ν (fun t => k t • w t) hwki
    (fun z => k z.2 * u z) (fun z => k z.2 • G z) hu hG hweighted
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- The literal forward exponential kernel belongs to every finite source
Lp space on the future half-line. -/
private theorem forward_exponential_kernel_memLp (p : PParabolic.Exponent) {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    MemLp (fun s : ℝ => τ⁻¹ * Real.exp ((t-s)/τ)) p.q (volume.restrict (Ioi t)) := by
  let k : ℝ → ℝ := fun s => τ⁻¹ * Real.exp ((t-s)/τ)
  have hkcont : Continuous k := by
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.sub continuous_id |>.div_const τ))
  have hint : Integrable k (volume.restrict (Ioi t)) := by
    have hi := (PParabolic.Capacity.Internal.Necessity.integrableOn_exp_neg_div hτ t).const_mul (τ⁻¹ * Real.exp (t/τ))
    apply hi.congr
    filter_upwards with s
    dsimp only [k]
    rw [show (t-s)/τ = t/τ + -s/τ by ring, Real.exp_add]
    ring
  have hbound : ∀ᵐ s ∂volume.restrict (Ioi t), ‖k s‖ ≤ τ⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    change t < s at hs
    have he : Real.exp ((t-s)/τ) ≤ 1 := Real.exp_le_one_iff.mpr (by
      apply div_nonpos_of_nonpos_of_nonneg _ hτ.le
      linarith)
    simp only [k,Real.norm_eq_abs,abs_of_pos (mul_pos (inv_pos.mpr hτ) (Real.exp_pos _))]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he (inv_pos.mpr hτ).le
  apply (integrable_norm_rpow_iff hkcont.aestronglyMeasurable p.q_ne_zero p.q_lt_top.ne).mp
  rw [p.q_toReal]
  exact PParabolic.Analysis.Internal.integrable_norm_rpow_of_ae_norm_le p.one_lt.le hint.norm hbound
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- Given a global zero-trace profile representing both source coordinates,
its literal infinite-future exponential average is itself zero trace. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.zeroTrace_forward_exponential_of_global_profile
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hb : Bornology.IsBounded D) (τ t : ℝ) (hτ : 0 < τ)
    (w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD) (hw : MemLp w p.q (volume.restrict (Ioi t)))
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : Integrable (fun z => (τ⁻¹ * Real.exp ((t-z.2)/τ)) * u z)
      ((volume.restrict D).prod (volume.restrict (Ioi t))))
    (hG : Integrable (fun z => (τ⁻¹ * Real.exp ((t-z.2)/τ)) • G z)
      ((volume.restrict D).prod (volume.restrict (Ioi t))))
    (hsec : ∀ᵐ s ∂volume.restrict (Ioi t),
      (((w s).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => u (x,s)) ∧
      (((w s).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D] fun x => G (x,s))) :
    ∃ W : PParabolic.FunctionSpaces.ZeroTraceClass p hD,
      W = ∫ s in Ioi t, (τ⁻¹ * Real.exp ((t-s)/τ)) • w s ∧
      (((W.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
        fun x => τ⁻¹ * ∫ s in Ioi t, u (x,s) * Real.exp ((t-s)/τ))) ∧
      (((W.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
        fun x => ∫ s in Ioi t, (τ⁻¹ * Real.exp ((t-s)/τ)) • G (x,s))) ∧
      PParabolic.FunctionSpaces.HasWeakGradientOn D
        (fun x => τ⁻¹ * ∫ s in Ioi t, u (x,s) * Real.exp ((t-s)/τ))
        (fun x i => (∫ s in Ioi t, (τ⁻¹ * Real.exp ((t-s)/τ)) • G (x,s)) i) := by
  let k : ℝ → ℝ := fun s => τ⁻¹ * Real.exp ((t-s)/τ)
  have hk : MemLp k p.dual.q (volume.restrict (Ioi t)) :=
    Wiener.Necessity.forward_exponential_kernel_memLp p.dual hτ t
  obtain ⟨W,hW,hval,hgrad,hweak⟩ := PParabolic.Capacity.Internal.Necessity.zeroTrace_weighted_global_integral_sections p hD hb
    (volume.restrict (Ioi t)) w hw k hk u G hu hG hsec
  have heq (x : PParabolic.Space n) : (∫ s in Ioi t, k s * u (x,s)) =
      τ⁻¹ * ∫ s in Ioi t, u (x,s) * Real.exp ((t-s)/τ) := by
    calc
      _ = ∫ s in Ioi t, τ⁻¹ * (u (x,s) * Real.exp ((t-s)/τ)) := by
        apply integral_congr_ae
        filter_upwards with s
        dsimp [k]
        ring
      _ = _ := integral_const_mul _ _
  refine ⟨W, hW, ?_, ?_, ?_⟩
  · filter_upwards [hval] with x hx
    exact hx.trans (heq x)
  · exact hgrad
  · apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hweak) (Eventually.of_forall heq))
    intro i
    exact EventuallyEq.rfl
end Wiener.Necessity
end
