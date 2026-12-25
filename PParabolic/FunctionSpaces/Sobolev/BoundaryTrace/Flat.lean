/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import Mathlib.Analysis.Calculus.Deriv.Prod
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.MeanInequalities
namespace Wiener
end Wiener

/-! A flat spatial boundary trace estimate for smooth compactly supported functions.
The product coordinate is spatial, and all integrals use Lebesgue measure. -/

public section
open MeasureTheory Set
open scoped Topology ContDiff
namespace Wiener

private theorem flatTrace_scalar_young (p : PParabolic.Exponent) (a b : ℝ) :
    p.val * |a| ^ (p.val - 1) * |b| ≤
      (p.val - 1) * |a| ^ p.val + |b| ^ p.val := by
  have hpq : p.val.HolderConjugate (Real.conjExponent p.val) :=
    .conjExponent p.one_lt
  have hy := Real.young_inequality_of_nonneg
    (Real.rpow_nonneg (abs_nonneg a) (p.val - 1)) (abs_nonneg b) hpq.symm
  rw [← Real.rpow_mul (abs_nonneg a), hpq.sub_one_mul_conj] at hy
  have h := mul_le_mul_of_nonneg_left hy p.pos.le
  calc
    p.val * |a| ^ (p.val - 1) * |b| = p.val * (|a| ^ (p.val - 1) * |b|) := by ring
    _ ≤ p.val * (|a| ^ p.val / Real.conjExponent p.val + |b| ^ p.val / p.val) := h
    _ = (p.val - 1) * |a| ^ p.val + |b| ^ p.val := by
      rw [hpq.conjugate_eq]
      field_simp [p.pos.ne', (sub_pos.mpr p.one_lt).ne']

theorem _root_.PParabolic.FunctionSpaces.Internal.flatTrace_ray (p : PParabolic.Exponent) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    |f 0| ^ p.val ≤ (p.val - 1) * (∫ t in Ioi (0 : ℝ), |f t| ^ p.val) +
      ∫ t in Ioi (0 : ℝ), |deriv f t| ^ p.val := by
  let F : ℝ → ℝ := fun t => ‖f t‖ ^ p.val
  have hF : ContDiff ℝ 1 F := hf.norm_rpow p.one_lt
  have hFc : HasCompactSupport F :=
    hc.comp_left (g := fun a : ℝ => ‖a‖ ^ p.val) (by simp [p.pos.ne'])
  have hFi : IntegrableOn (deriv F) (Ioi (0 : ℝ)) :=
    ((hF.continuous_deriv le_rfl).integrable_of_hasCompactSupport hFc.deriv).integrableOn
  have hfv : IntegrableOn (fun t => |f t| ^ p.val) (Ioi (0 : ℝ)) := by
    simpa only [F, Real.norm_eq_abs] using
      (hF.continuous.integrable_of_hasCompactSupport hFc).integrableOn
  have hfd : IntegrableOn (fun t => |deriv f t| ^ p.val) (Ioi (0 : ℝ)) :=
    ((hf.continuous_deriv le_rfl).abs.rpow_const (fun _ => Or.inr p.pos.le)
      |>.integrable_of_hasCompactSupport
        (hc.deriv.comp_left (g := fun a : ℝ => |a| ^ p.val)
          (by simp [p.pos.ne']))).integrableOn
  have hb (t : ℝ) : ‖deriv F t‖ ≤
      (p.val - 1) * |f t| ^ p.val + |deriv f t| ^ p.val := by
    have hn := norm_fderiv_norm_rpow_le (hf.differentiable one_ne_zero)
      (x := t) p.one_lt
    rw [← norm_deriv_eq_norm_fderiv, ← norm_deriv_eq_norm_fderiv] at hn
    exact hn.trans (by simpa only [Real.norm_eq_abs] using Wiener.flatTrace_scalar_young p (f t) (deriv f t))
  calc
    |f 0| ^ p.val = -(∫ t in Ioi (0 : ℝ), deriv F t) := by
      rw [hFc.integral_Ioi_deriv_eq hF]
      simp only [neg_neg, F, Real.norm_eq_abs]
    _ ≤ ‖∫ t in Ioi (0 : ℝ), deriv F t‖ := neg_le_abs _
    _ ≤ ∫ t in Ioi (0 : ℝ), ‖deriv F t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0 : ℝ), ((p.val - 1) * |f t| ^ p.val + |deriv f t| ^ p.val) :=
      integral_mono hFi.norm ((hfv.const_mul _).add hfd) hb
    _ = _ := by rw [integral_add (hfv.const_mul _) hfd, integral_const_mul]

private theorem flatTrace_integrable {m : ℕ} (p : PParabolic.Exponent)
    (phi : PParabolic.Space m × ℝ → ℝ) (hphi : ContDiff ℝ ∞ phi)
    (hc : HasCompactSupport phi) :
    Integrable (fun x : PParabolic.Space m => |phi (x, 0)| ^ p.val) volume ∧
    Integrable (fun z : PParabolic.Space m × ℝ => |phi z| ^ p.val)
      ((volume : Measure (PParabolic.Space m)).prod (volume.restrict (Ioi (0 : ℝ)))) ∧
    Integrable (fun z : PParabolic.Space m × ℝ => |fderiv ℝ phi z (0, 1)| ^ p.val)
      ((volume : Measure (PParabolic.Space m)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hboundary : HasCompactSupport (fun x : PParabolic.Space m => phi (x, 0)) :=
    hc.comp_isClosedEmbedding
      ⟨isEmbedding_prodMkLeft (0 : ℝ), (isClosedMap_prodMk_right (0 : ℝ)).isClosed_range⟩
  have hvalue : Continuous (fun z => |phi z| ^ p.val) :=
    hphi.continuous.abs.rpow_const (fun _ => Or.inr p.pos.le)
  have hvaluec : HasCompactSupport (fun z => |phi z| ^ p.val) :=
    hc.comp_left (g := fun a : ℝ => |a| ^ p.val) (by simp [p.pos.ne'])
  have hd : Continuous (fun z => fderiv ℝ phi z (0, 1)) :=
    (hphi.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : HasCompactSupport (fun z => fderiv ℝ phi z (0, 1)) :=
    hc.fderiv_apply (𝕜 := ℝ) (0, 1)
  refine ⟨?_, hvalue.integrable_of_hasCompactSupport hvaluec, ?_⟩
  · exact ((hphi.continuous.comp (continuous_id.prodMk continuous_const)).abs.rpow_const
      (fun _ => Or.inr p.pos.le)).integrable_of_hasCompactSupport
        (hboundary.comp_left (g := fun a : ℝ => |a| ^ p.val) (by simp [p.pos.ne']))
  · exact (hd.abs.rpow_const (fun _ => Or.inr p.pos.le)).integrable_of_hasCompactSupport
      (hdc.comp_left (g := fun a : ℝ => |a| ^ p.val) (by simp [p.pos.ne']))

private theorem flatTrace_inequality {m : ℕ} (p : PParabolic.Exponent)
    (phi : PParabolic.Space m × ℝ → ℝ) (hphi : ContDiff ℝ ∞ phi)
    (hc : HasCompactSupport phi) :
    (∫ x : PParabolic.Space m, |phi (x, 0)| ^ p.val) ≤
      (p.val - 1) * (∫ z : PParabolic.Space m × ℝ, |phi z| ^ p.val
        ∂((volume : Measure (PParabolic.Space m)).prod (volume.restrict (Ioi (0 : ℝ))))) +
      ∫ z : PParabolic.Space m × ℝ, |fderiv ℝ phi z (0, 1)| ^ p.val
        ∂((volume : Measure (PParabolic.Space m)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  obtain ⟨hb, hv, hd⟩ := flatTrace_integrable p phi hphi hc
  have hpoint (x : PParabolic.Space m) : |phi (x, 0)| ^ p.val ≤
      (p.val - 1) * (∫ t in Ioi (0 : ℝ), |phi (x, t)| ^ p.val) +
        ∫ t in Ioi (0 : ℝ), |fderiv ℝ phi (x, t) (0, 1)| ^ p.val := by
    have hs : ContDiff ℝ 1 (fun t : ℝ => phi (x, t)) :=
      (hphi.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
    have hcs : HasCompactSupport (fun t : ℝ => phi (x, t)) :=
      hc.comp_isClosedEmbedding
        ⟨isEmbedding_prodMkRight x, (isClosedMap_prodMk_left x).isClosed_range⟩
    have he (t : ℝ) : deriv (fun s : ℝ => phi (x, s)) t =
        fderiv ℝ phi (x, t) (0, 1) :=
      (((hphi.differentiable (by simp)) (x, t)).hasFDerivAt.comp_hasDerivAt t
        (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id t))).deriv
    have hr := PParabolic.FunctionSpaces.Internal.flatTrace_ray p (fun t : ℝ => phi (x, t)) hs hcs
    simpa only [he] using hr
  calc
    (∫ x : PParabolic.Space m, |phi (x, 0)| ^ p.val) ≤
        ∫ x : PParabolic.Space m, ((p.val - 1) * (∫ t in Ioi (0 : ℝ), |phi (x, t)| ^ p.val) +
          ∫ t in Ioi (0 : ℝ), |fderiv ℝ phi (x, t) (0, 1)| ^ p.val) :=
      integral_mono hb ((hv.integral_prod_left.const_mul _).add hd.integral_prod_left) hpoint
    _ = _ := by
      rw [integral_add (hv.integral_prod_left.const_mul _) hd.integral_prod_left,
        integral_const_mul, ← integral_prod _ hv, ← integral_prod _ hd]

end Wiener
