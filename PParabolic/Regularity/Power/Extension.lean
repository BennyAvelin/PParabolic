/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Power.Scalar
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Power
end Wiener.LocalEnergy.Power


/-! An admissible convex extension of the power primitive on every bounded
positive state interval. Its construction constants are not energy constants. -/

public section
noncomputable section

open Set MeasureTheory

namespace Wiener.LocalEnergy.Power

/-- A globally admissible power primitive and test, with the literal source
formulas on [1,R]. Outside the state interval the second derivative is clamped;
the function and first derivative are its actual iterated primitives. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_extension {eps R : ℝ} (heps : 0 < eps) (hR : 1 ≤ R) :
    ∃ (J G : ℝ → ℝ) (A : ℝ),
      (∀ x, HasDerivAt J (G x) x) ∧ ContDiff ℝ 1 G ∧ Monotone G ∧
      ConvexOn ℝ univ J ∧ 0 ≤ A ∧ (∀ x, |deriv G x| ≤ A) ∧
      ∀ x ∈ Icc 1 R,
        J x = x ^ (1 + eps) / (1 + eps) ∧
        G x = x ^ eps ∧ deriv G x = eps * x ^ (eps - 1) := by
  let clip : ℝ → ℝ := fun x => max 1 (min R x)
  have hclip (x : ℝ) : clip x ∈ Icc 1 R :=
    ⟨le_max_left _ _, max_le hR (min_le_left _ _)⟩
  have hclip_pos (x : ℝ) : 0 < clip x := lt_of_lt_of_le zero_lt_one (hclip x).1
  have hclip_eq {x : ℝ} (hx : x ∈ Icc 1 R) : clip x = x := by
    dsimp only [clip]
    rw [min_eq_right hx.2, max_eq_right hx.1]
  let K : ℝ → ℝ := fun x => eps * clip x ^ (eps - 1)
  have hK : Continuous K := continuous_const.mul
    ((continuous_const.max (continuous_const.min continuous_id)).rpow_const
      (fun x => Or.inl (hclip_pos x).ne'))
  have hK0 (x : ℝ) : 0 ≤ K x :=
    mul_nonneg heps.le (Real.rpow_nonneg (hclip_pos x).le _)
  let G : ℝ → ℝ := fun x => 1 + ∫ s in (1 : ℝ)..x, K s
  have hG (x : ℝ) : HasDerivAt G (K x) x := by
    exact (intervalIntegral.integral_hasDerivAt_right (hK.intervalIntegrable 1 x)
      hK.aestronglyMeasurable.stronglyMeasurableAtFilter hK.continuousAt).const_add 1
  have hGderiv : deriv G = K := funext (fun x => (hG x).deriv)
  have hGdiff : ContDiff ℝ 1 G := contDiff_one_iff_deriv.mpr
    ⟨fun x => (hG x).differentiableAt, hGderiv.symm ▸ hK⟩
  have hGmono : Monotone G := monotone_of_hasDerivAt_nonneg hG hK0
  have hGeq {x : ℝ} (hx : x ∈ Icc 1 R) : G x = x ^ eps := by
    have hint : (∫ s in (1 : ℝ)..x, K s) = x ^ eps - 1 := by
      have hd (s : ℝ) (hs : s ∈ uIcc 1 x) :
          HasDerivAt (fun s : ℝ => s ^ eps) (K s) s := by
        rw [uIcc_of_le hx.1] at hs
        have hsR : s ∈ Icc 1 R := ⟨hs.1, hs.2.trans hx.2⟩
        simpa only [K, hclip_eq hsR] using
          (PParabolic.Regularity.Internal.LocalEnergy.Power.hasDerivAt_powerTest (eps := eps) (lt_of_lt_of_le zero_lt_one hs.1))
      simpa only [Real.one_rpow] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hK.intervalIntegrable 1 x)
    dsimp only [G]
    rw [hint]
    ring
  let J : ℝ → ℝ := fun x => 1 / (1 + eps) + ∫ s in (1 : ℝ)..x, G s
  have hJ (x : ℝ) : HasDerivAt J (G x) x := by
    exact (intervalIntegral.integral_hasDerivAt_right
      (hGdiff.continuous.intervalIntegrable 1 x)
      hGdiff.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      hGdiff.continuous.continuousAt).const_add (1 / (1 + eps))
  have hJderiv : deriv J = G := funext (fun x => (hJ x).deriv)
  have hJconvex : ConvexOn ℝ univ J :=
    (hJderiv.symm ▸ hGmono).convexOn_univ_of_deriv (fun x => (hJ x).differentiableAt)
  have hJvalue {x : ℝ} (hx : x ∈ Icc 1 R) :
      J x = x ^ (1 + eps) / (1 + eps) := by
    have hint : (∫ s in (1 : ℝ)..x, G s) =
        x ^ (1 + eps) / (1 + eps) - 1 / (1 + eps) := by
      have hd (s : ℝ) (hs : s ∈ uIcc 1 x) :
          HasDerivAt (fun s : ℝ => s ^ (1 + eps) / (1 + eps)) (G s) s := by
        rw [uIcc_of_le hx.1] at hs
        rw [hGeq ⟨hs.1, hs.2.trans hx.2⟩]
        exact PParabolic.Regularity.Internal.LocalEnergy.Power.hasDerivAt_powerPrimitive heps (lt_of_lt_of_le zero_lt_one hs.1)
      simpa only [Real.one_rpow] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (hGdiff.continuous.intervalIntegrable 1 x)
    dsimp only [J]
    rw [hint]
    ring
  have hcurv : ContinuousOn (fun s : ℝ => eps * s ^ (eps - 1)) (Icc 1 R) :=
    continuousOn_const.mul (continuousOn_id.rpow_const
      (fun s hs => Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one hs.1))))
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hR) hcurv
  refine ⟨J, G, eps * z ^ (eps - 1), hJ, hGdiff, hGmono, hJconvex,
    mul_nonneg heps.le (Real.rpow_nonneg (zero_le_one.trans hz.1) _), ?_, ?_⟩
  · intro x
    rw [hGderiv, abs_of_nonneg (hK0 x)]
    exact hmax (hclip x)
  · intro x hx
    refine ⟨hJvalue hx, hGeq hx, ?_⟩
    rw [hGderiv]
    exact congrArg (fun s : ℝ => eps * s ^ (eps - 1)) (hclip_eq hx)

end Wiener.LocalEnergy.Power
