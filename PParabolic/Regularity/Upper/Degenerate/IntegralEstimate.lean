/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Upper.Degenerate.Gain
public import PParabolic.Regularity.Upper.Degenerate.MomentInterpolation
public import PParabolic.Regularity.Upper.Degenerate.Absorption
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Upper
end Wiener.LocalEnergy.Upper
namespace Wiener.LocalEnergy.Upper.Degenerate
end Wiener.LocalEnergy.Upper.Degenerate


/-! The Lᵖ estimate obtained from the L¹ gain by radius absorption. -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace Wiener.LocalEnergy.Upper.Degenerate
open Wiener.LocalEnergy.Moser

/-- For a weak subsolution on the unit cylinder with `1 ≤ v ≤ M` almost
everywhere, the half-time Lᵖ integral is bounded by a constant times the
maximal spatial average to the power `p`. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.exists_lp_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : PParabolic.Space n × ℝ → ℝ)
      (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p (PParabolic.euclideanBall 2) 0 1 v g →
      ∀ M : ℝ,
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 2) 0 1, 1 ≤ v y ∧ v y ≤ M) →
      (∫ y, v y^p.val ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (1/2)) ≤
        C*PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.maximalAverage v^p.val := by
  obtain ⟨K, hK, hgain⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.exists_qgain_constant n hn p hp
  let q := p.val+PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.theta n p
  let t := p.val/q
  have htheta := PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.theta_pos hn p
  have hq : 0 < q := add_pos p.pos htheta
  have hpq : p.val < q := lt_add_of_pos_right _ htheta
  have ht0 : 0 < t := div_pos p.pos hq
  have ht1 : t < 1 := (div_lt_one hq).mpr hpq
  let W := (PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) 1 univ).toReal+1
  have hW : 0 < W := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  let E := W^(1-t)
  have hE : 0 < E := Real.rpow_pos_of_pos hW _
  obtain ⟨D, hD, habsorb⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.exists_gain_absorption_constant p.pos htheta hK hE
  let b := p.val^2/PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.theta n p
  have hb : 0 < b := div_pos (sq_pos_of_pos p.pos) htheta
  obtain ⟨lam, hlam0, hlam1, hsmall⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.exists_hole_filling_ratio
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1) hb
  let C := D*(1/2:ℝ)^(-b)*(1-lam)^(-b)/(1-(1/2:ℝ)*lam^(-b))
  have hC : 0 < C := div_pos
    (mul_pos (mul_pos hD (Real.rpow_pos_of_pos (by norm_num) _))
      (Real.rpow_pos_of_pos (sub_pos.mpr hlam1) _)) (sub_pos.mpr hsmall)
  refine ⟨C, hC, ?_⟩
  intro v g H M hrange
  let X : ℝ → ℝ := fun r => ∫ y, v y^p.val ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure r
  have hA0 : 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.maximalAverage v :=
    zero_le_one.trans (PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.source_average_bounds H.toHasLocalEnergy hrange).2.1
  have hrange' (r : ℝ) (hr : r ≤ 1) :
      ∀ᵐ y ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure r, 1 ≤ v y ∧ v y ≤ M :=
    ae_mono (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.degenerateMeasure_le_source hr) hrange
  have hi (r : ℝ) (hr : r ≤ 1) (a : ℝ) :
      Integrable (fun y => v y^a) (PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure r) :=
    PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.source_power_integrable H.toHasLocalEnergy hrange hr a
  have hX0 (r : ℝ) (hr : r ≤ 1) : 0 ≤ X r := integral_nonneg_of_ae
    ((hrange' r hr).mono (fun _ hy => Real.rpow_nonneg (zero_le_one.trans hy.1) _))
  have hbound : ∀ r ∈ Ico (1/2:ℝ) 1, X r ≤ X 1 := by
    intro r hr
    exact integral_mono_measure (PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateMeasure_mono hr.2.le)
      ((hrange' 1 le_rfl).mono (fun _ hy => Real.rpow_nonneg (zero_le_one.trans hy.1) _))
      (hi 1 le_rfl _)
  have hstep : ∀ r s : ℝ, (1/2:ℝ) ≤ r → r < s → s < 1 →
      X r ≤ (1/2:ℝ)*X s+(D*PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.maximalAverage v^p.val)*(s-r)^(-b) := by
    intro r s hrr hrs hs
    have hr0 : 0 ≤ r := (by norm_num : (0:ℝ) ≤ 1/2).trans hrr
    have hr1 : r ≤ 1 := hrs.le.trans hs.le
    have hm := PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.integral_power_interpolation
      (H.value_aestronglyMeasurable.mono_measure (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.degenerateMeasure_le_source hr1))
      (hrange' r hr1) p.pos hpq
    have hvol : (PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) r univ).toReal ≤ W := by
      exact (ENNReal.toReal_mono (measure_ne_top (PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) 1) univ)
        ((PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateMeasure_mono hr1) univ)).trans (le_add_of_nonneg_right zero_le_one)
    have hvolpow := Real.rpow_le_rpow ENNReal.toReal_nonneg hvol (sub_pos.mpr ht1).le
    have hq0 : 0 ≤ ∫ y, v y^q ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure r := integral_nonneg_of_ae
      ((hrange' r hr1).mono (fun _ hy => Real.rpow_nonneg (zero_le_one.trans hy.1) _))
    have hg := hgain v g H M hrange r s hr0 hrs hs.le
    have hInterp : X r ≤ E*(K*PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.maximalAverage v^(PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.theta n p)*(s-r)^(-p.val)*X s)^t := by
      calc
        _ ≤ (∫ y, v y^q ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure r)^t*(PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure r univ).toReal^(1-t) := hm
        _ ≤ (∫ y, v y^q ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure r)^t*E :=
          mul_le_mul_of_nonneg_left hvolpow (Real.rpow_nonneg hq0 _)
        _ ≤ (K*PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.maximalAverage v^(PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.theta n p)*(s-r)^(-p.val)*X s)^t*E :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hq0 hg ht0.le) hE.le
        _ = _ := mul_comm _ _
    have h := habsorb (PParabolic.Regularity.Internal.LocalEnergy.Upper.Degenerate.maximalAverage v) (X r) (X s) (s-r)
      hA0 (hX0 s hs.le) (sub_pos.mpr hrs) hInterp
    exact h.trans_eq (by dsimp only [b]; ring)
  have h := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.radius_hole_filling (M := X) (sigma := 1/2) (rho := 1)
    (by norm_num) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
    hlam0 hlam1 hsmall hbound hstep
  exact h.trans_eq (by dsimp only [C]; norm_num only [show (1:ℝ)-1/2 = 1/2 by norm_num]; ring)

end Wiener.LocalEnergy.Upper.Degenerate
