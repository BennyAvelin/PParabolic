/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.Renormalized.DiscretePrimitive
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped ENNReal NNReal Topology ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Full positive-step time integration by parts for the space-time primitive. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_integral_discrete_primitive_all_steps {n : ℕ}
    {w q : PParabolic.Space n × ℝ → ℝ} (hw : Integrable w volume)
    (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q) :
    Tendsto (fun h : ℝ => ∫ y, (h⁻¹ *
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate h w y - w y)) * q y)
      (𝓝[>] 0) (𝓝 (-(∫ y, w y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y))) := by
  let Q := @PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.backwardCutoffQuotient n
  obtain ⟨C,hC⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.compact_C1_lipschitz hq hcq
  have hneg : Tendsto (fun h : ℝ => -h) (𝓝[>] 0) (𝓝[<] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [neg_zero, id_eq] using ((tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds).neg
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact neg_neg_of_pos (show 0 < h from hh)
  have hpoint (y : PParabolic.Space n × ℝ) : Tendsto (fun h : ℝ => Q h q y) (𝓝[>] 0)
      (𝓝 (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y)) := by
    have hs := ((PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasDerivAt_time_section_C1 hq y.1 y.2).tendsto_slope_zero_left.comp hneg).neg
    simpa only [Q, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.backwardCutoffQuotient,
      smul_eq_mul, inv_neg, neg_mul, neg_neg, sub_eq_add_neg, Function.comp_def,
      Prod.mk.eta] using hs
  have hd : Tendsto (fun h : ℝ => ∫ y, w y * Q h q y) (𝓝[>] 0)
      (𝓝 (-(∫ y, w y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y))) := by
    have ht : Tendsto (fun h : ℝ => ∫ y, w y * Q h q y) (𝓝[>] 0)
        (𝓝 (∫ y, w y * (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y))) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun y => (C : ℝ) * ‖w y‖)
      · exact Eventually.of_forall fun h => by
          have hc : Continuous (Q h q) := by unfold Q PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.backwardCutoffQuotient; fun_prop
          exact hw.1.mul hc.aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with h hh
        exact Eventually.of_forall fun y => by
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_left
            (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.norm_backwardCutoffQuotient_le hC hh y)
              (norm_nonneg (w y))).trans_eq (mul_comm _ _)
      · exact hw.norm.const_mul (C : ℝ)
      · exact Eventually.of_forall fun y => tendsto_const_nhds.mul (hpoint y)
    simpa only [mul_neg, integral_neg] using ht
  apply hd.congr'
  exact Eventually.of_forall fun h =>
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.integral_discrete_primitive_pairing hw hq.continuous hcq h).symm

end Wiener.Resolutivity.Dirichlet
end
