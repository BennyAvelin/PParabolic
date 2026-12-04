/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Exponent
public import PParabolic.Regularity.Entropy.Estimate.EntropyTrace
public import PParabolic.Regularity.Entropy.Calculus.Holder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Entropy
end Wiener.LocalEnergy.Entropy
namespace Wiener.LocalEnergy.Entropy.Estimate
end Wiener.LocalEnergy.Entropy.Estimate


/-! The spatial entropy residual is controlled by a sublinear entropy power. -/

public section
noncomputable section
open MeasureTheory Set Filter

namespace Wiener.LocalEnergy.Entropy.Estimate

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- The source linear lower bound controls the weighted first moment, with a
fixed volume loss independent of every state and its essential height. -/
private theorem integral_weighted_one_add_le {e C : ℝ} (he : 0 ≤ e) (hC : 0 ≤ C)
    (hlinear : ∀ s : ℝ, 0 ≤ s → s / 2 - C ≤ PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy e s)
    {q u : X → ℝ} (hq : AEStronglyMeasurable q μ)
    (hq01 : ∀ᵐ x ∂μ, q x ∈ Icc 0 1)
    (hu : Integrable u μ) (hu0 : ∀ᵐ x ∂μ, 0 ≤ u x) :
    (∫ x, (1+u x)*q x ∂μ) ≤
      2*(∫ x, q x*PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy e (u x) ∂μ) + (1+2*C)*μ.real univ := by
  have hq1 : ∀ᵐ x ∂μ, |q x| ≤ 1 := by
    filter_upwards [hq01] with x hx
    rw [abs_of_nonneg hx.1]
    exact hx.2
  have hqu := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.integrable_weighted_entropy (PParabolic.Regularity.Internal.LocalEnergy.Entropy.continuous_entropy e) (PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy_zero e)
    (fun _ _ ha hb => PParabolic.Regularity.Internal.LocalEnergy.Entropy.abs_entropy_sub_le he ha hb) hq hq1 hu hu0
  have hbase : Integrable (fun x => (1+u x)*q x) μ := by
    apply ((integrable_const (1 : ℝ)).add hu).mul_bdd hq
    filter_upwards [hq1] with x hx
    exact hx
  have hi : (∫ x, (1+u x)*q x ∂μ) ≤
      ∫ x, 2*(q x*PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy e (u x))+(1+2*C) ∂μ := by
    apply integral_mono_ae hbase ((hqu.const_mul 2).add (integrable_const (1+2*C)))
    filter_upwards [hq01, hu0] with x hx hux
    have hlin := hlinear (u x) hux
    have hmul := mul_le_mul_of_nonneg_right hlin hx.1
    have hconst := mul_le_mul_of_nonneg_left hx.2 (by linarith : 0 ≤ 1+2*C)
    change (1+u x)*q x ≤ 2*(q x*PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy e (u x))+(1+2*C)
    nlinarith only [hmul, hconst]
  rw [integral_add (hqu.const_mul 2) (integrable_const (1+2*C)),
    integral_const_mul, integral_const, smul_eq_mul] at hi
  simpa only [mul_comm (μ.real univ) (1+2*C)] using hi

/-- For fixed geometric cutoff/gradient bounds, both constants precede all
solution states. This is the complete spatial Holder-to-entropy reduction. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.exists_entropy_spatial_error_constants (p : PParabolic.Exponent) (hp2 : p.val < 2)
    {η g : X → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hηm : AEMeasurable η μ) (hgm : AEMeasurable g μ)
    (hη : ∀ᵐ x ∂μ, η x ∈ Icc 0 1)
    (hg : ∀ᵐ x ∂μ, g x ∈ Icc 0 K) :
    ∃ C D : ℝ, 1 ≤ C ∧ 0 ≤ D ∧ ∀ u : X → ℝ,
      Integrable u μ → (∀ᵐ x ∂μ, 0 ≤ u x) →
      (∫ x, (1+u x)^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha p.val)*η x^((PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val : ℝ)-p.val)*g x^p.val ∂μ) ≤
        D*((∫ x, η x^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val)*PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (u x) ∂μ)+C)^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha p.val) := by
  have ha := PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha_mem_Ioo p.one_lt hp2
  have he := PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon_pos p.one_lt hp2
  obtain ⟨L, hL, hlinear⟩ := PParabolic.Regularity.Internal.LocalEnergy.Entropy.exists_entropy_linear_lower he
  let B : ℝ := (1+2*L)*μ.real univ
  let C : ℝ := 1+B
  let A : ℝ := (K^(p.val/(1-PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha p.val))*μ.real univ)^(1-PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha p.val)
  have hB : 0 ≤ B := mul_nonneg (by linarith only [hL]) measureReal_nonneg
  have hC : 1 ≤ C := le_add_of_nonneg_right hB
  have hA : 0 ≤ A := Real.rpow_nonneg
    (mul_nonneg (Real.rpow_nonneg hK _) measureReal_nonneg) _
  refine ⟨C, 2^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha p.val)*A, hC,
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) hA, ?_⟩
  intro u hu hu0
  have hq01 : ∀ᵐ x ∂μ, η x^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val) ∈ Icc 0 1 := by
    filter_upwards [hη] with x hx
    exact ⟨pow_nonneg hx.1 _, pow_le_one₀ hx.1 hx.2⟩
  have hbase := Wiener.LocalEnergy.Entropy.Estimate.integral_weighted_one_add_le he.le hL hlinear
    (hηm.pow_const (PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val)).aestronglyMeasurable hq01 hu hu0
  have hfirst := PParabolic.Regularity.Internal.LocalEnergy.Entropy.integral_cutoff_error_le_volume p.pos ha.1 ha.2
    (PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower_gt (p := p.val)).le (PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower_gt_p p.one_lt hp2)
    hu0 hu hηm hgm hη hg
  have hbase0 : 0 ≤ ∫ x, (1+u x)*η x^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val) ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hu0, hη] with x hx hηx
    exact mul_nonneg (by linarith only [hx]) (pow_nonneg hηx.1 _)
  have hY0 : 0 ≤ ∫ x, η x^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val)*PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (u x) ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hu0, hη] with x hx hηx
    exact mul_nonneg (pow_nonneg hηx.1 _) (PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy_nonneg he.le hx)
  have hbase2 : (∫ x, (1+u x)*η x^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val) ∂μ) ≤
      2*((∫ x, η x^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val)*PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (u x) ∂μ)+C) := by
    change (∫ x, (1+u x)*η x^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val) ∂μ) ≤
      2*((∫ x, η x^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val)*PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (u x) ∂μ)+(1+B))
    change (∫ x, (1+u x)*η x^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val) ∂μ) ≤
      2*(∫ x, η x^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val)*PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (u x) ∂μ)+B at hbase
    linarith only [hbase, hB]
  have hpow := Real.rpow_le_rpow hbase0 hbase2 ha.1.le
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
    (add_nonneg hY0 (le_trans zero_le_one hC))] at hpow
  calc
    _ ≤ _ := hfirst
    _ ≤ (2^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha p.val)*
        ((∫ x, η x^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val)*PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (u x) ∂μ)+C)^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha p.val))*A :=
      mul_le_mul_of_nonneg_right hpow hA
    _ = _ := by ring

end Wiener.LocalEnergy.Entropy.Estimate
