/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.TruncatedEnergy
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

public section
noncomputable section
namespace Wiener.LocalEnergy.Weak
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal ContDiff
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.perron_ae_nonpos_of_time_distribution_bottom_zero {a b s : ℝ} (has : a < s)
    {F : ℝ → ℝ} (hF : Integrable F (volume.restrict (Ioo a b)))
    (hzero : ∀ᵐ t ∂volume.restrict (Ioo a b), t < s → F t = 0)
    (hdis : ∀ ρ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ → HasCompactSupport ρ →
      tsupport ρ ⊆ Ioo a b → (∀ t, 0 ≤ ρ t ∧ ρ t ≤ 1) →
      -(∫ t in Ioo a b, F t*deriv ρ t) ≤ 0) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), F t ≤ 0 := by
  filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.ae_tendsto_cappedEnergyTimeKernel_upper hF,ae_restrict_mem measurableSet_Ioo] with τ hlim hτ
  apply le_of_tendsto hlim
  let k := min (τ-a) (min (b-τ) ((s-a)/2))
  have hk : 0 < k := lt_min (sub_pos.mpr hτ.1) (lt_min (sub_pos.mpr hτ.2) (half_pos (sub_pos.mpr has)))
  have hsmall : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < k :=
    (eventually_lt_nhds hk).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hsmall] with ε hε hεk
  have heτ : ε < τ-a := hεk.trans_le (min_le_left _ _)
  have heb : ε < b-τ := hεk.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hes : ε < (s-a)/2 := hεk.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hgap : a+ε ≤ τ := by linarith only [heτ]
  have hupper : τ+ε < b := by linarith only [heb]
  obtain ⟨_hρ,hcρ,hsρ,hρ01⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_admissible hε hgap hupper
  have hd := hdis (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ ε) (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_contDiff a τ ε) hcρ hsρ hρ01
  have hsplit := (PParabolic.Equation.Internal.LocalEnergy.Weak.integral_cappedEnergyTimeWindow_deriv (τ := τ) hε hF).2.2
  have hb0 : (∫ t in Ioo a b, F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo,hzero] with t ht hz
    by_cases hK : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t) = 0
    · rw [hK,mul_zero]
      rfl
    · have hsupport := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_support hε hK
      have hts : t < s := by linarith only [hsupport.1,hes]
      rw [hz hts,zero_mul]
      rfl
  rw [hb0] at hsplit
  linarith only [hd,hsplit]

end Wiener.LocalEnergy.Weak
