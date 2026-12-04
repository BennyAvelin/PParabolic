/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Lower.EssentialInfimum
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular.Lower
end Wiener.LocalEnergy.Singular.Lower


/-! Compatibility of real and extended-real essential infima on actual bounded slices. -/

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.LocalEnergy.Singular.Lower

/-- Both real essential-infimum conversions use genuine AE bounds and nonzero
measure. Thus the real operation agrees with the literal extended essential infimum. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.coe_essInf_eq_essInf_coe_of_ae_bounds {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (hμ : μ ≠ 0) (V : α → ℝ) (M : ℝ)
    (hV : ∀ᵐ x ∂μ, 0 ≤ V x ∧ V x ≤ M) :
    ((essInf V μ : ℝ) : EReal) = essInf (fun x => (V x : EReal)) μ := by
  let : NeZero μ := ⟨hμ⟩
  have hlo : IsBoundedUnder (· ≥ ·) (ae μ) V :=
    isBoundedUnder_of_eventually_ge (hV.mono fun _ hx => hx.1)
  have hhi : IsBoundedUnder (· ≤ ·) (ae μ) V :=
    isBoundedUnder_of_eventually_le (hV.mono fun _ hx => hx.2)
  have hcob : IsCoboundedUnder (· ≥ ·) (ae μ) V := hhi.isCoboundedUnder_ge
  have hreal : ∀ᵐ x ∂μ, essInf V μ ≤ V x := ae_essInf_le hlo
  apply le_antisymm
  · exact le_essInf_of_ae_le _ (hreal.mono fun _ hx => EReal.coe_le_coe_iff.mpr hx)
  · obtain ⟨b,_hb0,_hbM,hb⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.exists_real_essInf_of_ae_bounds μ hμ V M hV
    have hext : ∀ᵐ x ∂μ, essInf (fun x => (V x : EReal)) μ ≤ (V x : EReal) :=
      ae_essInf_le
    have hbAE : ∀ᵐ x ∂μ, b ≤ V x := by
      filter_upwards [hext] with x hx
      rw [← hb] at hx
      exact EReal.coe_le_coe_iff.mp hx
    have hbReal : b ≤ essInf V μ := le_essInf_of_ae_le _ hbAE hcob
    exact hb.symm.trans_le (EReal.coe_le_coe_iff.mpr hbReal)

/-- The real essential infimum is nonnegative, proved before any source use. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.real_essInf_nonneg_of_ae_bounds {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (hμ : μ ≠ 0) (V : α → ℝ) (M : ℝ)
    (hV : ∀ᵐ x ∂μ, 0 ≤ V x ∧ V x ≤ M) : 0 ≤ essInf V μ := by
  let : NeZero μ := ⟨hμ⟩
  have hhi : IsBoundedUnder (· ≤ ·) (ae μ) V :=
    isBoundedUnder_of_eventually_le (hV.mono fun _ hx => hx.2)
  exact le_essInf_of_ae_le _ (hV.mono fun _ hx => hx.1) hhi.isCoboundedUnder_ge

end Wiener.LocalEnergy.Singular.Lower
