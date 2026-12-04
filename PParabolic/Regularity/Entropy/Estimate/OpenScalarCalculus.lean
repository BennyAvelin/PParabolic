/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Entropy.Estimate.ScalarBalance
public import PParabolic.Regularity.Entropy.Estimate.LocalAE
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Entropy
end Wiener.LocalEnergy.Entropy
namespace Wiener.LocalEnergy.Entropy.Estimate
end Wiener.LocalEnergy.Entropy.Estimate


/-! Real-time scalar calculus of an actual open-time integral balance. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Wiener.LocalEnergy.Entropy.Estimate

/-- The real function is the zero extension of the actual open-time energy.
Only interior values are used. Local AC and its actual AE derivative follow
from the proved balance; they need not be supplied as PDE premises. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.scalar_calculus_of_open_balance
    (E : Ioo (0 : ℝ) 1 → ℝ) (f : ℝ → ℝ)
    (hf : ∀ a c : ℝ, 0 < a → a < c → c < 1 → IntegrableOn f (Ioo a c))
    (hbal : ∀ s t : Ioo (0 : ℝ) 1, s.val ≤ t.val →
      E t - E s = ∫ r in s.val..t.val, f r) :
    ∃ Y : ℝ → ℝ,
      (∀ t : Ioo (0 : ℝ) 1, Y t.val = E t) ∧
      (∀ s t : ℝ, 0 < s → s ≤ t → t < 1 → AbsolutelyContinuousOnInterval Y s t) ∧
      (∀ᵐ r : ℝ, r ∈ Ioo (0 : ℝ) 1 → deriv Y r = f r) := by
  let Y : ℝ → ℝ := fun r => if hr : r ∈ Ioo (0 : ℝ) 1 then E ⟨r,hr⟩ else 0
  have hY (t : Ioo (0 : ℝ) 1) : Y t.val = E t := by
    dsimp only [Y]
    rw [dif_pos t.property]
  have hlocal (a c : ℝ) (ha : 0 < a) (hac : a < c) (hc : c < 1) :
      AbsolutelyContinuousOnInterval Y a c ∧
        (∀ᵐ r : ℝ, r ∈ Ioo a c → deriv Y r = f r) := by
    apply PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.ac_and_deriv_of_integral_balance hac.le
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hac.le).mpr (hf a c ha hac hc))
    intro r hr
    have har : a ∈ Ioo (0 : ℝ) 1 := ⟨ha, hac.trans hc⟩
    have hrr : r ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le hr.1, hr.2.trans_lt hc⟩
    rw [hY ⟨r,hrr⟩, hY ⟨a,har⟩]
    exact hbal ⟨a,har⟩ ⟨r,hrr⟩ hr.1
  refine ⟨Y, hY, ?_, ?_⟩
  · intro s t hs hst ht
    have hac : s/2 < (t+1)/2 := by linarith only [hs, hst]
    have hleft : 0 < s/2 := by linarith only [hs]
    have hright : (t+1)/2 < 1 := by linarith only [ht]
    apply (hlocal (s/2) ((t+1)/2) hleft hac hright).1.mono
    rw [uIcc_of_le hst, uIcc_of_le hac.le]
    intro r hr
    constructor <;> linarith only [hr.1, hr.2, hs, ht]
  · apply (ae_restrict_iff' measurableSet_Ioo).mp
    apply PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.ae_on_unit_of_on_windows
    intro a c ha hac hc
    filter_upwards [ae_restrict_of_ae (hlocal a c ha hac hc).2,
      ae_restrict_mem measurableSet_Ioo] with r hr hri
    exact hr hri

end Wiener.LocalEnergy.Entropy.Estimate
