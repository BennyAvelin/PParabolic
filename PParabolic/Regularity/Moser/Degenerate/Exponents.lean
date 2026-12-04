/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Power.Scalar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Degenerate
end Wiener.LocalEnergy.Moser.Degenerate


/-! Exact source powers and their nonlinear time-moment identity. -/

public section
noncomputable section

namespace Wiener.LocalEnergy.Moser.Degenerate

/-- The four literal powers in the source, with all denominator, Sobolev-range
and energy-matching identities proved over the full positive epsilon range. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.source_exponent_parameters {p eps : ℝ} (hp : 2 < p) (heps : 0 < eps) :
    let alpha := p-1+eps
    let gamma := alpha/p
    let b := alpha/(1+eps)
    let d := p*(1+eps)/alpha
    0 < alpha ∧ 0 < gamma ∧ 1 < b ∧ 1 < d ∧ d < p ∧
      gamma*p = alpha ∧ (gamma-1)*p = eps-1 ∧
      gamma*d = 1+eps ∧ b*d = p ∧ p ≤ b*p := by
  dsimp only
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  have hA : 0 < p-1+eps := by linarith only [hp, heps]
  have hE : 0 < 1+eps := by linarith only [heps]
  have hb : 1 < (p-1+eps)/(1+eps) := (lt_div_iff₀ hE).mpr (by linarith only [hp])
  refine ⟨hA, div_pos hA hp0, hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply (lt_div_iff₀ hA).mpr
    nlinarith only [hp, heps]
  · apply (div_lt_iff₀ hA).mpr
    nlinarith only [hp, hp0]
  · exact div_mul_cancel₀ _ hp0.ne'
  · field_simp
    ring
  · field_simp
  · field_simp
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right hb.le hp0.le

/-- The transformed time moment is exactly the one in power Caccioppoli,
including at cutoff zeros. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.source_time_power_identity {p eps v phi : ℝ}
    (hp : 2 < p) (heps : 0 < eps) (hv : 1 ≤ v) (hphi : 0 ≤ phi) :
    (v ^ ((p-1+eps)/p) * phi ^ ((p-1+eps)/(1+eps))) ^
      (p*(1+eps)/(p-1+eps)) = v^(1+eps)*phi^p := by
  obtain ⟨_, _, _, _, _, _, _, hgd, hbd, _⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.source_exponent_parameters hp heps
  rw [Real.mul_rpow (Real.rpow_nonneg (zero_le_one.trans hv) _)
    (Real.rpow_nonneg hphi _), ← Real.rpow_mul (zero_le_one.trans hv),
    ← Real.rpow_mul hphi, hgd, hbd]

end Wiener.LocalEnergy.Moser.Degenerate
