/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.TimeCutoff
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Wiener.Necessity

/-- The actual smooth collar has the literal time-power derivative throughout
the open source region after the collar. No derivative identity is a premise. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_collared_time_power_with_derivative (b T gamma delta : ℝ)
    (hgamma : 0 < gamma) (hdelta : 0 < delta) :
    ∃ a : ℝ → ℝ, ContDiff ℝ 1 a ∧
      (∀ t, t ≤ b+delta → a t = 0) ∧
      (∀ t ∈ Icc b T, 0 ≤ a t ∧ a t ≤ (t-b)^gamma) ∧
      (∀ t ∈ Icc (b+2*delta) T, a t = (t-b)^gamma) ∧
      (∀ t ∈ Ioo (b+2*delta) T, deriv a t = gamma*(t-b)^(gamma-1)) := by
  obtain ⟨a,ha,hzero,hbound,heq⟩ := PParabolic.Regularity.Internal.Necessity.exists_collared_time_power b T gamma delta hgamma hdelta
  refine ⟨a,ha,hzero,hbound,heq,?_⟩
  intro t ht
  have he : a =ᶠ[𝓝 t] (fun s : ℝ => (s-b)^gamma) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact heq s ⟨hs.1.le,hs.2.le⟩
  rw [he.deriv_eq]
  have hd := (Real.hasDerivAt_rpow_const (p := gamma)
    (Or.inl (by linarith [ht.1] : t-b ≠ 0))).comp t ((hasDerivAt_id t).sub_const b)
  simpa only [Function.comp_def,id_eq,mul_one] using hd.deriv
end Wiener.Necessity
