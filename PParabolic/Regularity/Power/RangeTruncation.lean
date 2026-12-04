/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Power
end Wiener.LocalEnergy.Power


/-! Smooth range exhaustion of a nonnegative cutoff. The scalar functions
are the existing literal SobolevTruncation primitives, not new cutoff data. -/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace Wiener.LocalEnergy.Power

open SobolevTruncation

/-- The antiderivative of the actual smooth step is smooth to all orders. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.positiveApprox_contDiff (c delta : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox c delta) := by
  apply contDiff_infty_iff_deriv.mpr
  exact ⟨fun s => (PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox_hasDerivAt c delta s).differentiableAt,
    (PParabolic.FunctionSpaces.Internal.SobolevTruncation.deriv_positiveApprox c delta).symm ▸ PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_contDiff c delta⟩

/-- Range truncation vanishes below delta, including negative states. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.positiveApprox_zero_of_le {delta s : ℝ} (hdelta : 0 < delta) (hs : s ≤ delta) :
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 delta s = 0 := by
  calc
    _ = ∫ z in (0 : ℝ)..s, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro z hz
      apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_eq_zero hdelta
      have hzle : z ≤ max 0 s := hz.2
      have hmax : max 0 s ≤ delta := max_le hdelta.le hs
      simpa only [zero_add] using hzle.trans hmax
    _ = 0 := intervalIntegral.integral_zero

/-- On the actual nonnegative cutoff range the smooth truncation stays
between zero and the original cutoff. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.positiveApprox_bounds {delta s : ℝ} (hs : 0 ≤ s) :
    0 ≤ PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 delta s ∧ PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 delta s ≤ s := by
  have hnonneg : 0 ≤ PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 delta s :=
    intervalIntegral.integral_nonneg hs (fun t _ => PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg 0 delta t)
  refine ⟨hnonneg, ?_⟩
  simpa only [sub_zero, abs_of_nonneg hs, abs_of_nonneg hnonneg] using
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_positiveApprox_le 0 delta s

/-- Decreasing the range threshold increases the cutoff pointwise. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.positiveApprox_antitone_delta {delta eta s : ℝ}
    (hdelta : 0 < delta) (hde : delta ≤ eta) (hs : 0 ≤ s) :
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 eta s ≤ PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 delta s := by
  apply intervalIntegral.integral_mono_on hs (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_intervalIntegrable 0 eta 0 s)
    (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_intervalIntegrable 0 delta 0 s)
  intro z hz
  apply Real.smoothTransition.monotone
  simpa only [sub_zero] using
    sub_le_sub_right (div_le_div_of_nonneg_left hz.1 hdelta hde) 1

/-- The range exhaustion converges to the actual cutoff value, including zero. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.tendsto_positiveApprox {delta : ℕ → ℝ} (hdpos : ∀ k, 0 < delta k)
    (hd : Tendsto delta atTop (𝓝 0)) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun k => PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 (delta k) s) atTop (𝓝 s) := by
  have hbound (k : ℕ) : ‖PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 (delta k) s - s‖ ≤ 2 * delta k := by
    simpa only [sub_zero, max_eq_left hs, Real.norm_eq_abs] using
      PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_positiveApprox_sub_le (hdpos k) s (c := 0)
  have hzero : Tendsto (fun k => PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 (delta k) s - s) atTop (𝓝 0) :=
    squeeze_zero_norm hbound (by simpa only [mul_zero] using hd.const_mul 2)
  simpa only [sub_add_cancel, zero_add] using hzero.add_const s

/-- Slice-wise support becomes a common compact spatial support after range
truncation on a compact time slab. Ambient spatial continuity on that slab is
the precise hypothesis; smoothness only on the open spatial set is insufficient. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.exists_uniform_compact_support_positiveApprox
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    {U : Set X} {I : Set Y} {phi : X × Y → ℝ} {delta : ℝ}
    (hU : IsCompact (closure U)) (hI : IsCompact I)
    (hphi : ContinuousOn phi (closure U ×ˢ I))
    (hsupport : ∀ t ∈ I, tsupport (fun x => phi (x,t)) ⊆ U)
    (hdelta : 0 < delta) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧
      ∀ t ∈ I, tsupport (fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 delta (phi (x,t))) ⊆ K := by
  let L : Set (X × Y) := (closure U ×ˢ I) ∩ phi ⁻¹' Ici delta
  have hL : IsCompact L := (hU.prod hI).of_isClosed_subset
    (hphi.preimage_isClosed_of_isClosed (isClosed_closure.prod hI.isClosed) isClosed_Ici)
    inter_subset_left
  let K : Set X := Prod.fst '' L
  have hK : IsCompact K := hL.image continuous_fst
  have hpos {x : X} {t : Y} (ht : t ∈ I) (hx : delta ≤ phi (x,t)) : x ∈ U := by
    apply hsupport t ht
    apply subset_closure
    exact ne_of_gt (hdelta.trans_le hx)
  refine ⟨K, hK, ?_, ?_⟩
  · rintro x ⟨⟨z,t⟩, hzt, rfl⟩
    exact hpos hzt.1.2 hzt.2
  · intro t ht
    apply closure_minimal _ hK.isClosed
    intro x hx
    have hlevel : delta < phi (x,t) := by
      apply lt_of_not_ge
      intro hle
      exact hx (PParabolic.Regularity.Internal.LocalEnergy.Power.positiveApprox_zero_of_le hdelta hle)
    exact ⟨(x,t), ⟨⟨subset_closure (hpos ht hlevel.le), ht⟩, hlevel.le⟩, rfl⟩

end Wiener.LocalEnergy.Power
