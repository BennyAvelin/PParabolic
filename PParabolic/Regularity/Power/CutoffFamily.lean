/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.Compact
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Power
end Wiener.LocalEnergy.Power


/-! Supremum-norm cutoff families from literal jointly continuous functions
with a common compact spatial support. -/

public section
noncomputable section

open Set Filter
open scoped Topology BoundedContinuousFunction

namespace Wiener.LocalEnergy.Power

/-- Joint continuity upgrades to continuous bounded-function dependence when
the actual spatial supports lie in one compact set. -/
private theorem continuous_bcf_of_common_compact_support
    {ι X E : Type*} [TopologicalSpace ι] [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] (q : ι → X →ᵇ E) {K : Set X} (hK : IsCompact K)
    (hq : Continuous (fun y : ι × X => q y.1 y.2))
    (hsupport : ∀ t, Function.support (q t : X → E) ⊆ K) : Continuous q := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let r : ι → C(K,E) := fun t =>
    ⟨fun x => q t x, (q t).continuous.comp continuous_subtype_val⟩
  have hr : Continuous r := ContinuousMap.continuous_of_continuous_uncurry r
    (hq.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have hnorm (s t : ι) : ‖q s - q t‖ ≤ ‖r s - r t‖ := by
    apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
    intro x
    by_cases hx : x ∈ K
    · exact (r s - r t).norm_coe_le_norm ⟨x,hx⟩
    · have hs0 : q s x = 0 := Function.notMem_support.mp (fun h => hx (hsupport s h))
      have ht0 : q t x = 0 := Function.notMem_support.mp (fun h => hx (hsupport t h))
      simpa only [BoundedContinuousFunction.sub_apply, hs0, ht0, sub_self, norm_zero]
        using norm_nonneg (r s - r t)
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hrt : Tendsto (fun s => ‖r s - r t‖) (𝓝 t) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using ((hr.tendsto t).sub_const (r t)).norm
  exact squeeze_zero (fun s => norm_nonneg (q s - q t)) (fun s => hnorm s t) hrt

/-- Construct the actual bounded-continuous family, with exact pointwise
characterization, from the raw compactly supported joint function. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.exists_continuous_bcf_family
    {ι X E : Type*} [TopologicalSpace ι] [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] (f : ι × X → E) {K : Set X} (hK : IsCompact K)
    (hf : Continuous f) (hsupport : ∀ t, tsupport (fun x => f (t,x)) ⊆ K) :
    ∃ q : ι → X →ᵇ E, Continuous q ∧ ∀ t x, q t x = f (t,x) := by
  have hc (t : ι) : HasCompactSupport (fun x => f (t,x)) :=
    hK.of_isClosed_subset isClosed_closure (hsupport t)
  have hbd (t : ι) : ∃ C : ℝ, ∀ x, ‖f (t,x)‖ ≤ C := by
    obtain ⟨C, hC⟩ := (hf.comp (continuous_const.prodMk continuous_id)).norm.bddAbove_range_of_hasCompactSupport
      (hc t).norm
    exact ⟨C, fun x => hC (mem_range_self x)⟩
  choose C hC using hbd
  let q : ι → X →ᵇ E := fun t => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f (t,x)) (hf.comp (continuous_const.prodMk continuous_id)) (C t) (hC t)
  refine ⟨q, ?_, fun _ _ => rfl⟩
  apply Wiener.LocalEnergy.Power.continuous_bcf_of_common_compact_support q hK hf
  intro t
  exact subset_closure.trans (hsupport t)

end Wiener.LocalEnergy.Power
