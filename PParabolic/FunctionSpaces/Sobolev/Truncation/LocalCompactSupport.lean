/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.Truncation.LocalTruncation
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement
namespace Wiener.Replacement.Order
end Wiener.Replacement.Order


/-! Compact support inside D implies genuine zero trace for the original full
Sobolev carrier. Physical gradient identities are retained almost everywhere. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Function
open scoped ENNReal ContDiff
namespace Wiener.Replacement.Order

theorem _root_.PParabolic.FunctionSpaces.Internal.Replacement.Order.exists_w10p_of_local_compactSupport {n : ℕ} (p : PParabolic.Exponent)
    {D K : Set (PParabolic.Space n)} (ho : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D)
    (u : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hs : ∀ x ∈ D, x ∉ K → u.toFun x = 0) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (w.toFun : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] u.toFun ∧
      ∀ i, (fun x => w.grad x i) =ᵐ[volume.restrict D] (fun x => u.grad x i) := by
  obtain ⟨χ, hχ, hcχ, hsχ, _, hχ1⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK ho hKD
  let v := PParabolic.FunctionSpaces.Internal.Replacement.Order.cutoffW1p p ho u hχ hcχ hsχ
  have hv : MemLp v.toFun p.q volume := by
    simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using v.memLp
  have hvg (i : Fin n) : MemLp (fun x => v.grad x i) p.q volume := by
    simpa only [PParabolic.FunctionSpaces.Internal.MemLpOn, Measure.restrict_univ] using v.gradMemLp i
  have hvs : support v.toFun ⊆ tsupport χ := by
    change support (fun x => χ x * D.indicator u.toFun x) ⊆ tsupport χ
    exact (support_mul_subset_left _ _).trans subset_closure
  obtain ⟨w, hwv, hwg⟩ := PParabolic.FunctionSpaces.Internal.Replacement.Order.exists_w10p_of_global_compactSupport p ho hcχ.isCompact hsχ
    hv hvg v.hasWeakGradient hvs
  have hug : MemLp (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q (volume.restrict D) := by
    apply MemLp.of_eval_piLp
    exact u.gradMemLp
  have hzero := PParabolic.FunctionSpaces.Internal.Replacement.Order.local_gradient_zero_on_zero p ho u.memLp hug u.hasWeakGradient
  refine ⟨w, ?_, ?_⟩
  · rw [hwv]
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    change χ x * D.indicator u.toFun x = u.toFun x
    rw [indicator_of_mem hx]
    by_cases hxK : x ∈ K
    · rw [subset_of_mem_nhdsSet hχ1 hxK, one_mul]
    · rw [hs x hx hxK, mul_zero]
  · intro i
    rw [hwg]
    filter_upwards [ae_restrict_mem ho.measurableSet, hzero] with x hx hz
    change fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i) * D.indicator u.toFun x +
      χ x * D.indicator (fun y => u.grad y i) x = u.grad x i
    rw [indicator_of_mem hx, indicator_of_mem hx]
    by_cases hxK : x ∈ K
    · have he : χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
        eventually_nhdsSet_iff_forall.1 hχ1 x hxK
      have hdχ : fderiv ℝ χ x = 0 := he.fderiv_eq.trans (fderiv_const_apply _)
      rw [hdχ, zero_apply, zero_mul, zero_add, subset_of_mem_nhdsSet hχ1 hxK, one_mul]
    · have hg0 : u.grad x i = 0 := congrArg (fun a : PParabolic.HilbertVec n => a i) (hz (hs x hx hxK))
      rw [hs x hx hxK, hg0, mul_zero, mul_zero, zero_add]

end Wiener.Replacement.Order
