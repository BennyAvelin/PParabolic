/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.FullTruncation
public import PParabolic.FunctionSpaces.Sobolev.Truncation.LocalCompactSupport
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceDensity
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement
namespace Wiener.Replacement.Order
end Wiener.Replacement.Order


/-! The zero-trace order ideal on the genuine approximation-defined carriers. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Function
open scoped ENNReal ContDiff
namespace Wiener.Replacement.Order

variable {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {ho : IsOpen D}

/-- A genuine W10 witness for the scalar value also identifies the actual
full Sobolev gradient, by distributional uniqueness. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.Order.isZeroTracePair_of_w10p_value (z : PParabolic.Sobolev p ho)
    (w : PParabolic.FunctionSpaces.W10pFunction D p.q)
    (hv : (z.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] w.toFun) :
    PParabolic.FunctionSpaces.Internal.IsZeroTracePair p D z.val := by
  have hw := (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := w.hasWeakGradient) hv.symm (fun _ => EventuallyEq.rfl))
  have heq := PParabolic.FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp p ho
    (fun i => (Lp.memLp z.val.snd).eval_piLp i) w.gradMemLp z.property hw
  refine ⟨w, hv, ?_⟩
  filter_upwards [Filter.eventually_all.mpr heq] with x hx
  apply PiLp.ext
  exact hx

private theorem smooth_positivePart_sub_positivePart_mem_zeroTrace
    (u a : PParabolic.Sobolev p ho) (ha : a.val ∈ PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p D) :
    PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (a - PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass u) ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p ho := by
  obtain ⟨f, hf, hfc, hfs, hfa⟩ := ha
  let up := PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartW1p p ho (PParabolic.FunctionSpaces.Internal.Replacement.Order.classWitness u)
  have hfm : MemLp f p.q (volume.restrict D) :=
    (hf.continuous.memLp_of_hasCompactSupport hfc).restrict D
  have hfg := PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (D := D) hf hfc
  have hneg : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => -up.toFun x) (fun x i => -up.grad x i) := by
    simpa only [neg_one_smul] using PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1 : ℝ) up.hasWeakGradient
  let raw : PParabolic.FunctionSpaces.W1pFunction D p.q :=
    { toFun := fun x => f x - up.toFun x
      grad := fun x i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i) - up.grad x i
      memLp := hfm.sub up.memLp
      gradMemLp := fun i => (hfg.eval_piLp i).sub (up.gradMemLp i)
      hasWeakGradient := by
        simpa only [sub_eq_add_neg, neg_one_smul, Pi.neg_apply, PParabolic.FunctionSpaces.smoothSpatialGradient] using
          PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp ho p hfm up.memLp.neg
            (fun i => hfg.eval_piLp i) (fun i => (up.gradMemLp i).neg)
            (PParabolic.FunctionSpaces.Internal.hasWeakGradientOn_supportedSmooth hf hfc hfs)
            hneg }
  let q := PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartW1p p ho raw
  have hqs : ∀ x ∈ D, x ∉ tsupport f → q.toFun x = 0 := by
    intro x _ hx
    change max (f x - max (u.val.fst x) 0) 0 = 0
    rw [image_eq_zero_of_notMem_tsupport hx, zero_sub,
      max_eq_right (neg_nonpos.mpr (le_max_right _ _))]
  obtain ⟨w, hwv, _⟩ := PParabolic.FunctionSpaces.Internal.Replacement.Order.exists_w10p_of_local_compactSupport p ho hfc.isCompact hfs q hqs
  apply PParabolic.Existence.Internal.Replacement.Order.isZeroTracePair_of_w10p_value _ w
  apply EventuallyEq.trans _ hwv.symm
  have hfval : (a.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] f := by
    rw [hfa]
    exact hfm.coeFn_toLp
  filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (a - PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass u),
    PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae u, Lp.coeFn_sub a.val.fst (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass u).val.fst,
    hfval] with x hx hux hsub hfx
  rw [hx]
  change max ((a.val.fst - (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass u).val.fst) x) 0 = q.toFun x
  rw [hsub, Pi.sub_apply, hux, hfx]
  rfl

/-- The positive part below a full nonnegative Sobolev function has genuine
zero trace. The full background is first truncated internally, so this map is
defined and continuous for every full Sobolev background. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.Order.positivePart_sub_positivePart_mem_zeroTrace (u a : PParabolic.Sobolev p ho)
    (ha : a ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p ho) :
    PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (a - PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass u) ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p ho := by
  have hc : IsClosed {a : PParabolic.Sobolev p ho |
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (a - PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass u) ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p ho} :=
    (PParabolic.FunctionSpaces.Internal.isClosed_zeroTraceSubspace p ho).preimage
      ((PParabolic.FunctionSpaces.Internal.Replacement.Order.continuous_positivePartClass (p := p) (ho := ho)).comp
        ((continuous_id : Continuous (fun a : PParabolic.Sobolev p ho => a)).sub continuous_const))
  have hs : {a : PParabolic.Sobolev p ho | a.val ∈ PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p D} ⊆
      {a : PParabolic.Sobolev p ho |
        PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (a - PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass u) ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p ho} := by
    intro a ha
    exact Wiener.Replacement.Order.smooth_positivePart_sub_positivePart_mem_zeroTrace u a ha
  have haClosure : a ∈ closure {a : PParabolic.Sobolev p ho | a.val ∈ PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p D} := by
    rwa [← PParabolic.FunctionSpaces.Internal.zeroTraceSubspace_eq_closure_supportedSmoothClasses p ho]
  exact closure_minimal hs hc haClosure

theorem _root_.PParabolic.Existence.Internal.Replacement.Order.positivePartClass_eq_of_nonneg (u : PParabolic.Sobolev p ho)
    (hu : ∀ᵐ x ∂volume.restrict D, 0 ≤ u.val.fst x) : PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass u = u := by
  apply PParabolic.Sobolev.value_injective p ho
  apply Lp.ext
  filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae u, hu] with x hx hnonneg
  rw [hx, max_eq_left hnonneg]

/-- Exact static order-ideal theorem on the original full/zero-trace carriers. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.Order.positivePart_sub_mem_zeroTrace (u a : PParabolic.Sobolev p ho)
    (hu : ∀ᵐ x ∂volume.restrict D, 0 ≤ u.val.fst x)
    (ha : a ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p ho) :
    PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (a - u) ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p ho := by
  have h := PParabolic.Existence.Internal.Replacement.Order.positivePart_sub_positivePart_mem_zeroTrace u a ha
  rwa [PParabolic.Existence.Internal.Replacement.Order.positivePartClass_eq_of_nonneg u hu] at h

end Wiener.Replacement.Order
