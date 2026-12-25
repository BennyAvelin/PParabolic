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


/-! Continuous positive part on genuine full Sobolev AE classes. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Function
open scoped ENNReal ContDiff
namespace Wiener.Replacement.Order
open SobolevTruncation

variable {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {ho : IsOpen D}

def _root_.PParabolic.FunctionSpaces.Internal.Replacement.Order.classWitness (z : PParabolic.Sobolev p ho) : PParabolic.FunctionSpaces.W1pFunction D p.q where
  toFun := z.val.fst
  grad := fun x => (z.val.snd x).toVec
  memLp := Lp.memLp z.val.fst
  gradMemLp := fun i => (Lp.memLp z.val.snd).eval_piLp i
  hasWeakGradient := z.property

def _root_.PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (z : PParabolic.Sobolev p ho) : PParabolic.Sobolev p ho := by
  let f : PParabolic.Space n → ℝ := fun x => max (z.val.fst x) 0
  let g : PParabolic.Space n → PParabolic.HilbertVec n := PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 (z.val.fst : PParabolic.Space n → ℝ)
    (z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n)
  have hf : MemLp f p.q (volume.restrict D) := by
    simpa only [PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart, sub_zero, neg_zero, max_self] using
      PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_centeredPositivePart (Lp.memLp z.val.fst) 0
  have hg : MemLp g p.q (volume.restrict D) :=
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient (Lp.memLp z.val.fst).aestronglyMeasurable (Lp.memLp z.val.snd) 0
  refine ⟨WithLp.toLp p.q (hf.toLp f, hg.toLp g), ?_⟩
  have hw : PParabolic.FunctionSpaces.HasWeakGradientOn D f (fun x => (g x).toVec) := by
    have h := PParabolic.FunctionSpaces.Internal.Replacement.Order.local_positivePart_weakGradient p ho (PParabolic.FunctionSpaces.Internal.Replacement.Order.classWitness z)
    apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := h) EventuallyEq.rfl)
    intro i
    filter_upwards with x
    change (if 0 < z.val.fst x then (z.val.snd x).toVec i else 0) = (g x).toVec i
    simp only [g, PParabolic.FunctionSpaces.SobolevTruncation.levelGradient, indicator_apply, mem_ofPred_eq]
    split_ifs <;> rfl
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hw) hf.coeFn_toLp.symm)
  intro i
  filter_upwards [hg.coeFn_toLp] with x hx
  exact congrArg (fun a : PParabolic.HilbertVec n => a i) hx.symm

theorem _root_.PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (z : PParabolic.Sobolev p ho) :
    ((PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass z).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
      (fun x => max (z.val.fst x) 0) := by
  have hf : MemLp (fun x => max (z.val.fst x) 0) p.q (volume.restrict D) := by
    simpa only [PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart, sub_zero, neg_zero, max_self] using
      PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_centeredPositivePart (Lp.memLp z.val.fst) 0
  exact hf.coeFn_toLp

theorem _root_.PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_ae (z : PParabolic.Sobolev p ho) :
    ((PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass z).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
      PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 (z.val.fst : PParabolic.Space n → ℝ) (z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) :=
  (PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient (Lp.memLp z.val.fst).aestronglyMeasurable (Lp.memLp z.val.snd) 0).coeFn_toLp

theorem _root_.PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_norm_le (z : PParabolic.Sobolev p ho) :
    ‖(PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass z).val.snd‖ ≤ ‖z.val.snd‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_ae z)]
  exact ENNReal.toReal_mono (Lp.memLp z.val.snd).eLpNorm_ne_top
    (PParabolic.FunctionSpaces.Internal.SobolevTruncation.eLpNorm_levelGradient_le 0 (z.val.fst : PParabolic.Space n → ℝ) (z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n)
          (Lp.aestronglyMeasurable z.val.fst) (Lp.aestronglyMeasurable z.val.snd))

/-- Full local Sobolev truncation is continuous in the original p-product norm. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Replacement.Order.continuous_positivePartClass : Continuous (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (p := p) (ho := ho)) := by
  apply continuous_iff_seqContinuous.2
  intro zs z hseq
  have hv : Tendsto (fun k => (zs k).val.fst) atTop (𝓝 z.val.fst) :=
    (((WithLp.continuous_fst p.q _ _).comp continuous_subtype_val).tendsto z).comp hseq
  have hg : Tendsto (fun k => (zs k).val.snd) atTop (𝓝 z.val.snd) :=
    (((WithLp.continuous_snd p.q _ _).comp continuous_subtype_val).tendsto z).comp hseq
  have ht := PParabolic.FunctionSpaces.Internal.Replacement.Order.local_positivePart_tendsto p ho (Lp.memLp z.val.fst) (Lp.memLp z.val.snd)
    z.property (fun k => (Lp.memLp (zs k).val.fst).aestronglyMeasurable)
    (fun k => (Lp.memLp (zs k).val.snd).aestronglyMeasurable)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hv)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hg)
  have htv : Tendsto (fun k => (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (zs k)).val.fst)
      atTop (𝓝 (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass z).val.fst) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2
    apply ht.1.congr
    intro k
    exact eLpNorm_congr_ae
      ((PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (zs k)).sub (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae z)).symm
  have htg : Tendsto (fun k => (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (zs k)).val.snd)
      atTop (𝓝 (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass z).val.snd) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2
    apply ht.2.congr
    intro k
    exact eLpNorm_congr_ae
      ((PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_ae (zs k)).sub (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_ae z)).symm
  apply tendsto_subtype_rng.mpr
  exact ((WithLp.homeomorphProd p.q _ _).symm.continuous.tendsto _).comp
    (htv.prodMk_nhds htg)

end Wiener.Replacement.Order
