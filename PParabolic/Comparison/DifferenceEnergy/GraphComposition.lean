/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.PowerTrace
public import PParabolic.Comparison.DifferenceEnergy.ZeroTraceL2
public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Continuity
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener

/-- Literal value and physical-gradient composition of the genuine mixed graph. -/
@[expose] def _root_.PParabolic.Comparison.Internal.mixedGraphComposition {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) (hF0 : F 0 = 0)
    (A : ℝ) (hA : ∀ s, |deriv F s| ≤ A) (z : PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) :
    PParabolic.Comparison.Internal.zeroTraceL2Graph p hD := by
  let hv := PParabolic.FunctionSpaces.Internal.memLp_comp_of_global_deriv_bound (Lp.memLp z.val.1.val.fst) hF hF0 hA
  let hg := PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound (Lp.memLp z.val.1.val.fst).aestronglyMeasurable
    (Lp.memLp z.val.1.val.snd) hF hA
  let h2 := PParabolic.FunctionSpaces.Internal.memLp_comp_of_global_deriv_bound (Lp.memLp z.val.2) hF hF0 hA
  let P : PParabolic.FunctionSpaces.SobolevLpPair p D := WithLp.toLp p.q
    (hv.toLp (fun x => F (z.val.1.val.fst x)),
      hg.toLp (fun x => deriv F (z.val.1.val.fst x) • z.val.1.val.snd x))
  have htrace : P ∈ PParabolic.FunctionSpaces.zeroTraceGraph p hD := by
    obtain ⟨u,huv,hug⟩ := z.val.1.property
    obtain ⟨v,hvv,hvg⟩ := PParabolic.Comparison.Internal.exists_w10p_comp_c1_open D hD p u F hF hF0 A hA
    refine ⟨v,?_,?_⟩
    · exact hv.coeFn_toLp.trans ((huv.fun_comp F).trans (Eventually.of_forall fun x =>
        congrArg (fun f : PParabolic.Space n → ℝ => f x) hvv.symm))
    · refine hg.coeFn_toLp.trans ?_
      filter_upwards [huv,hug] with x hx hxg
      change deriv F (z.val.1.val.fst x) • z.val.1.val.snd x = PParabolic.HilbertVec.ofVec (v.grad x)
      rw [hx,hxg,hvg]
      rfl
  refine ⟨(⟨P,htrace⟩,h2.toLp (fun x => F (z.val.2 x))),?_⟩
  have hz : (z.val.1.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] z.val.2 := z.property
  exact hv.coeFn_toLp.trans ((hz.fun_comp F).trans h2.coeFn_toLp.symm)

/-- The composition uses the original actual L2 value. -/
theorem _root_.PParabolic.Comparison.Internal.mixedGraphComposition_value {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) (hF0 : F 0 = 0)
    (A : ℝ) (hA : ∀ s, |deriv F s| ≤ A) (z : PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) :
    ((PParabolic.Comparison.Internal.mixedGraphComposition p hD F hF hF0 A hA z).val.2 : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
      (fun x => F (z.val.2 x)) :=
  (PParabolic.FunctionSpaces.Internal.memLp_comp_of_global_deriv_bound (Lp.memLp z.val.2) hF hF0 hA).coeFn_toLp

/-- The composition retains its literal physical spatial chain rule. -/
theorem _root_.PParabolic.Comparison.Internal.mixedGraphComposition_gradient {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) (hF0 : F 0 = 0)
    (A : ℝ) (hA : ∀ s, |deriv F s| ≤ A) (z : PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) :
    ((PParabolic.Comparison.Internal.mixedGraphComposition p hD F hF hF0 A hA z).val.1.val.snd : PParabolic.Space n → PParabolic.HilbertVec n)
      =ᵐ[volume.restrict D] (fun x => deriv F (z.val.2 x) • z.val.1.val.snd x) := by
  have he := (PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound (Lp.memLp z.val.1.val.fst).aestronglyMeasurable
    (Lp.memLp z.val.1.val.snd) hF hA).coeFn_toLp
  refine he.trans ?_
  filter_upwards [z.property] with x hx
  rw [hx]
end Wiener
