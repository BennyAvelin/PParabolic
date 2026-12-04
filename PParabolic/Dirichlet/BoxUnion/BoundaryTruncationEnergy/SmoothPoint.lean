/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SmoothMixed
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Every mixed graph element has a smooth composition in the same graph,
with the exact value and chain gradient. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_graph_smooth_point {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (q : PParabolic.MixedGraph p hD)
    (h : ℝ → ℝ) (hc : ContDiff ℝ (⊤ : ℕ∞) h) (hzero : h 0 = 0)
    (C : ℝ) (hbound : ∀ r, |deriv h r| ≤ C) :
    ∃ w : PParabolic.MixedGraph p hD,
      ((w.val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => h (q.val.snd x)) ∧
      ((w.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        deriv h (q.val.snd x) • q.val.fst.val.snd x) := by
  obtain ⟨v,hv,hvg⟩ := q.val.fst.property
  obtain ⟨z,hz,hzg⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_comp_smooth p v hc hzero hbound
  have hcoh : (q.val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] q.val.snd := q.property
  have hvq : v.toFun =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] q.val.snd := hv.symm.trans hcoh
  let lip := PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound (hc.of_le (by simp)) hbound
  let H : PParabolic.FunctionSpaces.ValueLp D := lip.compLp hzero q.val.snd
  have hH : (H : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => h (q.val.snd x) :=
    lip.coeFn_compLp hzero q.val.snd
  have hzval : z.toFun =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (H : PParabolic.Space n → ℝ) := by
    filter_upwards [hvq,hH] with x hvx hHx
    rw [hz]
    dsimp only
    rw [hvx,hHx]
  have hz2 : MemLp z.toFun 2 (PParabolic.FunctionSpaces.spatialMeasure D) := (Lp.memLp H).ae_eq hzval.symm
  let E := PParabolic.FunctionSpaces.EnergySpace.ofWitness p z hz2
  let w := PParabolic.FunctionSpaces.Internal.energyToSourceMixedGraph p hD E
  refine ⟨w, ?_, ?_⟩
  · change (E.value : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] _
    exact (PParabolic.FunctionSpaces.EnergySpace.value_ofWitness p z hz2).trans (hzval.trans hH)
  · change (E.gradient : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] _
    filter_upwards [PParabolic.FunctionSpaces.EnergySpace.gradient_ofWitness p z hz2, hvq, hvg] with x hx hvx hg
    rw [hx,hzg]
    dsimp only
    rw [hvx,hg]
    rfl

end Wiener.Resolutivity.Dirichlet
end
