/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates.Graph
import PParabolic.Dirichlet.BoxUnion.LocalGradientStability
import PParabolic.FunctionSpaces.Sobolev.Multiplier.CutoffMap
public import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener
open scoped Topology ENNReal
namespace Wiener.Resolutivity.Dirichlet

private theorem dd51_withLp_pair_norm_le
    {α β : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [NormedAddCommGroup β] [NormedSpace ℝ β] (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (z : WithLp r (α × β)) : ‖z‖ ≤ ‖z.fst‖ + ‖z.snd‖ := by
  have hsplit : z = WithLp.toLp r (z.fst, (0 : β)) +
      WithLp.toLp r ((0 : α), z.snd) := by
    apply WithLp.ofLp_injective r
    rw [WithLp.ofLp_add]
    apply Prod.ext <;> simp
  calc
    ‖z‖ = ‖WithLp.toLp r (z.fst, (0 : β)) +
        WithLp.toLp r ((0 : α), z.snd)‖ := congrArg norm hsplit
    _ ≤ ‖WithLp.toLp r (z.fst, (0 : β))‖ +
        ‖WithLp.toLp r ((0 : α), z.snd)‖ :=
          norm_add_le (WithLp.toLp r (z.fst, (0 : β)))
            (WithLp.toLp r ((0 : α), z.snd))
    _ = ‖z.fst‖ + ‖z.snd‖ := by
      simp only [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]


private theorem dd51_cutoffPair_value_norm_le
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (Cq : ℝ) (hbound : ∀ x, ‖q x‖ ≤ Cq)
    (z : PParabolic.Sobolev p hD) :
    ‖(PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair z q hq hcq).fst‖ ≤
      Cq * ‖z.val.fst‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_value_ae z q hq hcq] with x hx
  change ‖(PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair z q hq hcq).fst x‖ ≤
    Cq * ‖z.val.fst x‖
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)


private theorem dd51_cutoffPair_gradient_norm_le
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (Cq Cg : ℝ)
    (hqbound : ∀ x, ‖q x‖ ≤ Cq)
    (hgBound : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient q x‖ ≤ Cg)
    (z : PParabolic.Sobolev p hD) :
    ‖(PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair z q hq hcq).snd‖ ≤
      Cq * ‖z.val.snd‖ + Cg * ‖z.val.fst‖ := by
  let fMem := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.memLp_cutoff_principal z hq hcq
  let gMem := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.memLp_cutoff_error z hq hcq
  let f : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    fMem.toLp (fun x => q x • z.val.snd x)
  let g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    gMem.toLp (fun x => z.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient q x)
  have hgrad : (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair z q hq hcq).snd = f + g := by
    change (fMem.add gMem).toLp _ = _
    exact MemLp.toLp_add fMem gMem
  have hf : ‖f‖ ≤ Cq * ‖z.val.snd‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [fMem.coeFn_toLp] with x hx
    change ‖f x‖ ≤ Cq * ‖z.val.snd x‖
    rw [hx, norm_smul]
    exact mul_le_mul_of_nonneg_right (hqbound x) (norm_nonneg _)
  have hg : ‖g‖ ≤ Cg * ‖z.val.fst‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [gMem.coeFn_toLp] with x hx
    change ‖g x‖ ≤ Cg * ‖z.val.fst x‖
    rw [hx, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hgBound x) (norm_nonneg _)
  calc
    ‖(PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair z q hq hcq).snd‖ = ‖f + g‖ := by rw [hgrad]
    _ ≤ ‖f‖ + ‖g‖ := norm_add_le _ _
    _ ≤ Cq * ‖z.val.snd‖ + Cg * ‖z.val.fst‖ := add_le_add hf hg


/-- The mixed source graph inherits the standard value-and-gradient multiplier bound. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_mixed_graph_multiplier_bound {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (Cq Cg : ℝ) (hCq : 0 ≤ Cq) (hCg : 0 ≤ Cg)
    (hqbound : ∀ x, ‖q x‖ ≤ Cq)
    (hgBound : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient q x‖ ≤ Cg)
    (z v : PParabolic.MixedGraph p hD)
    (hv : ((v.val.snd : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => q x * z.val.snd x)
    (hgrad : (v.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => q x • z.val.fst.val.snd x + z.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient q x) :
    ‖v‖ ≤ (3 * Cq + Cg) * ‖z‖ := by
  let Z : PParabolic.Sobolev p hD := PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD z
  have hZv : (Z.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.val.snd := z.property
  have hvalue : v.val.fst.val.fst = (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair Z q hq hcq).fst := by
    apply Lp.ext
    filter_upwards [v.property,hv,hZv,PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_value_ae Z q hq hcq] with x hvp hvx hzx hcx
    rw [hvp,hvx,hcx,hzx]
  have hsob : v.val.fst.val = PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair Z q hq hcq := by
    apply WithLp.ofLp_injective p.q
    apply Prod.ext
    · exact hvalue
    · apply Lp.ext
      filter_upwards [hgrad, PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_gradient_ae Z q hq hcq] with x hx hy
      change v.val.fst.val.snd x = (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair Z q hq hcq).snd x
      exact hx.trans hy.symm
  have hvp := Wiener.Resolutivity.Dirichlet.dd51_cutoffPair_value_norm_le p hD q hq hcq Cq hqbound Z
  have hvg := Wiener.Resolutivity.Dirichlet.dd51_cutoffPair_gradient_norm_le p hD q hq hcq Cq Cg hqbound hgBound Z
  have hv2 : ‖v.val.snd‖ ≤ Cq * ‖z.val.snd‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hv] with x hx
    rw [hx, norm_mul]
    exact mul_le_mul_of_nonneg_right (hqbound x) (norm_nonneg _)
  have hvnorm : ‖v.val.fst‖ ≤ ‖v.val.fst.val.fst‖ + ‖v.val.fst.val.snd‖ :=
    Wiener.Resolutivity.Dirichlet.dd51_withLp_pair_norm_le p.q v.val.fst.val
  have hZnorm : ‖Z‖ = ‖z.val.fst‖ := rfl
  have hzbound : ‖Z‖ ≤ ‖z‖ := by
    rw [hZnorm, PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm p hD z]
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hzp : ‖Z.val.fst‖ ≤ ‖z‖ := (WithLp.norm_fst_le _ Z.val).trans hzbound
  have hzg : ‖Z.val.snd‖ ≤ ‖z‖ := (WithLp.norm_snd_le _ Z.val).trans hzbound
  have hz2 : ‖z.val.snd‖ ≤ ‖z‖ := by
    rw [PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm p hD z]
    exact le_add_of_nonneg_left (norm_nonneg _)
  rw [PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm p hD v]
  calc
    _ ≤ (‖v.val.fst.val.fst‖ + ‖v.val.fst.val.snd‖) + ‖v.val.snd‖ := add_le_add hvnorm le_rfl
    _ ≤ Cq * ‖Z.val.fst‖ + (Cq * ‖Z.val.snd‖ + Cg * ‖Z.val.fst‖) + Cq * ‖z.val.snd‖ := by
      rw [hsob]
      exact add_le_add (add_le_add hvp hvg) hv2
    _ ≤ Cq * ‖z‖ + (Cq * ‖z‖ + Cg * ‖z‖) + Cq * ‖z‖ := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hzp hCq)
        (add_le_add (mul_le_mul_of_nonneg_left hzg hCq) (mul_le_mul_of_nonneg_left hzp hCg)))
        (mul_le_mul_of_nonneg_left hz2 hCq)
    _ = _ := by ring

end Wiener.Resolutivity.Dirichlet
end
