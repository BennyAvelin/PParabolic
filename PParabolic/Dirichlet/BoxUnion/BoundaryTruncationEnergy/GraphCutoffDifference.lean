/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.GraphMultiplierBound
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

/-- Difference of two cutoffs applied to the same graph element. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_graph_difference_cutoffs {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (q₀ q₁ : PParabolic.Space n → ℝ) (hq₀ : ContDiff ℝ 1 q₀) (hq₁ : ContDiff ℝ 1 q₁)
    (hc₀ : HasCompactSupport q₀) (hc₁ : HasCompactSupport q₁)
    (z r s : PParabolic.MixedGraph p hD)
    (hrv : (r.val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => q₀ x * z.val.snd x)
    (hsv : (s.val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => q₁ x * z.val.snd x)
    (hrg : (r.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
      q₀ x • z.val.fst.val.snd x + z.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient q₀ x)
    (hsg : (s.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
      q₁ x • z.val.fst.val.snd x + z.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient q₁ x)
    (Cq Cg : ℝ) (hCq : 0 ≤ Cq) (hCg : 0 ≤ Cg)
    (hqbound : ∀ x, ‖q₀ x - q₁ x‖ ≤ Cq)
    (hgbound : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient q₀ x - PParabolic.FunctionSpaces.smoothSpatialGradient q₁ x‖ ≤ Cg) :
    ‖r - s‖ ≤ (3 * Cq + Cg) * ‖z‖ := by
  let q := q₀ - q₁
  have hq : ContDiff ℝ 1 q := hq₀.sub hq₁
  have hcq : HasCompactSupport q := hc₀.sub hc₁
  have hgradq (x : PParabolic.Space n) : PParabolic.FunctionSpaces.smoothSpatialGradient q x =
      PParabolic.FunctionSpaces.smoothSpatialGradient q₀ x - PParabolic.FunctionSpaces.smoothSpatialGradient q₁ x := by
    apply PiLp.ext
    intro i
    change fderiv ℝ q x (PParabolic.FunctionSpaces.Internal.basisVec i) = fderiv ℝ q₀ x (PParabolic.FunctionSpaces.Internal.basisVec i) - fderiv ℝ q₁ x (PParabolic.FunctionSpaces.Internal.basisVec i)
    change fderiv ℝ (q₀ - q₁) x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
    rw [fderiv_sub (hq₀.differentiable (by norm_num) x) (hq₁.differentiable (by norm_num) x)]
    rfl
  apply PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_mixed_graph_multiplier_bound p hD q hq hcq Cq Cg hCq hCg hqbound
    (fun x => by rw [hgradq]; exact hgbound x) z (r-s)
  · filter_upwards [hrv,hsv,Lp.coeFn_sub r.val.snd s.val.snd] with x hr hs hsub
    change (r.val.snd - s.val.snd) x = q x * z.val.snd x
    rw [hsub, Pi.sub_apply,hr,hs]
    simp only [q,Pi.sub_apply,sub_mul]
  · filter_upwards [hrg,hsg,Lp.coeFn_sub r.val.fst.val.snd s.val.fst.val.snd] with x hr hs hsub
    change (r.val.fst.val.snd - s.val.fst.val.snd) x =
      q x • z.val.fst.val.snd x + z.val.fst.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient q x
    rw [hsub,Pi.sub_apply,hr,hs,hgradq]
    simp only [q,Pi.sub_apply,sub_smul,smul_sub]
    abel

end Wiener.Resolutivity.Dirichlet
end
