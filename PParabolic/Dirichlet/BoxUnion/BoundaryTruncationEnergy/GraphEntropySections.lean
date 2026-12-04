/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SourceCutoffDerivativeLimits
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Identified source-value and gradient sections identify both components
of the difference of the same graph-valued entropy tests. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_entropy_graph_difference_sections {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b ε δ : ℝ}
    (φ : PParabolic.Space n × ℝ → ℝ) (q w z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (v : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → ℝ) (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.HilbertVec n)
    (hvs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (fun x => v (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (q t).val.snd)
    (hGs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (fun x => G (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (q t).val.fst.val.snd)
    (hwv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ((w t).val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
      φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((q t).val.snd x))
    (hwg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ((w t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
      φ (x,t.val) • (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) ((q t).val.snd x) • (q t).val.fst.val.snd x) +
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((q t).val.snd x) • PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => φ (y,t.val)) x)
    (hzv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ((z t).val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
      φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((q t).val.snd x))
    (hzg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ((z t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
      φ (x,t.val) • (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) ((q t).val.snd x) • (q t).val.fst.val.snd x) +
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((q t).val.snd x) • PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => φ (y,t.val)) x) :
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (fun x => φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (v (x,t)) -
      φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (v (x,t))) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (w t-z t).val.fst.val.fst) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (fun x =>
      (φ (x,t.val) • (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) (v (x,t)) • G (x,t)) + PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (v (x,t)) • PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => φ (y,t.val)) x) -
      (φ (x,t.val) • (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (v (x,t)) • G (x,t)) + PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (v (x,t)) • PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => φ (y,t.val)) x))
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (w t-z t).val.fst.val.snd) := by
  constructor
  · filter_upwards [hvs,hwv,hzv] with t ht hw' hz'
    have hsub := Lp.coeFn_sub (w t).val.fst.val.fst (z t).val.fst.val.fst
    filter_upwards [ht,hw',hz',hsub] with x hx hwx hzx hs
    change _ = ((w t).val.fst.val.fst - (z t).val.fst.val.fst : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) x
    rw [hs,Pi.sub_apply,hwx,hzx,hx]
  · filter_upwards [hvs,hGs,hwg,hzg] with t hvt hGt hw' hz'
    have hsub := Lp.coeFn_sub (w t).val.fst.val.snd (z t).val.fst.val.snd
    filter_upwards [hvt,hGt,hw',hz',hsub] with x hvx hGx hwx hzx hs
    change _ = ((w t).val.fst.val.snd - (z t).val.fst.val.snd : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) x
    rw [hs,Pi.sub_apply,hwx,hzx,hvx,hGx]
end Wiener.Resolutivity.Dirichlet
end
