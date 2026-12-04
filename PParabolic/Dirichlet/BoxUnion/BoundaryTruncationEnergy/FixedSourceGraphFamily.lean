/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SmoothGraphFamily
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SourceSmoothGraphValue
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

/-- A fixed source lift, positive graph and limiting source test supply one
smooth source-value family converging in the whole mixed graph norm. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_fixed_source_entropy_graph_family {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b ε k : ℝ} (hε : 0 < ε) (F F₀ : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u q z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (L : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hqmem : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (hzmem : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => F₀.toFun (x,t.val))
    (hq : ∀ t, (q t).val.snd = Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) + L.interior t))
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
    (hnear : ∀ y ∈ tsupport φ, y ∈ closure D ×ˢ Icc a b → F₀.toFun =ᶠ[𝓝 y] fun y => F.toFun y-k)
    (hzv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ((z t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
      φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((u t).val.snd x + F.toFun (x,t.val)-k)) :
    ∃ w : ℝ → PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
      (∀ δ : ℝ, 0 < δ → MemLp (w δ) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
      (∀ δ : ℝ, 0 < δ → ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ((w δ t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((u t).val.snd x + F.toFun (x,t.val)-k)) ∧
      (∀ δ : ℝ, 0 < δ → ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ((w δ t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((q t).val.snd x)) ∧
      (∀ δ : ℝ, 0 < δ → ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ((w δ t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,t.val) • (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) ((q t).val.snd x) • (q t).val.fst.val.snd x) +
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((q t).val.snd x) • PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => φ (y,t.val)) x) ∧
      Tendsto (fun δ : ℝ => eLpNorm (fun t => w δ t-z t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  have hzq := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_limiting_test_graph_value p hD F F₀ u q z L hL hq φ hnear hzv
  obtain ⟨w,hwmem,hwq,hwg,hlim⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_smooth_entropy_graph_family p hD hDb hε q z hqmem hzmem φ hφ hcφ hzq
  have hwsrc (δ : ℝ) (hδ : 0 < δ) := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_smooth_test_original_value p hD hε hδ F F₀ u q (w δ) L hL hq φ hnear (hwq δ hδ)
  exact ⟨w,hwmem,hwsrc,hwq,hwg,hlim⟩
end Wiener.Resolutivity.Dirichlet
end
