/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SourceLimitGraphValue
public section
noncomputable section
open Set Filter MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The fixed source positive graph and its identified smooth tests converge
in the full mixed graph time norm to the original limiting test. -/
private theorem dd36_source_entropy_graph_convergence {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b ε k : ℝ} (hε : 0 < ε)
    (F F₀ : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hqmem : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (L : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => F₀.toFun (x,t.val))
    (hq : ∀ t, (q t).val.snd = Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) + L.interior t))
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
    (hnear : ∀ y ∈ tsupport φ, y ∈ closure D ×ˢ Icc a b → F₀.toFun =ᶠ[𝓝 y] fun y => F.toFun y-k)
    (w : ℝ → PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hzmem : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hwmem : ∀ δ : ℝ, 0 < δ → MemLp (w δ) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hwv : ∀ δ : ℝ, 0 < δ → ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((w δ t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((q t).val.snd x))
    (hwg : ∀ δ : ℝ, 0 < δ → ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((w δ t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,t.val) • (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) ((q t).val.snd x) • (q t).val.fst.val.snd x) +
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((q t).val.snd x) • PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => φ (y,t.val)) x)
    (hzv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ((z t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
      φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((u t).val.snd x + F.toFun (x,t.val)-k)) :
    Tendsto (fun δ : ℝ => eLpNorm (fun t => w δ t - z t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  have hzq := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_limiting_test_graph_value p hD F F₀ u q z L hL hq φ hnear hzv
  have hzid := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_limiting_entropy_graph_identity p hD hDb hε φ hφ hcφ q z hzq
  have hwvp : ∀ δ : ℝ, 0 < δ → ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((w δ t).val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((q t).val.snd x) := by
    intro δ hδ
    filter_upwards [hwv δ hδ] with t ht
    have hc : ((w δ t).val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (w δ t).val.snd := (w δ t).property
    exact hc.trans ht
  exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_graph_entropy_convergence p hD hDb a b q hqmem hε φ hφ hcφ w z hzmem hwmem hwvp hwg hzid.1 hzid.2
end Wiener.Resolutivity.Dirichlet
end
