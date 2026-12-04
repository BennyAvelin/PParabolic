/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SmoothVectorTest
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.LimitTestGraphIdentity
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

/-- One source graph and one limiting test determine a family of smooth
entropy tests with full mixed-graph convergence for every positive parameter. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_smooth_entropy_graph_family {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b ε : ℝ} (hε : 0 < ε)
    (q z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
    (hzv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ((z t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
      φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((q t).val.snd x)) :
    ∃ w : ℝ → PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
      (∀ δ : ℝ, 0 < δ → MemLp (w δ) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
      (∀ δ : ℝ, 0 < δ → ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ((w δ t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((q t).val.snd x)) ∧
      (∀ δ : ℝ, 0 < δ → ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ((w δ t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,t.val) • (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) ((q t).val.snd x) • (q t).val.fst.val.snd x) +
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((q t).val.snd x) • PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => φ (y,t.val)) x) ∧
      Tendsto (fun δ : ℝ => eLpNorm (fun t => w δ t-z t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  classical
  have hex (δ : ℝ) : ∃ v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD, 0 < δ →
      MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ((v t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((q t).val.snd x)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ((v t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,t.val) • (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) ((q t).val.snd x) • (q t).val.fst.val.snd x) +
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((q t).val.snd x) • PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => φ (y,t.val)) x) := by
    by_cases hδ : 0 < δ
    · obtain ⟨v,hv,hvv,hvg⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_smooth_entropy_vector_test p hD hDb hε hδ q hq φ hφ hcφ
      exact ⟨v,fun _ => ⟨hv,hvv,hvg⟩⟩
    · exact ⟨0,fun h => (hδ h).elim⟩
  choose w hw using hex
  have hwmem : ∀ δ : ℝ, 0 < δ → MemLp (w δ) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := fun δ hδ => (hw δ hδ).1
  have hwv : ∀ δ : ℝ, 0 < δ → ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ((w δ t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((q t).val.snd x) := fun δ hδ => (hw δ hδ).2.1
  have hwg : ∀ δ : ℝ, 0 < δ → ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ((w δ t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,t.val) • (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) ((q t).val.snd x) • (q t).val.fst.val.snd x) +
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((q t).val.snd x) • PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => φ (y,t.val)) x := fun δ hδ => (hw δ hδ).2.2
  have hwvp : ∀ δ : ℝ, 0 < δ → ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ((w δ t).val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((q t).val.snd x) := by
    intro δ hδ
    filter_upwards [hwv δ hδ] with t ht
    have hc : ((w δ t).val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (w δ t).val.snd := (w δ t).property
    exact hc.trans ht
  have hzid := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_limiting_entropy_graph_identity p hD hDb hε φ hφ hcφ q z hzv
  exact ⟨w,hwmem,hwv,hwg,PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_graph_entropy_convergence p hD hDb a b q hq hε φ hφ hcφ w z hz hwmem hwvp hwg hzid.1 hzid.2⟩
end Wiener.Resolutivity.Dirichlet
end
