/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.JointGradientLevels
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

/-- The source-cutoff value and full product-gradient converge to the literal
limiting entropy slope and its literal derivative, for the same source graph. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_cutoff_literal_entropy_limits {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a b : ℝ) (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) {ε : ℝ} (hε : 0 < ε)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) :
    ∃ (v : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → ℝ)
      (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.HilbertVec n),
      Measurable v ∧ MemLp v p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) ∧
      MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (fun x => v (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (q t).val.snd) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (fun x => G (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (q t).val.fst.val.snd) ∧
      Tendsto (fun δ : ℝ => eLpNorm (fun z => φ (z.1,z.2.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (v z) -
        φ (z.1,z.2.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (v z)) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b))
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
      Tendsto (fun δ : ℝ => eLpNorm (fun z =>
        (φ (z.1,z.2.val) • (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) (v z) • G z) +
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (v z) • PParabolic.FunctionSpaces.smoothSpatialGradient (fun x => φ (x,z.2.val)) z.1) -
        (φ (z.1,z.2.val) • (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (v z) • G z) +
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (v z) • PParabolic.FunctionSpaces.smoothSpatialGradient (fun x => φ (x,z.2.val)) z.1)) p.q
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b)) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  obtain ⟨v,G,hvm,hvp,hGp,hvs,hGs,hzero,hval,hgrad⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_cutoff_joint_entropy_limits p hD hDb a b q hq hε φ hφ hcφ
  have hz0 := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_joint_source_gradient_level p hD hDb q v hvm G hGp hvs hGs 0
  have heq : ∀ᵐ z ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b,
      deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (v z) • G z = (if 0 < v z ∧ v z < ε then 1 / ε else 0) • G z := by
    filter_upwards [hz0,hzero] with z hz he
    exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_entropySlope_derivative_times_gradient hε (v z) (G z) hz he
  refine ⟨v,G,hvm,hvp,hGp,hvs,hGs,hval,?_⟩
  apply hgrad.congr'
  filter_upwards with δ
  apply eLpNorm_congr_ae
  filter_upwards [heq] with z hz
  rw [hz]
end Wiener.Resolutivity.Dirichlet
end
