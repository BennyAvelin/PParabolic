/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.CutoffFieldData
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

/-- For the actual source graph and smooth cutoff, the literal value and
full product-gradient fields converge strongly on the source cylinder. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_cutoff_joint_entropy_limits {n : ℕ} (p : PParabolic.Exponent)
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
      (∀ᵐ z ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b, v z = ε → G z = 0) ∧
      Tendsto (fun δ : ℝ => eLpNorm (fun z => φ (z.1,z.2.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (v z) -
        φ (z.1,z.2.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (v z)) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b))
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
      Tendsto (fun δ : ℝ => eLpNorm (fun z =>
        (φ (z.1,z.2.val) • (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) (v z) • G z) +
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (v z) • PParabolic.FunctionSpaces.smoothSpatialGradient (fun x => φ (x,z.2.val)) z.1) -
        (φ (z.1,z.2.val) • ((if 0 < v z ∧ v z < ε then 1 / ε else 0) • G z) +
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (v z) • PParabolic.FunctionSpaces.smoothSpatialGradient (fun x => φ (x,z.2.val)) z.1)) p.q
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b)) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  let B : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → ℝ := fun z => φ (z.1,z.2.val)
  let K : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.HilbertVec n := fun z => PParabolic.FunctionSpaces.smoothSpatialGradient (fun x => φ (x,z.2.val)) z.1
  obtain ⟨hBm,hBp,hB2,⟨C,hC,hBb⟩,hK⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_cutoff_joint_fields hDb a b p.q φ hφ hcφ
  obtain ⟨v,G,hvm,hvp,hGp,hvs,hGs,hzero,hval,_hval2,_hK,_hG⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_joint_entropy_field_limits p hD hDb a b q hq hε B hBm hBp hB2 C hC hBb K hK
  refine ⟨v,G,hvm,hvp,hGp,hvs,hGs,hzero,?_,?_⟩
  · simpa only [B,mul_comm] using hval
  · exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_entropy_product_gradient_limit (inferInstance : Fact (1 ≤ p.q)).out ENNReal.ofReal_ne_top
      v hvm G hGp B hBm C hC hBb K hK hε hzero
end Wiener.Resolutivity.Dirichlet
end
