/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.MeasurableJointLevel
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.WeightedEntropyFieldLimit
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EntropyValueFieldLimit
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

/-- All three product-rule fields for the same source graph converge strongly,
and the source value field also converges in L2. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_joint_entropy_field_limits {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a b : ℝ) (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) {ε : ℝ} (hε : 0 < ε)
    (B : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → ℝ) (hBm : Measurable B)
    (hBp : MemLp B p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b))
    (hB2 : MemLp B 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b))
    (C : ℝ) (hC : 0 ≤ C) (hBb : ∀ z, ‖B z‖ ≤ C)
    (K : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.HilbertVec n)
    (hK : MemLp K p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b)) :
    ∃ (v : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → ℝ)
      (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.HilbertVec n),
      Measurable v ∧ MemLp v p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) ∧
      MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (fun x => v (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (q t).val.snd) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (fun x => G (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (q t).val.fst.val.snd) ∧
      (∀ᵐ z ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b, v z = ε → G z = 0) ∧
      Tendsto (fun δ : ℝ => eLpNorm (fun z => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (v z) * B z -
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (v z) * B z) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b))
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
      Tendsto (fun δ : ℝ => eLpNorm (fun z => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (v z) * B z -
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (v z) * B z) 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b))
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
      Tendsto (fun δ : ℝ => eLpNorm (fun z => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (v z) • K z -
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (v z) • K z) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b))
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
      Tendsto (fun δ : ℝ => eLpNorm (fun z =>
        B z • (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) (v z) • G z) -
        B z • ((if 0 < v z ∧ v z < ε then 1 / ε else 0) • G z)) p.q
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b)) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  obtain ⟨v,G,hvm,hvp,hGp,hvs,hGs,hzero⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_measurable_graph_joint_level_zero p hD hDb a b q hq ε
  have hq0 : p.q ≠ 0 := (ENNReal.ofReal_pos.mpr p.pos).ne'
  have hqt : p.q ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨v,G,hvm,hvp,hGp,hvs,hGs,hzero,?_,?_,?_,?_⟩
  · simpa only [smul_eq_mul] using PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_entropy_value_field_limit hq0 hqt v hvm B hBp hε
  · simpa only [smul_eq_mul] using PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_entropy_value_field_limit (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) v hvm B hB2 hε
  · exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_entropy_value_field_limit hq0 hqt v hvm K hK hε
  · exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_weighted_entropy_gradient_field_limit hq0 hqt v hvm G hGp B hBm C hC hBb hε hzero
end Wiener.Resolutivity.Dirichlet
end
