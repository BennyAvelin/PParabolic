/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.JointEntropyPrimitives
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

/-- The smooth entropy primitive converges against a bounded measurable
weight in the actual iterated spatial and time integrals. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_nested_entropy_primitive_limit {n : ℕ} {D : Set (PParabolic.Space n)}
    (hDb : Bornology.IsBounded D) {b T : ℝ} (Z : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (weight : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hweight : Measurable weight) (hbound : ∀ y, ‖weight y‖ ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x in D,
      weight (x,t) * (∫ r in (0 : ℝ)..(Z.interior t x), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    (∀ δ : ℝ, 0 < δ → Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x in D,
      weight (x,t) * (∫ r in (0 : ℝ)..(Z.interior t x), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
    Tendsto (fun δ : ℝ => ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x in D,
      weight (x,t) * (∫ r in (0 : ℝ)..(Z.interior t x), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r))
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (nhdsWithin 0 (Ioi 0))
      (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x in D,
        weight (x,t) * (∫ r in (0 : ℝ)..(Z.interior t x), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r))
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by
  obtain ⟨S,_hS,_hS2,hsec,_hprim,hweighted⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_joint_entropy_primitives hDb Z
  obtain ⟨hbase,hsmooth,hlim⟩ := hweighted weight C hC hweight hbound ε hε
  let K : (ℝ → ℝ) → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun h y => weight y * (∫ r in (0 : ℝ)..S y, h r)
  let J : (ℝ → ℝ) → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun h t => ∫ x in D,
    weight (x,t) * (∫ r in (0 : ℝ)..(Z.interior t x), h r)
  have heq (h : ℝ → ℝ) : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x in D, K h (x,t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure b T] J h := by
    filter_upwards [hsec] with t ht
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    simp only [K, hx]
  have hfb (h : ℝ → ℝ) (hh : Integrable (K h) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
      Integrable (J h) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∫ y, K h y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) = ∫ t, J h t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    have hf := PParabolic.FunctionSpaces.Internal.BochnerFoundations.bochner_fubini D b T (K h) hh
    exact ⟨hf.2.1.congr (heq h), hf.2.2.1.trans (integral_congr_ae (heq h))⟩
  have hb := hfb (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) hbase
  have hs : ∀ δ : ℝ, 0 < δ → Integrable (J (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∫ y, K (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
        ∫ t, J (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
    fun δ hδ => hfb _ (hsmooth δ hδ)
  refine ⟨hb.1, fun δ hδ => (hs δ hδ).1, ?_⟩
  rw [← hb.2]
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (hs δ hδ).2
end Wiener.Resolutivity.Dirichlet
end
