/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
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

/-- The literal source limiting test is the entropy of the same fixed
positive graph q on the support of the fixed cutoff. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_limiting_test_graph_value {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b ε k : ℝ}
    (F F₀ : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u q z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (L : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => F₀.toFun (x,t.val))
    (hq : ∀ t, (q t).val.snd = Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) + L.interior t))
    (φ : PParabolic.Space n × ℝ → ℝ)
    (hnear : ∀ y ∈ tsupport φ, y ∈ closure D ×ˢ Icc a b →
      F₀.toFun =ᶠ[𝓝 y] fun y => F.toFun y-k)
    (hz : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ((z t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
      φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((u t).val.snd x + F.toFun (x,t.val)-k)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ((z t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
      φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((q t).val.snd x) := by
  filter_upwards [hz] with t ht
  have hqv := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.ordered_positive_graph_value_ae p hD F₀ (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    (u t) (q t) (L.interior t) (hL (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (hq t)
  filter_upwards [ht,hqv,ae_restrict_mem hD.measurableSet] with x hx hqx hxD
  by_cases hφx : φ (x,t.val) = 0
  · simp only [hφx, zero_mul] at hx ⊢
    exact hx
  · have hsup : (x,t.val) ∈ tsupport φ := subset_tsupport φ hφx
    have hnearx := (hnear (x,t.val) hsup ⟨subset_closure hxD,⟨t.property.1.le,t.property.2.le⟩⟩).self_of_nhds
    change (q t).val.snd x = max ((u t).val.snd x + F₀.toFun (x,t.val)) 0 at hqx
    rw [hx,hqx,hnearx,PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope_positivePart]
    congr 2
    ring
end Wiener.Resolutivity.Dirichlet
end
