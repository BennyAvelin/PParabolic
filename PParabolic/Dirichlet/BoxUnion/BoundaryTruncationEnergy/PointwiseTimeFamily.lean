/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.NormalizedTestIdentity
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.PhysicalTestTransfer
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.LimitingTimeIdentity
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
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.pointwiseTimeNAG {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.pointwiseTimeNS {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.pointwiseTimeCS {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    CompleteSpace (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

/-- Transfer the smooth identities to one physical graph-convergent family,
then pass to its limiting time identity. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_time_identity_of_pointwise_source_tests {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a T : ℝ}
    (s : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.Space n → ℝ) (φ : PParabolic.Space n × ℝ → ℝ)
    (H : ℝ → ℝ → ℝ)
    (w : ℝ → PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.MixedGraph p hD)
    (z : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.MixedGraph p hD)
    (f : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)))
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)))
    (hw : ∀ δ : ℝ, 0 < δ → MemLp (w δ) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)))
    (hgraph : Tendsto (fun δ : ℝ => eLpNorm (fun t => w δ t-z t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0))
    (hwv : ∀ δ : ℝ, 0 < δ → ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T),
      (((w δ t).val.snd : PParabolic.Space n → ℝ)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => φ (x,t.val) * H δ (s t x))
    (J : ℝ → ℝ) (J0 : ℝ) (hJ : Tendsto J (nhdsWithin 0 (Ioi 0)) (𝓝 J0))
    (hsource : ∀ δ : ℝ, 0 < δ → ∃ v : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD,
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T, (((v t).val.snd : PParabolic.Space n → ℝ)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,a+t.val) * H δ (s (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t) x)) ∧
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a+T),
        f (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t))
          (v (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t)) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) = -J δ) :
    (∀ δ : ℝ, 0 < δ → (∫ t, f t (w δ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) = -J δ) ∧
    Integrable (fun t => f t (z t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) ∧
    (∀ δ : ℝ, 0 < δ → Integrable (fun t => f t (w δ t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T))) ∧
    Tendsto (fun δ : ℝ => ∫ t, f t (w δ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ t, f t (z t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T))) ∧
    (∫ t, f t (z t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) = -J0 := by
  have htime : ∀ δ : ℝ, 0 < δ →
      (∫ t, f t (w δ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) = -J δ := by
    intro δ hδ
    obtain ⟨v,hv,hid⟩ := hsource δ hδ
    have heq := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_normalized_test_eq_physical p hD v (w δ) s φ (H δ) hv (hwv δ hδ)
    rw [← (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_equal_test_physical_pairing v (w δ) heq f).2]
    exact hid
  exact ⟨htime,PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_limiting_time_identity p f hf w z hz hw hgraph J J0 hJ htime⟩
end Wiener.Resolutivity.Dirichlet
end
