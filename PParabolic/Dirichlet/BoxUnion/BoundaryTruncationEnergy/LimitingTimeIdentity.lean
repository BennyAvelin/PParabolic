/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SmoothingPairingLimit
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

/-- Passing the fixed smooth identities through the source graph and
primitive limits gives the limiting entropy time identity. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_limiting_time_identity {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a b : ℝ} (p : PParabolic.Exponent) (f : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ X)
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (w : ℝ → PParabolic.FunctionSpaces.Evolution.Time a b → X) (z : PParabolic.FunctionSpaces.Evolution.Time a b → X)
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hw : ∀ δ : ℝ, 0 < δ → MemLp (w δ) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hgraph : Tendsto (fun δ : ℝ => eLpNorm (fun t => w δ t-z t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0))
    (J : ℝ → ℝ) (J0 : ℝ)
    (hJ : Tendsto J (nhdsWithin 0 (Ioi 0)) (𝓝 J0))
    (hidentity : ∀ δ : ℝ, 0 < δ → (∫ t, f t (w δ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) = -J δ) :
    Integrable (fun t => f t (z t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
    (∀ δ : ℝ, 0 < δ → Integrable (fun t => f t (w δ t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
    Tendsto (fun δ : ℝ => ∫ t, f t (w δ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ t, f t (z t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
    (∫ t, f t (z t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) = -J0 := by
  obtain ⟨hzint,hwint,hpair⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_smoothing_dual_pairing_limit p f hf w z hz hw hgraph
  refine ⟨hzint,hwint,hpair,?_⟩
  have hother : Tendsto (fun δ : ℝ => ∫ t, f t (w δ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (-J0)) := by
    apply hJ.neg.congr'
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (hidentity δ hδ).symm
  have hclose : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by
    rw [closure_Ioi]
    change (0 : ℝ) ≤ 0
    exact le_refl 0
  let _ : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hclose
  exact tendsto_nhds_unique hpair hother
end Wiener.Resolutivity.Dirichlet
end
