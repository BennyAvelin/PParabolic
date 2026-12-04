/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.FinalDensity
import PParabolic.Analysis.ConjugateExponent
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.DualPairing
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


@[expose] public section
noncomputable section
open Wiener MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Dirichlet
section GraphEnergyExtension
variable {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.graphEnergyAdd : NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.graphEnergySpace : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.graphEnergyDualAdd : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD)) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.graphEnergyDualSpace : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD)) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
    ℝ inferInstance inferInstance inferInstance

/-- The exact dual graph-energy pairing extends from smooth nonnegative
tensors to all nonnegative Lp graph tests. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_graph_energy_dual_extension (hn : 1 ≤ n) (hDb : Bornology.IsBounded D)
    (a b : ℝ) (hab : a < b)
    (e q : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (he : MemLp e p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hq : MemLp q p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (htest : ∀ z ∈ PParabolic.Comparison.Internal.Resolutivity.Dirichlet.nonnegativeSmoothGraphValues p hD, ∀ θ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a b →
      (∀ t, 0 ≤ θ t) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, e t (θ t.val • z)+q t (θ t.val • z)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ 0)
    (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v t) x) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, e t (v t)+q t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ 0 := by
  let d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD) := fun t => e t+q t
  have hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := he.add hq
  have hpair := @PParabolic.Comparison.Internal.Resolutivity.Dirichlet.exists_sourceTimeDualPairing (PParabolic.MixedGraph p hD)
    (PParabolic.Comparison.Internal.Resolutivity.Dirichlet.graphEnergyAdd p hD) (PParabolic.Comparison.Internal.Resolutivity.Dirichlet.graphEnergySpace p hD) p a b d hd
  let J := Classical.choose hpair
  have hJraw := Classical.choose_spec hpair
  have hJ (w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
      (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
      J (hw.toLp w) = ∫ t, e t (w t)+q t (w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    rw [hJraw w hw]
    apply integral_congr_ae
    filter_upwards with t
    change (e t+q t) (w t) = _
    rfl
  have htestJ : ∀ z ∈ PParabolic.Comparison.Internal.Resolutivity.Dirichlet.nonnegativeSmoothGraphValues p hD, ∀ θ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a b →
      (∀ t, 0 ≤ θ t) → ∀ hm : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => θ t.val • z)
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b), J (hm.toLp (fun t => θ t.val • z)) ≤ 0 := by
    intro z hz θ hθ hc hs hθ0 hm
    rw [hJ]
    exact htest z hz θ hθ hc hs hθ0
  have hr := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_graph_test_density p hD hn hDb a b hab J htestJ v hv hpos
  rwa [hJ] at hr
end GraphEnergyExtension
end Wiener.Resolutivity.Dirichlet
end
