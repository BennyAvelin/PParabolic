/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.EnergyExtension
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
section
variable {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.graphSuperAdd : NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.graphSuperSpace : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.graphSuperDualAdd : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD)) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.graphSuperDualSpace : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD)) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
    ℝ inferInstance inferInstance inferInstance

theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_graph_energy_super_extension (hn : 1 ≤ n) (hDb : Bornology.IsBounded D)
    (a b : ℝ) (hab : a < b)
    (e q : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (he : MemLp e p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hq : MemLp q p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (htest : ∀ z ∈ PParabolic.Comparison.Internal.Resolutivity.Dirichlet.nonnegativeSmoothGraphValues p hD, ∀ θ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a b →
      (∀ t, 0 ≤ θ t) →
      0 ≤ (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, e t (θ t.val • z)+q t (θ t.val • z)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v t) x) :
    0 ≤ (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, e t (v t)+q t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  have ht : ∀ z ∈ PParabolic.Comparison.Internal.Resolutivity.Dirichlet.nonnegativeSmoothGraphValues p hD, ∀ θ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a b →
      (∀ t, 0 ≤ θ t) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (-e t) (θ t.val • z)+(-q t) (θ t.val • z)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ 0 := by
    intro z hz θ hθ hc hs hθ0
    have h := htest z hz θ hθ hc hs hθ0
    have heq : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => (-e t) (θ t.val • z)+(-q t) (θ t.val • z)) =
        (fun t => -(e t (θ t.val • z)+q t (θ t.val • z))) := by
      funext t
      simp only [neg_apply,neg_add]
    rw [heq,integral_neg]
    exact neg_nonpos.mpr h
  have h := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_graph_energy_dual_extension p hD hn hDb a b hab (fun t => -e t) (fun t => -q t)
    he.neg hq.neg ht v hv hpos
  have heq : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => (-e t) (v t)+(-q t) (v t)) =
      (fun t => -(e t (v t)+q t (v t))) := by
    funext t
    simp only [neg_apply,neg_add]
  rw [heq,integral_neg] at h
  exact neg_nonpos.mp h
end
end Wiener.Resolutivity.Dirichlet
end
