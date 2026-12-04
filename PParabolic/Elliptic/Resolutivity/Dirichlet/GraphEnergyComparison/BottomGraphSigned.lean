/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Elliptic.Resolutivity.Dirichlet.GraphEnergyComparison.BottomGraphSuper
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.GraphReflect
public import PParabolic.Elliptic.Resolutivity.Dirichlet.GraphEnergyComparison.BottomFluxFubini
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.BottomGraphAll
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
local instance _root_.PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.bottomSignedGraphAdd : NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.bottomSignedGraphSpace : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.bottomSignedDualAdd : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD)) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.bottomSignedDualSpace : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD)) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

/-- The original bottom barrier is a graph-energy supersolution for all
nonnegative graph tests, with its actual lift and spatial flux. -/
theorem _root_.PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.bottom_barrier_graph_signed (hn : 1 ≤ n) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (x₀ : PParabolic.Space n) (K L : ℝ)
    (hK : 0 ≤ K) (hL : (n:ℝ)*(K*(p.val/(p.val-1)))^(p.val-1) ≤ L) :
    ∃ U : PParabolic.FunctionSpaces.Evolution.HPath D a b,
    ∃ e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD),
    ∃ q : StrongDual ℝ (PParabolic.MixedGraph p hD),
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, (U t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L (x,t.val)) ∧
      MemLp e p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∀ v : PParabolic.MixedGraph p hD,
        e t v = L * ∫ x, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
      (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, e t v*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)*deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
      (∀ v : PParabolic.MixedGraph p hD, q v =
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ
          (fun y : PParabolic.Space n => K*PParabolic.spatialLength (y-x₀)^(p.val/(p.val-1))) x (PParabolic.FunctionSpaces.Internal.basisVec i))))
          (v.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
      (∀ v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
        MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          0 ≤ PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v t) x) →
        0 ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, e t (v t)+q (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
        MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          0 ≤ PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v t) x) →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (-e t) (v t)+(-q) (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ 0) := by
  have hbase := @PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.bottom_barrier_graph_supersolution n p D hD hn hDb a b hab x₀ K L hK hL
  obtain ⟨U,e,q,hU,he,hev,hi,hq,hgraph⟩ := hbase
  exact ⟨U,e,q,hU,he,hev,hi,hq,hgraph,PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_graph_energy_reflect p hD e q hgraph⟩
end
end Wiener.Resolutivity.Dirichlet
end
