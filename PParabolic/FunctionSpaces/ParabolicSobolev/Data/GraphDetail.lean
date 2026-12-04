/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.Graphs
public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.GraphClosed
public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.BidualProduct
public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.WeakSubsequence
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Data
end Wiener.Resolutivity.Data

public section
noncomputable section

namespace Wiener.Resolutivity.Data

open MeasureTheory Filter
open scoped Topology ENNReal

/-- The whole-space homogeneous graph has the exact source graph carrier and
sum norm, is closed and reflexive, and is weakly sequentially compact. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Resolutivity.Data.wholeSpaceHomogeneousGraph_detail {n : ℕ} (p : PParabolic.Exponent)
    (hn : 1 ≤ n) :
    IsClosed (PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p : Set
      (WithLp 1 (Lp ℝ 2 (volume : Measure (PParabolic.Space n)) ×
        Lp (PParabolic.HilbertVec n) p.q (volume : Measure (PParabolic.Space n))))) ∧
    (∀ z : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p,
      ‖z‖ = ‖z.val.fst‖ + ‖z.val.snd‖) ∧
    (∀ z : WithLp 1 (Lp ℝ 2 (volume : Measure (PParabolic.Space n)) ×
        Lp (PParabolic.HilbertVec n) p.q (volume : Measure (PParabolic.Space n))),
      z ∈ PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p ↔
        PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ (z.fst : PParabolic.Space n → ℝ)
          (fun x i => z.snd x i)) ∧
    Function.Injective (fun z : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule
      (n := n) p => z.val.fst) ∧
    CompleteSpace (PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p) ∧
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ
      (PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p)) ∧
    (∀ (u : ℕ → PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p),
      (∃ C : ℝ, ∀ k, ‖u k‖ ≤ C) →
      ∃ v : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p,
        ∃ σ : ℕ → ℕ, StrictMono σ ∧
          ∀ L : StrongDual ℝ
              (PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p),
            Tendsto (fun k => L (u (σ k))) atTop (𝓝 (L v))) := by
  have hgraph :=
    PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceHomogeneousGraph_closed_linear_and_value_injective hn p
  have hspace :=
    PParabolic.FunctionSpaces.Internal.Resolutivity.Data.bidual_product_and_closed_subspace_reflexivity.{0, 0}.2 n p hn
  refine ⟨hgraph.1, hspace.2.2.2.2.2.1, hgraph.2.1, hgraph.2.2,
    hspace.2.2.2.2.1, hspace.2.2.2.2.2.2, ?_⟩
  intro u hu
  exact PParabolic.FunctionSpaces.Internal.Resolutivity.Data.exists_weak_subsequence_on_wholeSpaceHomogeneousGraph
    p hn u hu

end Wiener.Resolutivity.Data

end
