/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.BidualProduct
import PParabolic.Analysis.BochnerFoundations.WeakCompactness
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Data
end Wiener.Resolutivity.Data


@[expose] public section

open Filter
open scoped Topology

namespace Wiener.Resolutivity.Data

theorem _root_.PParabolic.FunctionSpaces.Internal.Resolutivity.Data.exists_weak_subsequence_on_wholeSpaceHomogeneousGraph
    {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (u : ℕ → PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p)
    (hbound : ∃ C : ℝ, ∀ k, ‖u k‖ ≤ C) :
    ∃ v : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p,
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∀ L : StrongDual ℝ
            (PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p),
          Tendsto (fun k => L (u (σ k))) atTop (𝓝 (L v)) := by
  let G := PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p
  have hresult :=
    PParabolic.FunctionSpaces.Internal.Resolutivity.Data.bidual_product_and_closed_subspace_reflexivity.{0, 0}.2 n p hn
  have hcomplete : CompleteSpace G := hresult.2.2.2.2.1
  have hdual : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ G) :=
    hresult.2.2.2.2.2.2
  obtain ⟨v, σ, hσ, hweak, _hnormLimit⟩ :=
    @PParabolic.Analysis.Internal.BochnerFoundations.exists_reflexive_weak_subsequence G
      (by infer_instance) (by infer_instance) hcomplete hdual u hbound
  exact ⟨v, σ, hσ, hweak⟩

end Wiener.Resolutivity.Data

end
