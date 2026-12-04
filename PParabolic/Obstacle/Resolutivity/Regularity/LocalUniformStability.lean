/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Resolutivity.Regularity.PairwiseCutoffDefect
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity

public section
noncomputable section

/-! # Stability under locally uniform convergence

Apply the local stability theorem to a family of continuous weak solutions and
its locally uniform limit.
-/

open Set MeasureTheory Filter
open scoped Topology
open Wiener.LocalEnergy.Weak

namespace Wiener.Resolutivity

/-- Stability of the original continuous solution sequence, with the
locally uniform limit identified as a continuous weak solution and the same
coherent gradients converging strongly on compact subsets. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.dr10_stability_from_dr101 {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (hP : ∀ j, PParabolic.IsPParabolic p U (v j))
    (hlim : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      TendstoUniformlyOn v u atTop E) :
    PParabolic.IsPParabolic p U u ∧
    ∃ (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (v j) (G j)) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u H ∧
      ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
        Tendsto (fun j => eLpNorm (fun z => G j z-H z) p.q
          (volume.restrict K)) atTop (𝓝 0) := by
  exact PParabolic.Obstacle.Internal.Resolutivity.DR101_local_stability hn p U hU v u hP hlim

end Wiener.Resolutivity
