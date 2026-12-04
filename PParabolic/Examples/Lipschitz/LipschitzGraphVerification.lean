/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Examples.Lipschitz.Geometry
public import PParabolic.Examples.LipschitzCritical.CriticalIrregularity
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples

/-- The critical example is a bounded open graph domain, and its defining
function has the normalized intrinsic Lipschitz modulus for every p > 1.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.lipschitz_critical_graph_verification {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 1 < p.val) (M : ℝ) (hM : 0 < M) :
    let Θ := PParabolic.Examples.lipschitzCriticalDomain hn p M
    let f : PParabolic.Space (n - 1) → ℝ → ℝ := fun _ t => -M * |t| ^ (1 / p.val)
    IsOpen Θ ∧ Bornology.IsBounded Θ ∧
      (0 : PParabolic.Space n × ℝ) ∈ frontier Θ ∧
      PParabolic.Examples.Internal.Examples.lipschitzGraphRepresentation hn Θ (LinearEquiv.refl ℝ (PParabolic.Space n)) 1 1 f ∧
      f 0 0 = 0 ∧ 0 < 1 / p.val ∧ 1 / p.val ≤ 1 ∧
      PParabolic.Examples.Internal.Examples.lipschitzGraphModulus 1 1 M (1 / p.val) f := by
  dsimp only
  have hbasic := PParabolic.Examples.Internal.Examples.lipschitz_critical_domain_basic hn p hp M hM
  rcases PParabolic.Examples.Internal.Examples.critical_graph_lipschitz_check p.val hp M hM with
    ⟨hf0, hγpos, hγle, hmod⟩
  refine ⟨hbasic.1, hbasic.2.1, hbasic.2.2, ?_, hf0, hγpos, hγle, hmod⟩
  intro x t hx ht
  have ht' : -1 < t ∧ t < 1 := abs_lt.mp ht
  change (PParabolic.spatialLength x < 1 ∧ -1 < t ∧ t < 1 ∧
      -M * |t| ^ (1 / p.val) < x ⟨n - 1, Nat.sub_lt (by omega) (by norm_num)⟩) ↔
    -M * |t| ^ (1 / p.val) < x ⟨n - 1, Nat.sub_lt (by omega) (by norm_num)⟩
  constructor
  · intro h
    exact h.2.2.2
  · intro h
    exact ⟨hx, ht'.1, ht'.2, h⟩


end Wiener.Examples
