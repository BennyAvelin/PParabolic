/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.WeakGradient
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.BottomWeak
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

/-- The weak bottom supersolution uses its actual classical spatial gradient. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.bottom_barrier_weak_gradient_identified {n : ℕ} (p : PParabolic.Exponent)
    (x₀ : PParabolic.Space n) (a K L : ℝ) (hK : 0 ≤ K)
    (hL : (n:ℝ)*(K*(p.val/(p.val-1)))^(p.val-1) ≤ L) :
    let u := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L
    let H := PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient u
    PParabolic.IsWeakSupersolution p univ u ∧
    PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p univ u H ∧
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p univ u G ∧
      G =ᵐ[(volume : Measure (PParabolic.Space n × ℝ)).restrict univ] H ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule univ, (∀ y, 0 ≤ φ.val y) →
        0 ≤ ∫ y in univ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule univ, (∀ y, 0 ≤ φ.val y) →
        0 ≤ ∫ y in univ, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val y) := by
  have hu := (PParabolic.Comparison.Internal.Comparison.bottom_power_barrier_weak_signs_full_range p x₀ a K L hK hL).1
  have hH := (PParabolic.Equation.Internal.Comparison.contDiff_local_energy_carriers p univ
    (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x₀ a K L)).2
  exact ⟨hu,hH,PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_supersolution_gradient_identified p isOpen_univ _ hu _ hH⟩
end Wiener.Resolutivity.Dirichlet
end
