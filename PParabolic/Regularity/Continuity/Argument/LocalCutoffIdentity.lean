/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.Operator.Euler.Equation
import PParabolic.Regularity.Continuity.Argument.TimeMollify
import PParabolic.Regularity.Continuity.Argument.LocalDifferenceFluxBound
import PParabolic.Equation.Operator.Flux.Singular
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument


@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff Topology
open Wiener.LocalEnergy.Weak

namespace Wiener.Resolutivity.Argument

/-- Assuming the source weak equations `hweak₁` and `hweak₂`, the local cutoff
identity follows by interior time mollification. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Argument.source_local_cutoff_identity {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {U C C' : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (hC : IsCompact C) (hC' : IsCompact C') (hCC' : C ⊆ C') (hC'U : C' ⊆ U)
    {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκs : tsupport κ ⊆ Icc (-1) 1) (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1)
    {a : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {u₁ u₂ : PParabolic.Space n × ℝ → ℝ} {g₁ g₂ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {F₁ F₂ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hF₁eq : ∀ z, F₁ z = PParabolic.Equation.pFlux p (a z + g₁ z) - PParabolic.Equation.pFlux p (a z))
    (hF₂eq : ∀ z, F₂ z = PParabolic.Equation.pFlux p (a z + g₂ z) - PParabolic.Equation.pFlux p (a z))
    (r : PParabolic.Space n × ℝ → ℝ)
    (hE₁ : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u₁ g₁)
    (hE₂ : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u₂ g₂)
    (ha : MemLp a p.q (volume.restrict C'))
    (hu₁₂ : MemLp u₁ 2 (volume.restrict C'))
    (hu₂₂ : MemLp u₂ 2 (volume.restrict C'))
    (hweak₁ : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule U,
      Integrable (fun z => -u₁ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
        inner ℝ (F₁ z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) (volume.restrict U) ∧
      Integrable (fun z => r z * ψ.val z) (volume.restrict U) ∧
      (∫ z in U, -u₁ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
        inner ℝ (F₁ z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) =
        (∫ z in U, r z * ψ.val z))
    (hweak₂ : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule U,
      Integrable (fun z => -u₂ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
        inner ℝ (F₂ z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) (volume.restrict U) ∧
      Integrable (fun z => r z * ψ.val z) (volume.restrict U) ∧
      (∫ z in U, -u₂ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
        inner ℝ (F₂ z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) =
        (∫ z in U, r z * ψ.val z))
    (η : PParabolic.Analysis.smoothTestSubmodule (interior C)) :
    let u : PParabolic.Space n × ℝ → ℝ := fun z => u₁ z - u₂ z
    let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => g₁ z - g₂ z
    let J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
      fun z => PParabolic.Equation.pFlux p (a z + g₁ z) - PParabolic.Equation.pFlux p (a z + g₂ z)
    (∫ z in C, η.val z ^ 2 * inner ℝ (J z) (g z)) =
      (∫ z in C, η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z * (u z) ^ 2) -
        2 * (∫ z in C, η.val z * u z *
          inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z)) := by
  have h := PParabolic.Regularity.Internal.Resolutivity.Argument.source_shifted_difference_time_mollification hn p hU hC hC'
    hCC' hC'U hh0 hbuffer hκ hcκ hκs hκn hκi hF₁eq hF₂eq r hE₁ hE₂
    ha hu₁₂ hu₂₂ hweak₁ hweak₂ η
  dsimp only at h
  rcases h with ⟨_, hJ, _, _, _, _, _, _, hidentity⟩
  have hJpoint (z : PParabolic.Space n × ℝ) :
      F₁ z - F₂ z = PParabolic.Equation.pFlux p (a z + g₁ z) - PParabolic.Equation.pFlux p (a z + g₂ z) := hJ z
  simpa only [hJpoint] using hidentity

end Wiener.Resolutivity.Argument
end
