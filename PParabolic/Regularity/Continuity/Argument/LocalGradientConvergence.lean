/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Local strong convergence to the weak gradient of the fixed limit and passage
to the shifted equation for that same limit. -/
module
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
public import PParabolic.Equation.Operator.Euler.Equation
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Analysis.TestFunctions.SmoothTest
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Basic
import PParabolic.Regularity.Continuity.Argument.LocalCauchy
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument


@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Wiener.Resolutivity.Argument

/-- Local convergence of gradients and passage of the shifted equation,
as in manuscript Lemma lem:r-local. hweakLocal is the eventual local
distributional equation, written against compactly supported smooth tests;
the index threshold may depend on the compact localization. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Argument.local_gradient_convergence_of_shifted_equations
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {Q U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U) (hUQ : U ⊆ Q)
    (a : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (r : PParabolic.Space n × ℝ → ℝ)
    (vk : ℕ → PParabolic.Space n × ℝ → ℝ)
    (gk : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (v : PParabolic.Space n × ℝ → ℝ)
    (henergy : ∀ k, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q (vk k) (gk k))
    (ha : MemLp a p.q (volume.restrict Q))
    (_hr : MemLp r ∞ (volume.restrict Q))
    (hv : MemLp v p.q (volume.restrict Q))
    (hv₂ : MemLp v 2 (volume.restrict Q))
    (hvk : ∀ k, MemLp (vk k) p.q (volume.restrict Q))
    (hvk₂ : ∀ k, MemLp (vk k) 2 (volume.restrict Q))
    (hg : ∀ k, MemLp (gk k) p.q (volume.restrict Q))
    (B : ℝ) (hB : 0 ≤ B)
    (hgbound : ∀ k, ‖(hg k).toLp (gk k)‖ ≤ B)
    (hvlp : Tendsto
      (fun k => eLpNorm (fun z => vk k z - v z) p.q (volume.restrict Q))
      atTop (𝓝 0))
    (hvl₂ : Tendsto
      (fun k => eLpNorm (fun z => vk k z - v z) 2 (volume.restrict Q))
      atTop (𝓝 0))
    (hweakLocal : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
      ∃ N : ℕ, ∀ k, N ≤ k → ∀ ψ : PParabolic.Analysis.smoothTestSubmodule U,
        tsupport ψ.val ⊆ K →
        Integrable (fun z => -vk k z *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (a z + gk k z) - PParabolic.Equation.pFlux p (a z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z))
          (volume.restrict U) ∧
        Integrable (fun z => r z * ψ.val z) (volume.restrict U) ∧
        (∫ z in U, -vk k z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (a z + gk k z) - PParabolic.Equation.pFlux p (a z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) =
        (∫ z in U, r z * ψ.val z)) :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v H ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
        MemLp H p.q (volume.restrict K) ∧
        Tendsto (fun k => eLpNorm (fun z => gk k z - H z) p.q
          (volume.restrict K)) atTop (𝓝 0)) ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (fun z => -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (a z + H z) - PParabolic.Equation.pFlux p (a z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z))
          (volume.restrict (tsupport φ.val)) ∧
        Integrable (fun z => r z * φ.val z)
          (volume.restrict (tsupport φ.val)) ∧
        (∫ z in U, -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (a z + H z) - PParabolic.Equation.pFlux p (a z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) =
        (∫ z in U, r z * φ.val z) := by
  have hresult := PParabolic.Regularity.Internal.Resolutivity.Argument.local_cauchy_and_pass_shifted_equation hn p hU hUQ
    a r vk gk v henergy ha hv hv₂ hvk hvk₂ hg B hB hgbound hvlp hvl₂ hweakLocal
  rcases hresult with
    ⟨H, _hHmeas, hHenergy, hgrad, _hJbound, _hcutoff, _hweight,
      _hflux, _hCauchy, hequation⟩
  exact ⟨H, hHenergy, hgrad, hequation⟩

end Wiener.Resolutivity.Argument
end
