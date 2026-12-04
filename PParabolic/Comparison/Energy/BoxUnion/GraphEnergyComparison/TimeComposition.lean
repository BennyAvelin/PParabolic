/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.TimeDensity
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
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.nonpos_of_compactTime_exists_approximants {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) (a b c d : ℝ) (hac : a < c) (hdb : d < b)
    (S : Set X) (L : Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ)
    (htest : ∀ z ∈ S, ∀ θ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a b →
      (∀ t, 0 ≤ θ t) → ∀ hm : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => θ t.val • z)
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b), L (hm.toLp (fun t => θ t.val • z)) ≤ 0)
    (v : PParabolic.FunctionSpaces.Evolution.Time a b → X) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hex : ∃ s : ℕ → SimpleFunc (PParabolic.FunctionSpaces.Evolution.Time a b) X,
      (∀ k, MemLp (s k) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
      (∀ k t, s k t ∈ S) ∧
      (∀ k t, t.val ∉ Icc c d → s k t = 0) ∧
      Tendsto (fun k => eLpNorm (fun t => s k t-v t) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop (𝓝 0)) : L (hv.toLp v) ≤ 0 := by
  obtain ⟨s, hs, hsm, hz, hlim⟩ := hex
  exact PParabolic.Comparison.Internal.Resolutivity.Dirichlet.nonpos_of_compactTime_simple_approximants p a b c d hac hdb S L htest v hv s hs hsm hz hlim
end Wiener.Resolutivity.Dirichlet
end
