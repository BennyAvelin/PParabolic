/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyCross
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyScalar
import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergyLimit
import Mathlib.Tactic
import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Expand a monotonicity pairing before passing to the upper limit. -/
@[expose] public section
open MeasureTheory Filter Wiener.Evolution
open scoped Topology
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- Four-term expansion of the integral in the Minty passage. -/
private theorem dd12_integral_monotonicity_expansion {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (p : PParabolic.Exponent) {a b : ℝ}
    (B C : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V) (u v : PParabolic.FunctionSpaces.Evolution.Time a b → V)
    (hB : MemLp B p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hC : MemLp C p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hmono : 0 ≤ ∫ t, (B t - C t) (u t - v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :
    0 ≤ (∫ t, B t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) -
        (∫ t, B t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) -
        (∫ t, C t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
        (∫ t, C t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  have hBu := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hB hu
  have hBv := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hB hv
  have hCu := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hC hu
  have hCv := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hC hv
  have he : (∫ t, (B t - C t) (u t - v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      (∫ t, B t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) -
      (∫ t, B t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) -
      (∫ t, C t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
      (∫ t, C t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    calc
      _ = ∫ t, ((B t (u t) - B t (v t)) - (C t (u t) - C t (v t))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
        apply integral_congr_ae
        filter_upwards with t
        simp only [sub_apply, map_sub]
        ring
      _ = _ := by
        have h1 := integral_sub (hBu.sub hBv) (hCu.sub hCv)
        have h2 := integral_sub hBu hBv
        have h3 := integral_sub hCu hCv
        simp only [Pi.sub_apply] at h1 h2 h3
        rw [h1, h2, h3]
        ring
  rw [he] at hmono
  exact hmono
/-- The four source pairings pass to the limiting variational inequality. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_integral_minty_limit {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (p : PParabolic.Exponent) {a b : ℝ}
    (B C : ℕ → PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V) (u v : ℕ → PParabolic.FunctionSpaces.Evolution.Time a b → V)
    (hB : ∀ j, MemLp (B j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hC : ∀ j, MemLp (C j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hu : ∀ j, MemLp (u j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hv : ∀ j, MemLp (v j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hmono : ∀ j, 0 ≤ ∫ t, (B j t - C j t) (u j t - v j t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
    (A F G K : ℝ)
    (hf : Tendsto (fun j => ∫ t, B j t (v j t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) atTop (𝓝 F))
    (hg : Tendsto (fun j => ∫ t, C j t (u j t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) atTop (𝓝 G))
    (hk : Tendsto (fun j => ∫ t, C j t (v j t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) atTop (𝓝 K))
    (ha : limsup (fun j => ((∫ t, B j t (u j t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b : ℝ) : EReal)) atTop ≤ (A : EReal)) :
    0 ≤ A - F - G + K := by
  apply PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_scalar_variational _ _ _ _ A F G K hf hg hk _ ha
  intro j
  exact Wiener.Resolutivity.Dirichlet.dd12_integral_monotonicity_expansion p (B j) (C j) (u j) (v j)
    (hB j) (hC j) (hu j) (hv j) (hmono j)
end Wiener.Resolutivity.Dirichlet
end
