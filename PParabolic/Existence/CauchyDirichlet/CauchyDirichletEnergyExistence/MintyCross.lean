/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.TimeAverageLp
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Weak graph-dual pairing against the actual source cell averages. -/
@[expose] public section
open MeasureTheory Set Filter Wiener.Evolution
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12CrossHolder (p : PParabolic.Exponent) : ENNReal.HolderConjugate p.q p.dual.q :=
  p.holder_conjugate

/-- Strong convergence of the actual averaged test combines with weak
convergence of graph-dual paths in the source time pairing. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_weak_dual_average_pairing {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (p : PParabolic.Exponent)
    {a b : ℝ} (hab : a < b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (β : ℕ → PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V)
    (hβ : ∀ j, MemLp (β j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (B : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V)
    (hB : MemLp B p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweak : ∀ L : StrongDual ℝ (Lp (StrongDual ℝ V)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L ((hβ j).toLp (β j))) atTop (𝓝 (L (hB.toLp B))))
    (v : PParabolic.FunctionSpaces.Evolution.Time a b → V) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    Tendsto (fun j => ∫ t, β j t
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab (Nat.zero_lt_succ (σ j)) v t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) atTop (𝓝 (∫ t, B t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) := by
  let av := fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab (Nat.zero_lt_succ (σ j)) v
  have hav (j : ℕ) : MemLp (av j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.zero_lt_succ (σ j)) _ p.q
  let A := fun j => (hav j).toLp (av j)
  have hA : Tendsto A atTop (𝓝 (hv.toLp v)) :=
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_actual_timeAverage_tendsto hab p.q (by simp [PParabolic.Exponent.q]) v hv).comp hσ.tendsto_atTop
  have hpair := PParabolic.FunctionSpaces.Internal.BochnerFoundations.tendsto_dual_pairings
    (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) p.q p.dual.q A (hv.toLp v)
    (fun j => (hβ j).toLp (β j)) (hB.toLp B) (Or.inl ⟨hA, hweak⟩)
  have he (j : ℕ) : (∫ t, ((hβ j).toLp (β j)) t ((A j) t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ t, β j t (av j t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    apply integral_congr_ae
    filter_upwards [(hβ j).coeFn_toLp, (hav j).coeFn_toLp] with t ht ht'
    rw [ht, ht']
  have he0 : (∫ t, (hB.toLp B) t ((hv.toLp v) t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ t, B t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    apply integral_congr_ae
    filter_upwards [hB.coeFn_toLp, hv.coeFn_toLp] with t ht ht'
    rw [ht, ht']
  simpa only [he, he0, av] using hpair

/-- A strongly convergent source dual path pairs with a weak source graph path. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_strong_dual_weak_pairing {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (p : PParabolic.Exponent)
    {a b : ℝ} (v : ℕ → PParabolic.FunctionSpaces.Evolution.Time a b → V)
    (hv : ∀ j, MemLp (v j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → V) (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (β : ℕ → PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V)
    (hβ : ∀ j, MemLp (β j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (B : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V) (hB : MemLp B p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweak : ∀ L : StrongDual ℝ (Lp V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L ((hv j).toLp (v j))) atTop (𝓝 (L (hu.toLp u))))
    (hstrong : Tendsto (fun j => (hβ j).toLp (β j)) atTop (𝓝 (hB.toLp B))) :
    Tendsto (fun j => ∫ t, β j t (v j t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) atTop
      (𝓝 (∫ t, B t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) := by
  have hpair := PParabolic.FunctionSpaces.Internal.BochnerFoundations.tendsto_dual_pairings
    (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) p.q p.dual.q (fun j => (hv j).toLp (v j)) (hu.toLp u)
    (fun j => (hβ j).toLp (β j)) (hB.toLp B) (Or.inr ⟨hweak, hstrong⟩)
  have he (j : ℕ) : (∫ t, ((hβ j).toLp (β j)) t (((hv j).toLp (v j)) t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) = ∫ t, β j t (v j t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    apply integral_congr_ae
    filter_upwards [(hβ j).coeFn_toLp, (hv j).coeFn_toLp] with t ht ht'
    rw [ht, ht']
  have he0 : (∫ t, (hB.toLp B) t ((hu.toLp u) t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ t, B t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    apply integral_congr_ae
    filter_upwards [hB.coeFn_toLp, hu.coeFn_toLp] with t ht ht'
    rw [ht, ht']
  simpa only [he, he0] using hpair

end Wiener.Resolutivity.Dirichlet
end
