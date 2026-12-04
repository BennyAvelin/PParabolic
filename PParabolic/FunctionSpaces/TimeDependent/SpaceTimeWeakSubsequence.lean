/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Lp.FiniteTargetLpWeakSubsequence
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Weak extraction on the actual spatial-first source product measure.
Boundedness of D supplies finiteness; the Euclidean Borel and interval subtype
sigma algebras supply countable generation and hence separability of this finite
measure. Neither positive spatial volume nor a pointwise cap is required.
The module applies to finite-dimensional target spaces. -/

public section

open MeasureTheory Filter Topology

namespace Wiener.Evolution

/-- The original cylinder product measure is finite on every bounded D. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.isFiniteMeasure_spaceTimeMeasure {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : Bornology.IsBounded D) (b T : ℝ) :
    IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  exact inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))

/-- Countable generation of the actual source Borel carrier gives separability
of its finite product measure, internally and also when D is empty. -/
private theorem isSeparable_spaceTimeMeasure {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : Bornology.IsBounded D) (b T : ℝ) :
    IsSeparable (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.isFiniteMeasure_spaceTimeMeasure hD b T
  infer_instance

/-- Assuming a uniform norm bound (`hBounded`), every sequence in a finite-
dimensional target Lp space over the source product measure has a weakly
convergent subsequence. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTime_weak_subsequence
    {n : ℕ} {D : Set (PParabolic.Space n)} (hD : Bornology.IsBounded D) (b T : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (p : PParabolic.Exponent) (u : ℕ → Lp E p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hBounded : ∃ C : ℝ, ∀ k, ‖u k‖ ≤ C) :
    ∃ v : Lp E p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T), ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ L : StrongDual ℝ (Lp E p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)),
        Tendsto (fun k => L (u (σ k))) atTop (𝓝 (L v)) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.isFiniteMeasure_spaceTimeMeasure hD b T
  let : IsSeparable (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := Wiener.Evolution.isSeparable_spaceTimeMeasure hD b T
  exact PParabolic.FunctionSpaces.Internal.FiniteTargetLp.exists_weak_subsequence p u hBounded

/-- Assuming uniform bounds (`hξ` and `hJ`), one subsequence gives weak limits
for both Euclidean fields at exponents p and p'. -/
private theorem exists_spaceTime_joint_weak_subsequence
    {n : ℕ} {D : Set (PParabolic.Space n)} (hD : Bornology.IsBounded D) (b T : ℝ)
    (p : PParabolic.Exponent)
    (ξ : ℕ → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (J : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hξ : ∃ C : ℝ, ∀ k, ‖ξ k‖ ≤ C) (hJ : ∃ C : ℝ, ∀ k, ‖J k‖ ≤ C) :
    ∃ v : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
    ∃ F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)),
        Tendsto (fun k => L (ξ (σ k))) atTop (𝓝 (L v))) ∧
      (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)),
        Tendsto (fun k => L (J (σ k))) atTop (𝓝 (L F))) := by
  obtain ⟨v, σ, hσ, hv⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTime_weak_subsequence hD b T p ξ hξ
  obtain ⟨C, hC⟩ := hJ
  obtain ⟨F, τ, hτ, hF⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTime_weak_subsequence hD b T p.dual
    (fun k => J (σ k)) ⟨C, fun k => hC (σ k)⟩
  refine ⟨v, F, σ ∘ τ, hσ.comp hτ, ?_, ?_⟩
  · intro L
    exact (hv L).comp hτ.tendsto_atTop
  · intro L
    exact hF L

end Wiener.Evolution
