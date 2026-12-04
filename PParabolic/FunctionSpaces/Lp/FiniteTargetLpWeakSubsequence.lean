/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.ScalarLpWeakSubsequence
public import PParabolic.FunctionSpaces.Lp.FiniteLpCoordinates
import Mathlib.Order.Filter.AtTopBot.Tendsto
namespace Wiener
end Wiener
namespace Wiener.FiniteTargetLp
end Wiener.FiniteTargetLp


/-! Finite common-index extraction in the original finite-target Lp carrier.
The basis is chosen only within the existential proof. Reconstruction preserves
every original continuous linear test, including for a zero-dimensional target. -/

public section

open Filter MeasureTheory Topology

namespace Wiener.FiniteTargetLp

/-- A bounded sequence in finite-measure, separable-measure Lp with a
finite-dimensional real target has a weak subsequence in that same Lp space.
The shared subsequence and limit precede all original continuous linear tests. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.FiniteTargetLp.exists_weak_subsequence
    {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {μ : Measure α} [IsFiniteMeasure μ] [IsSeparable μ]
    (p : PParabolic.Exponent) (u : ℕ → Lp E p.q μ)
    (hBounded : ∃ C : ℝ, ∀ k, ‖u k‖ ≤ C) :
    ∃ v : Lp E p.q μ, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ L : StrongDual ℝ (Lp E p.q μ),
        Tendsto (fun k => L (u (σ k))) atTop (𝓝 (L v)) := by
  classical
  let b := Module.finBasis ℝ E
  let coordinate := PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinate b
  let coordinateLp := PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinateLp b p μ
  let injectionLp := PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.injectionLp b p μ
  have hCoordinateNorm := PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.norm_coordinateLp_le b p μ
  have hReconstruct := PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinate_reconstruction b p μ
  obtain ⟨C, hC⟩ := hBounded
  have hCoordinateBound (i : Fin (Module.finrank ℝ E)) (k : ℕ) :
      ‖coordinateLp i (u k)‖ ≤ ‖coordinate i‖ * C := by
    calc
      ‖coordinateLp i (u k)‖ ≤ ‖coordinateLp i‖ * ‖u k‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖coordinate i‖ * ‖u k‖ :=
        mul_le_mul_of_nonneg_right (hCoordinateNorm i) (norm_nonneg _)
      _ ≤ ‖coordinate i‖ * C :=
        mul_le_mul_of_nonneg_left (hC k) (norm_nonneg _)
  have hFinite :
      ∀ s : Finset (Fin (Module.finrank ℝ E)),
        ∃ σ : ℕ → ℕ,
          ∃ c : Fin (Module.finrank ℝ E) → Lp ℝ p.q μ,
            StrictMono σ ∧
              ∀ i, i ∈ s → ∀ l : Lp ℝ p.q μ →L[ℝ] ℝ,
                Tendsto (fun k => l (coordinateLp i (u (σ k)))) atTop
                  (nhds (l (c i))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        refine ⟨id, fun _ => 0, strictMono_id, ?_⟩
        intro i hi
        exact False.elim (Finset.notMem_empty _ hi)
    | @insert i s hi ih =>
        obtain ⟨σ, c, hσ, hOld⟩ := ih
        let w : ℕ → Lp ℝ p.q μ :=
          fun k => coordinateLp i (u (σ k))
        have hWBounded : ∃ B : ℝ, ∀ k, ‖w k‖ ≤ B := by
          refine ⟨‖coordinate i‖ * C, ?_⟩
          intro k
          exact hCoordinateBound i (σ k)
        obtain ⟨a, τ, hτ, hNew⟩ := PParabolic.Analysis.Internal.ScalarLp.exists_weak_subsequence p w hWBounded
        let σNew : ℕ → ℕ := σ ∘ τ
        let cNew : Fin (Module.finrank ℝ E) → Lp ℝ p.q μ :=
          fun j => if j = i then a else c j
        refine ⟨σNew, cNew, hσ.comp hτ, ?_⟩
        intro j hj l
        rcases Finset.mem_insert.mp hj with hji | hjs
        · subst j
          have hcNew : cNew i = a := by simp only [cNew, if_pos rfl]
          rw [hcNew]
          change Tendsto (fun k => l (w (τ k))) atTop (nhds (l a))
          exact hNew l
        · have hjne : j ≠ i := by
            intro hEq
            apply hi
            simpa only [hEq] using hjs
          have hOldComp := (hOld j hjs l).comp hτ.tendsto_atTop
          change Tendsto
            (fun k => l (coordinateLp j (u (σ (τ k))))) atTop (nhds (l (c j)))
            at hOldComp
          have hcNew : cNew j = c j := by simp only [cNew, if_neg hjne]
          rw [hcNew]
          simpa only [σNew, Function.comp_apply] using hOldComp
  obtain ⟨σ, c, hσ, hCoordinateLimit⟩ :=
    hFinite (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
  refine ⟨∑ i : Fin (Module.finrank ℝ E), injectionLp i (c i), σ, hσ, ?_⟩
  intro L
  have hSum :
      Tendsto
        (fun k => ∑ i : Fin (Module.finrank ℝ E),
          L (injectionLp i (coordinateLp i (u (σ k)))))
        atTop
        (nhds (∑ i : Fin (Module.finrank ℝ E),
          L (injectionLp i (c i)))) := by
    apply tendsto_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    intro i hi
    exact hCoordinateLimit i hi (L.comp (injectionLp i))
  have hReconstructionEvaluation (k : ℕ) :
      L (u (σ k)) =
        ∑ i : Fin (Module.finrank ℝ E),
          L (injectionLp i (coordinateLp i (u (σ k)))) := by
    calc
      L (u (σ k)) =
          L (∑ i : Fin (Module.finrank ℝ E),
            injectionLp i (coordinateLp i (u (σ k)))) :=
        congrArg L (hReconstruct (u (σ k)))
      _ = ∑ i : Fin (Module.finrank ℝ E),
            L (injectionLp i (coordinateLp i (u (σ k)))) := by
        exact map_sum L _ _
  have hLimitEvaluation :
      (∑ i : Fin (Module.finrank ℝ E), L (injectionLp i (c i))) =
        L (∑ i : Fin (Module.finrank ℝ E), injectionLp i (c i)) := by
    exact (map_sum L _ _).symm
  have hEvaluations := hSum.congr'
    (Filter.Eventually.of_forall fun k => (hReconstructionEvaluation k).symm)
  simpa only [hLimitEvaluation] using hEvaluations

end Wiener.FiniteTargetLp
