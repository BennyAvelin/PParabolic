/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.FunctionSpaces.ParabolicSobolev.Reflexive
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval

import PParabolic.FunctionSpaces.TimeDependent.IntervalTransport
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity

/-! Weak sequential extraction for strongly convergent zero trace values. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace PParabolic.FunctionSpaces.Evolution

set_option maxHeartbeats 400000 in
/-- Given a uniformly bounded sequence of zero-trace time profiles whose value projections converge strongly, there exist a zero-trace time profile with that limiting value and a strictly increasing sequence of indices. -/
theorem exists_zeroTrace_time_profile_strictMono_and_value_eq_of_tendsto_value
    {n : ℕ} (p : Exponent) {D : Set (Space n)} (hD : IsOpen D)
    {b T : ℝ} (hbt : b < T)
    (s : ℕ → Lp (FunctionSpaces.ZeroTraceClass p hD) p.q
      (FunctionSpaces.Evolution.timeMeasure b T))
    (hbound : ∃ C : ℝ, ∀ k, ‖s k‖ ≤ C)
    (U : Lp (Lp ℝ p.q (FunctionSpaces.spatialMeasure D)) p.q
      (FunctionSpaces.Evolution.timeMeasure b T))
    (hvalue : Tendsto
      (fun k => (((WithLp.fstL p.q ℝ _ _).comp
        (FunctionSpaces.zeroTraceGraph p hD).subtypeL).compLpL p.q
          (FunctionSpaces.Evolution.timeMeasure b T)) (s k))
      atTop (𝓝 U)) :
    ∃ v : Lp (FunctionSpaces.ZeroTraceClass p hD) p.q
        (FunctionSpaces.Evolution.timeMeasure b T),
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        (((WithLp.fstL p.q ℝ _ _).comp
          (FunctionSpaces.zeroTraceGraph p hD).subtypeL).compLpL p.q
            (FunctionSpaces.Evolution.timeMeasure b T)) v = U := by
  let μ := FunctionSpaces.spatialMeasure D
  let ν := FunctionSpaces.Evolution.timeMeasure b T
  have hX := zero_trace_bidual_surjective p hD
  obtain ⟨v, σ, hσ, _hvMeas, hweak, _hvn⟩ :=
    FunctionSpaces.Internal.BochnerFoundations.exists_time_bochner_weak_subsequence
      hbt p hX s hbound
  have hlim (L : StrongDual ℝ (Lp (Lp ℝ p.q μ) p.q ν)) :
      L ((FunctionSpaces.Internal.ParabolicSobolev.zeroTraceToValueLp p hD).compLpL p.q ν v) = L U := by
    have hs := hweak (L.comp
      ((FunctionSpaces.Internal.ParabolicSobolev.zeroTraceToValueLp p hD).compLpL p.q ν))
    have ht := (L.continuous.tendsto U).comp hvalue
    have htσ := ht.comp hσ.tendsto_atTop
    exact tendsto_nhds_unique hs htσ
  have hEq :
      (FunctionSpaces.Internal.ParabolicSobolev.zeroTraceToValueLp p hD).compLpL p.q ν v = U := by
    apply (NormedSpace.inclusionInDoubleDualLi ℝ
      (E := Lp (Lp ℝ p.q μ) p.q ν)).injective
    ext L
    exact hlim L
  exact ⟨v, σ, hσ, hEq⟩

end PParabolic.FunctionSpaces.Evolution

end
