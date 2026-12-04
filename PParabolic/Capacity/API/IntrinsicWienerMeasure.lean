/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Capacity.IntrinsicCapacity

/-! Intrinsic capacity and its Riesz measure with the named Wiener exponent guard. -/

@[expose] public section

noncomputable section

namespace PParabolic

/-- The admissible increments for the intrinsic capacity test at index `j`. -/
def Capacity.Sufficiency.intrinsicAdmissibleSet :
    {n : ℕ} → 2 ≤ n → (p : Exponent) → IsWienerExponent n p →
      IntrinsicData n p → (a : ℝ) → 0 < a → ℕ → Set ℝ :=
  @Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet

/-- The finite-cylinder Riesz measure of the compact capacitary potential. -/
def capacitaryMeasure :
    {n : ℕ} → 2 ≤ n → (p : Exponent) → IsWienerExponent n p →
      (d : CapacityDatum n) → MeasureTheory.Measure ↑(Capacity.cylinder d) :=
  @Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure

/-- The intrinsic Wiener term at a given height and dyadic index. -/
def intrinsicWienerTerm :
    {n : ℕ} → 2 ≤ n → (p : Exponent) → IsWienerExponent n p →
      IntrinsicData n p → (a : ℝ) → 0 < a → ℕ → ℝ :=
  @Capacity.Internal.Legacy.Sufficiency.omega_a

/-- The real-valued intrinsic capacity at a positive increment `q`. -/
def Capacity.Sufficiency.capc_a :
    {n : ℕ} → 2 ≤ n → (p : Exponent) → IsWienerExponent n p →
      IntrinsicData n p → (a : ℝ) → 0 < a → ℕ → (q : ℝ) → 0 < q → ℝ :=
  @Capacity.Internal.Legacy.Sufficiency.capc_a

end PParabolic
