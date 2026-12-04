-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Limit.FluxAverageLimits
public import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.StrongApproximation
public import PParabolic.FunctionSpaces.TimeDependent.Averaging.IntegralInnerIntervalAverageProduct.Proof

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PParabolic
open FunctionSpaces FunctionSpaces.Evolution

/-- Source (manuscript, `bridge:averaging-pairing`). -/
theorem integral_inner_interval_average_product
    {n : ℕ} (p : Exponent) (D : Set (Space n)) (hb : Bornology.IsBounded D)
    {b T : ℝ} (hbt : b < T) (N : ℕ) (hN : 0 < N)
    (c : Fin (N + 1) → ClosedTime b T)
    (hc : StrictMono (fun k => (c k).val))
    (hfirst : (c 0).val = b) (hlast : (c (Fin.last N)).val = T)
    (F Φ : Space n × Time b T → HilbertVec n)
    (hF : MemLp F p.dual.q (spaceTimeMeasure D b T))
    (hΦ : MemLp Φ p.q (spaceTimeMeasure D b T)) :
    let Q := fun k : Fin N => {t : Time b T | (c k.castSucc).val < t.val ∧ t.val ≤ (c k.succ).val}
    let E := fun (f : Space n × Time b T → HilbertVec n) (xt : Space n × Time b T) =>
      ∑ k : Fin N, (Q k).indicator
        (fun _ => ((c k.succ).val - (c k.castSucc).val)⁻¹ •
          ∫ s in Q k, f (xt.1,s) ∂timeMeasure b T) xt.2
    MemLp (E F) p.dual.q (spaceTimeMeasure D b T) ∧
    MemLp (E Φ) p.q (spaceTimeMeasure D b T) ∧
    Integrable (fun xt => inner ℝ (E F xt) (Φ xt)) (spaceTimeMeasure D b T) ∧
    Integrable (fun xt => inner ℝ (F xt) (E Φ xt)) (spaceTimeMeasure D b T) ∧
    (∫ xt, inner ℝ (E F xt) (Φ xt) ∂spaceTimeMeasure D b T) =
      ∫ xt, inner ℝ (F xt) (E Φ xt) ∂spaceTimeMeasure D b T :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierA.integral_inner_interval_average_product (hΦ := hΦ) (hF := hF) (hlast := hlast) (hfirst := hfirst) (hc := hc) (hN := hN) (hbt := hbt) (hb := hb) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic
-- FROZEN_ANCHOR_SUFFIX_END
