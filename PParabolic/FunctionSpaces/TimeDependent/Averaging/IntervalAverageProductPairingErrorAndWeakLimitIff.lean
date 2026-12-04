-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Limit.FluxAverageLimits
public import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.StrongApproximation
public import PParabolic.FunctionSpaces.TimeDependent.Averaging.IntervalAverageProductPairingErrorAndWeakLimitIff.Proof

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PParabolic
open FunctionSpaces FunctionSpaces.Evolution

/-- Source (manuscript, `bridge:averaging-pairing`). -/
theorem interval_average_product_pairing_error_and_weak_limit_iff
    {n : ℕ} (p : Exponent) (D : Set (Space n)) (hb : Bornology.IsBounded D)
    {b T : ℝ} (hbt : b < T) {ι : Type*} (l : Filter ι)
    (N : ι → ℕ) (hN : ∀ j, 0 < N j)
    (c : (j : ι) → Fin (N j + 1) → ClosedTime b T)
    (hc : ∀ j, StrictMono (fun k => (c j k).val))
    (hfirst : ∀ j, (c j 0).val = b)
    (hlast : ∀ j, (c j (Fin.last (N j))).val = T)
    (hmesh : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, ∀ k : Fin (N j),
      (c j k.succ).val - (c j k.castSucc).val < ε)
    (F : ι → Space n × Time b T → HilbertVec n)
    (hF : ∀ j, MemLp (F j) p.dual.q (spaceTimeMeasure D b T))
    (M : ℝ) (hM : ∀ j, ‖(hF j).toLp (F j)‖ ≤ M) :
    let E := fun (j : ι) (f : Space n × Time b T → HilbertVec n)
      (xt : Space n × Time b T) =>
      ∑ k : Fin (N j),
        {t : Time b T | (c j k.castSucc).val < t.val ∧ t.val ≤ (c j k.succ).val}.indicator
        (fun _ => ((c j k.succ).val - (c j k.castSucc).val)⁻¹ •
          ∫ s : Time b T in {t | (c j k.castSucc).val < t.val ∧ t.val ≤ (c j k.succ).val},
            f (xt.1,s) ∂timeMeasure b T) xt.2
    ∃ hAvg : ∀ j, MemLp (E j (F j)) p.dual.q (spaceTimeMeasure D b T),
      (∀ Φ : Space n × Time b T → HilbertVec n,
        MemLp Φ p.q (spaceTimeMeasure D b T) →
        Tendsto (fun j => ∫ xt, inner ℝ (E j (F j) xt - F j xt) (Φ xt)
          ∂spaceTimeMeasure D b T) l (𝓝 0)) ∧
      ∀ f : Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D b T),
        (∀ L : StrongDual ℝ (Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D b T)),
          Tendsto (fun j => L ((hAvg j).toLp (E j (F j)))) l (𝓝 (L f))) ↔
        (∀ L : StrongDual ℝ (Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D b T)),
          Tendsto (fun j => L ((hF j).toLp (F j))) l (𝓝 (L f))) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierA.interval_average_product_pairing_error_and_weak_limit_iff (hM := hM) (hmesh := hmesh) (hlast := hlast) (hfirst := hfirst) (hc := hc) (hN := hN) (hbt := hbt) (hb := hb) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic
-- FROZEN_ANCHOR_SUFFIX_END
