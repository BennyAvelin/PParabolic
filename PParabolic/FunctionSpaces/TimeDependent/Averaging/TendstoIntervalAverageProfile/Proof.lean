/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.StrongApproximation
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Limit.FluxAverageLimits
public import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.Banach

/-! Proof of strong convergence for interval-average profiles; see
(manuscript, `bridge:averaging-pairing`). -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution

namespace PParabolic.Internal.TierA

/-- Transfer arbitrary finite-cell contraction and strong convergence from the
real interval to the open time subtype; see (manuscript,
`bridge:averaging-pairing`). -/
theorem tendsto_interval_average_profile
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (q : ℝ≥0∞) (hq : 1 ≤ q) (hqfin : q ≠ ∞)
    {b T : ℝ} (hbt : b < T) {ι : Type*} (l : Filter ι)
    (N : ι → ℕ) (hN : ∀ j, 0 < N j)
    (c : (j : ι) → Fin (N j + 1) → ClosedTime b T)
    (hc : ∀ j, StrictMono (fun k => (c j k).val))
    (hfirst : ∀ j, (c j 0).val = b)
    (hlast : ∀ j, (c j (Fin.last (N j))).val = T)
    (hmesh : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, ∀ k : Fin (N j),
      (c j k.succ).val - (c j k.castSucc).val < ε)
    (g : Time b T → X) (hg : MemLp g q (timeMeasure b T)) :
    let E := fun (j : ι) (t : Time b T) => ∑ k : Fin (N j),
      {r : Time b T | (c j k.castSucc).val < r.val ∧ r.val ≤ (c j k.succ).val}.indicator
      (fun _ => ((c j k.succ).val - (c j k.castSucc).val)⁻¹ •
        ∫ s : Time b T in {r | (c j k.castSucc).val < r.val ∧ r.val ≤ (c j k.succ).val},
          g s ∂timeMeasure b T) t
    (∀ j, MemLp (E j) q (timeMeasure b T) ∧
      eLpNorm (E j) q (timeMeasure b T) ≤ eLpNorm g q (timeMeasure b T)) ∧
    Tendsto (fun j => eLpNorm (fun t => E j t - g t) q (timeMeasure b T)) l (𝓝 0) :=
  PParabolic.FunctionSpaces.Evolution.tendsto_interval_average_profile
    (X := X) q hq hqfin hbt l N hN c hc hfirst hlast hmesh g hg
end PParabolic.Internal.TierA
