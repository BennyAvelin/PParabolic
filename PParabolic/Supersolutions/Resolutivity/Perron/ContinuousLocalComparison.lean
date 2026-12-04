/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Comparison.ContinuousLocalComparison
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
namespace Wiener.Comparison
open Set Wiener
/-- Continuous local weak comparison on the closed cylinder. -/
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.perron_continuous_local_comparison {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D) (a b : ℝ) (hab : a < b)
    (v u : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b)) (huC : ContinuousOn u (closure D ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v)
    (hu : PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a b) u)
    (hbd : ∀ y ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), v y ≤ u y) :
    ∀ y ∈ closure D ×ˢ Icc a b, v y ≤ u y :=
  PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order p D ho hb a b hab v u hvC huC hv hu hbd
end Wiener.Comparison
