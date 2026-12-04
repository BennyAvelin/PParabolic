/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Supersolutions.Resolutivity.Perron.ContinuousOrderAdapter
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory


public section
noncomputable section
open MeasureTheory Wiener
namespace Wiener.PotentialTheory

/-- A continuous function lying below the original data almost everywhere
lies below its full space-time canonical essential lower limit pointwise. -/
theorem _root_.PParabolic.Supersolutions.Internal.PotentialTheory.perron_D8_pointwise_order {n : ℕ} (_hn : 1 ≤ n)
    (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (_hu : Measurable u)
    (O : Set (PParabolic.Space n × ℝ)) (hO : IsOpen O) (hOU : O ⊆ U)
    (F : C(O, ℝ))
    (hFU : ∀ᵐ y ∂volume.restrict O, ∀ hy : y ∈ O, F ⟨y, hy⟩ ≤ u y) :
    ∀ (z : O), (F z : EReal) ≤
      PParabolic.essLiminf U u ⟨z, hOU z.property⟩ := by
  exact PParabolic.Supersolutions.LocalEnergy.Singular.Lower.continuous_on_open_le_essLiminf
    U O hO hOU u F hFU

end Wiener.PotentialTheory
